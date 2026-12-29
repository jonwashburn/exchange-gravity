"""Spin-polarized hydrogen. Electronic and radial equations use atomic units."""
import numpy as np
from scipy.linalg import eigh, eigvalsh
from scipy.sparse.linalg import eigsh
from scipy.interpolate import CubicSpline, PchipInterpolator
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from pyscf import gto, ao2mo

# [Model input / derived bound] NIST hydrogen-1 mass, 2022 CODATA, SI.
mH = 1.00782503223 * 1.66053906892e-27
me = 9.1093837139e-31
bohr = 5.29177210544e-11
hbar = 6.62607015e-34 / (2*np.pi)
beta = mH / me
density = 4.8e21  # used only after two-atom scattering
origin = (0., 0., 0.)

def dispersion(basis):
    mol = gto.M(atom=[('H',origin)], basis=basis, spin=1, unit='Bohr', verbose=0)
    e,C = eigh(mol.intor('int1e_kin')+mol.intor('int1e_nuc'), mol.intor('int1e_ovlp'))
    d = np.einsum('p,xpq,qi->xi',C[:,0],mol.intor('int1e_r'),C[:,1:])
    line = (d*d).sum(axis=0)
    den = e[1:,None]+e[None,1:]-2*e[0]
    return 2/3 * np.sum(np.outer(line,line)/den)

def surfaces(basis,r):
    mol = gto.M(atom=[('H',origin),('H',(0.,0.,float(r)))], basis=basis,
                spin=2, unit='Bohr', verbose=0)
    S = mol.intor('int1e_ovlp')
    T = mol.intor('int1e_kin')
    with mol.with_rinv_origin(origin):
        hA = T - mol.intor('int1e_rinv')
    mono = eigvalsh(hA, S, subset_by_index=[0,0])[0]
    e,C = eigh(T+mol.intor('int1e_nuc'),S)
    n = len(e)
    eri = ao2mo.kernel(mol,C,compact=False).reshape((n,)*4)
    def lowest(sign):
        i,j = np.triu_indices(n,1 if sign < 0 else 0)
        H = eri[i[:,None],i[None,:],j[:,None],j[None,:]]
        H += sign*eri[i[:,None],j[None,:],j[:,None],i[None,:]]
        if sign > 0:
            norms = np.sqrt(1.+(i==j))
            H /= norms[:,None]
            H /= norms[None,:]
        H[np.diag_indices(len(i))] += e[i]+e[j]
        seed = np.random.default_rng(129).normal(size=len(i))
        val,vec = eigsh(H,k=1,which='SA',v0=seed,tol=3e-13)
        residual = np.linalg.norm(H @ vec[:,0] - val[0]*vec[:,0])
        return val[0]+1/r-2*mono, residual
    vt,rt = lowest(-1)
    vs,rs = lowest(1)
    return vt,vs,mono,max(rt,rs),n

# arXiv 1705.03608 Table VII, electronic data columns (not the fits).
# r in Bohr, midpoint E0 in Ry, difference Delta E in Ry.
r = np.array([2.,3.,4.,5.,6.,7.,8.,9.,10.,15.,20.])
mid = np.array([-.03520929,-.02934132,-.00977032,-.00247292,-.00064916,
                -.00020192,-.00007583,-.00003330,-.00001643,-1.250780e-6,-2.13480e-7])/2
half = np.array([.48211325,.17062244,.04602037,.01019680,.00204452,
                 .00038782,.00007077,.00001253,2.163656e-6,2.58e-10])/4
c6,c8 = 12.99805341/2,248.79816717/2
c10match = (-mid[-1]*20**6-c6-c8/20**2)*20**4

def table(interp, power=6):
    mean_spline = interp(r,np.log(-mid*r**power))
    gap_spline = interp(r[:-1],np.log(half*r[:-1]**(-2.5))+2*r[:-1])
    def mean(x):
        if x>20:
            return -(c6+c8/x**2+c10match/x**4)/x**6
        return -np.exp(mean_spline(x))/x**power
    def gap(x):
        # At 20 the tabulation rounds this exponentially small term to zero.
        if x>40:
            return 0.
        return x**2.5*np.exp(gap_spline(min(x,15.))-2*x)
    return mean,gap


def direct(basis):
    """Compute both curves in memory. No orbitals or energies are read from disk."""
    c6_atom = dispersion(basis)
    x = np.r_[np.arange(2., 12., .25), np.arange(12., 18., .5), np.arange(18., 27., 1.)]
    if basis.endswith("QZ"):
        x = x[::2]
    data = np.array([surfaces(basis.lower(), radius) for radius in x])
    vt, vs, mono, residual, nao = data.T
    if not (np.isfinite(data).all() and np.isfinite(c6_atom) and c6_atom > 0
            and residual.max() < 1e-9 and (vt[x <= 10] > vs[x <= 10]).all()):
        raise ArithmeticError("Invalid electronic calculation")
    av = CubicSpline(x, x**6 * (vt + vs) / 2)
    ex = CubicSpline(x, x**6 * (vt - vs) / 2)

    def mean(y):
        return av(y) / y**6 if y <= x[-1] else -c6_atom / y**6

    def gap(y):
        return ex(y) / y**6 if y <= x[-1] else 0.

    return (mean, gap), dict(r_bohr=x.tolist(), triplet_Eh=vt.tolist(),
                             singlet_Eh=vs.tolist(), max_residual=residual.max(),
                             minimum_splitting_Eh=min(vt - vs), C6_au=c6_atom)


unit = 2 * np.pi * hbar**2 * bohr / mH * density**2


def balance(mean, gap, strength=1., wall=2.):
    """Integrate u, u' and the three energy contributions together."""
    if not 2 <= wall <= 2.5 or not 0 < strength <= 2:
        raise ValueError("Outside benchmark domain")

    def rhs(x, y):
        u, v = y[:2]
        m, e = beta * mean(x), beta * strength * gap(x)
        if not (np.isfinite([u, v, m, e]).all() and max(abs(u), abs(v)) < 1e40
                and max(abs(m), abs(e)) < 1e4):
            raise ArithmeticError("Unbounded radial evolution")
        return v, (m + e)*u, (v-u/x)**2, m*u*u, e*u*u

    def turning(x, y):
        return y[1]

    turning.terminal = True
    y = [0., 1., 0., 0., 0.]
    cross = brentq(lambda x: mean(x) + strength*gap(x), 5, 9)
    last = [wall, cross, 15., 20., 26., 40., 1.e5]
    for x0, x1 in zip(last, last[1:]):
        sol = solve_ivp(rhs, (x0, x1), y, events=turning, method="DOP853",
                        rtol=5e-12, atol=2e-13, max_step=.04 if x1 <= 40 else np.inf)
        if (sol.status != 0 or sol.t[-1] != x1 or not np.isfinite(sol.y).all()
                or min(sol.y[1]) <= 0 or min(sol.y[0]) < 0):
            raise ArithmeticError("Integration failed or crossed a scattering pole")
        y = sol.y[:, -1]
        if x1 == cross:
            core = cross - y[0] / y[1]
    u, v, k, m, e = y
    a = last[-1] - u/v
    terms = [k/v**2 + a**2/last[-1], m/v**2, e/v**2]
    if not abs(sum(terms) - a) < 1e-7:
        raise ArithmeticError("Energy sum inconsistent with the exterior length")
    return dict(a_bohr=a, terms_bohr=terms, crossing_bohr=cross, core_bohr=core)


def hydrogen():
    models, curves, lengths = {}, {}, {}
    for suffix in ("D", "T", "Q"):
        name = f"aug-cc-pV{suffix}Z"
        model, curves[name] = direct(name)
        models[name] = model
        lengths[name] = balance(*model)
        print("[Calculated]", name, lengths[name]["a_bohr"], "bohr", flush=True)
    models["Table VII"] = table(CubicSpline)
    lengths["Table VII"] = balance(*models["Table VII"])
    for name in ("aug-cc-pVQZ", "Table VII"):
        model = models[name]
        step = 1e-4
        derivative = (balance(*model, 1+step)["a_bohr"]
                      - balance(*model, 1-step)["a_bohr"]) / (2*step)
        if not abs(derivative - lengths[name]["terms_bohr"][2]) < 1e-4:
            raise ArithmeticError("Gap derivative failed")
        lengths[name]["derivative_bohr"] = derivative
        lengths[name]["wall_2_5_bohr"] = balance(*model, wall=2.5)["a_bohr"]
    lengths["Table VII"]["pchip_bohr"] = balance(*table(PchipInterpolator))["a_bohr"]
    # [Model input / derived bound] arXiv:physics/9812038, comparison only.
    lengths["Prior value"] = dict(a_bohr=0.0648e-9 / bohr)
    for row in lengths.values():
        row.update(a_nm=row["a_bohr"] * bohr * 1e9, pressure_Pa=row["a_bohr"] * unit)
    return dict(lengths=lengths, curves=curves, Pa_per_bohr=unit)
