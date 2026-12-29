"""Static hydrogen example. Python standard library only. SI throughout."""
from decimal import Decimal as D, getcontext
import sys
if sys.flags.optimize:
    raise SystemExit("Run without optimization")
getcontext().prec = 200
pi = D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196")
hbar = D("6.62607015e-34")/(2*pi)
mass = D("1.00782503223")*D("1.66053906892e-27")
c = D(299792458)
k = hbar*hbar/mass
b = D(34)/(9*pi.sqrt())
n = D("4.8e21")/9

def infer(n1, n2, difference):
    if n1 <= 0 or n1 >= n2 or difference <= 0:
        raise ValueError("Require positive ordered densities and decreasing deficit")
    z = (((k*(n2-n1))**2+k**3*(n2-n1)/difference).sqrt()-k*(n1+n2))/2
    if z <= 0:
        raise ValueError("No positive finite scale")
    return z

def deficit(density, z, d):
    return d+k*k/(4*(z+k*density))

def row(j, a):
    density = n*j*j
    x = b*(density*a**3).sqrt()
    if not (0 < x < 1):
        raise ValueError("Outside the positive one-loop regime")
    # First order only, R = 1 + x + o(x).
    stiffness = k*density/x
    return x, stiffness, c**4/(4*pi*stiffness)

print("[Assumed] static response used directly, unit phase, leading order only")
# v0.1 Table 2. First two lengths calculated, last for sensitivity only.
for nm in ("0.07028", "0.09310", "0.06480"):
    a = D(nm)*D("1e-9")
    r = [row(j, a) for j in (1,2,3)]
    print("[Calculated] a in nm",nm)
    for j,(x,z,g) in enumerate(r,1):
        print(f"n={n*j*j:.6E} x={x:.8E} apparent_Z={z:.8E} apparent_G={g:.8E}")
    signal = 8*r[1][0]-5*r[0][0]-3*r[2][0]
    print(f"[Calculated] contrast={signal:.8E}, per-row threshold={signal/16:.8E}")
    assert abs(signal/(2*r[0][0])-1)<D("1e-180")
    assert abs(r[0][2]/r[2][2]-3)<D("1e-180")
    assert r[2][0] < D("0.001")
print("[Calculated] k =",format(k,".9E"))
# Test the inversion first on synthetic forces, including unknown offsets.
for force in (D("1e-21"), D(1), D("1e40")):
    offset = k/(8*n)
    delta = deficit(n,force,offset)-deficit(9*n,force,offset)
    assert abs(infer(n,9*n,delta)/force-1) < D("1e-67")
for bad in (D(0),D(-1),D(1)):
    try:
        infer(n,9*n,bad)
    except ValueError:
        continue
    raise ArithmeticError("Failed to reject an inadmissible difference")
# Gravity enters only in this independent instrument sensitivity comparison.
ref = D("6.67430e-11")
target = c**4/(4*pi*ref)
delta = k**3*(8*n)/(4*(target+k*n)*(target+9*k*n))
assert abs(infer(n,9*n,delta)/target-1)<D("1e-180")
assert delta < k**3*(8*n)/(4*target**2)
print(f"[Model input / derived bound] comparison G={ref}, target Z={target:.8E} N")
print(f"[Calculated] largest native ratio increment={9*k*n/target:.8E}")
print(f"[Calculated] required difference={delta:.8E} J m^5")
print(f"[Calculated] relative to first free coefficient={4*n*delta/k:.8E}")
