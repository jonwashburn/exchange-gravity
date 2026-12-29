# Can a gas determine the absolute strength of gravity?

A cold gas resists a phase twist and a density change differently. Both costs can be calculated without gravitational observations. The question is whether they measure the same constant that focuses a radial light ray.

At the first nonzero order in the dilute gas expansion the answer is **no for the full static response**. The departure from the free response grows as the square root of the number density. The proposed two-component exchange law requires a straight line in density. The difference persists with an unknown constant conversion of phase and with arbitrary higher-order corrections smaller than the leading square root in the dilute limit.

A more selective experiment could in principle determine the absolute scale. Its central requirement is to separate the gradient energy of the material from the particular term that couples to the light ray. The precision required for the simplest such separation in hydrogen makes it unsuitable as a way to measure gravity.

[Run the calculation](../verification/gas_scale.py) · [Numerical output](example.txt) · [Formal proof](../lean/GasScale.lean) · [Audit](../lean/SCALE_VERIFY.txt)

## Which response is being tested?

Use the local, static two-gradient energy per volume

$$
\mathcal E_{\rm grad}=\frac12\left[A|\nabla n|^2+2H\nabla n\cdot\nabla\theta+C|\nabla\theta|^2\right].
$$

Here $n$ is total number density and $\theta$ is phase. Let $k=\hbar^2/M$ for atomic mass $M$. Here $k$ is a material coefficient. The dimensionless focusing coefficient in the [spherical law](../README.md) is already fixed at two under its stated assumptions. At zero temperature use $C=kn$, $H=0$ in the local fluid frame. These are material inputs. To compare with the spherical law, **assume** the same quadratic form governs the physical null stress. A static gradient energy does not by itself establish this identification.

For clarity, let $h$ be the internal two-component state, $v=dh/dn$, and $Jh=(-h_2,h_1)$. The phase tangent is $qJh$ for a common unknown conversion $q$. The exchange response in directions $x,y$ is

$$
Z\left[x\cdot y-\frac{(h\cdot x)(h\cdot y)}{1+|h|^2}\right].
$$

Its entries on $v,qJh$ give $A,H,C$. In particular $C=Zq^2|h|^2$, $C'=2Zq^2h\cdot v$ and $AC-H^2=Z^2q^2(h\cdot v)^2/(1+|h|^2)$. At full rank this requires

$$
R=\frac{C'^2}{4(AC-H^2)}=q^2+\frac{C}{Z}.
$$

This eliminates the unknown mapping of density to internal amplitude, including smooth phase drift. The scale $Z=\mathcal U L^2$ has units of force, where $\mathcal U$ is the energy density unit and $L$ the length unit. Matching the shear-free Einstein focusing convention additionally requires $4\pi G Z=c^4$. The test of the straight line needs neither this convention nor a value of $G$.

## What independently calculated matter gives

Write $u=\sqrt{na^3}$ for positive scattering length $a$, and $b=34/(9\sqrt{\pi})$. In a three-dimensional dilute Bose gas the one-loop gradient result is

$$
A=\frac{k}{4n}f(u),\qquad f(u)=1-bu+o(u).
$$

Here is the conversion from [Braaten and Nieto, Eq. (2)](https://arxiv.org/pdf/cond-mat/9707199#page=2). For $s=\sqrt n$, the gradient energy is $k(1-ba^{3/2}s)|\nabla s|^2/2$. The variational derivative of the integral of $s|\nabla s|^2$ is $-2s\Delta s-|\nabla s|^2$ for compactly supported variations. In the stationarity equation with the free term $k\Delta s/2$, the correction coefficient is $-kb a^{3/2}/4$, giving the stated $b$. Converting from $s$ to $n$ supplies the factor $1/(4n)$. [Andersen and Braaten, Eq. (5) and Eqs. (102) to (104)](https://arxiv.org/pdf/cond-mat/9806375#page=5) give the same coefficient in total density and the current relation used for the phase term. The two works share an author.

These results assume a zero-temperature smooth bulk, positive $a$ and a length of variation large compared with $(16\pi an)^{-1/2}$. Take the long-wavelength response at each density before taking the dilute limit. One fixed trap need not stay in that regime. The use of an asymptotic remainder $o(u)$ is an explicit physical premise. The formal proof does not derive the loop expansion, control higher gradients or handle the surface of a cloud.

The full response gives $R=1/f(u)=1+bu+o(u)$. The exchange line gives $R=q^2+k u^2/(a^3Z)$. Matching at zero forces $q^2=1$. The right derivatives then disagree, $b$ versus zero. No finite positive constant $Z$ works on a sufficiently dilute family. This excludes a specific identification. It leaves open a different microscopic channel or a distinction between static and null response.

## Three densities and a finite test

Use densities $n,4n,9n$ and form

$$
\mathcal D=8R(4n)-5R(n)-3R(9n).
$$

Every straight line gives zero. The leading dilute result gives $2b\sqrt{na^3}$. Even an arbitrary extra term linear in density cancels. A common absolute error bound $e$ in each ratio permits a contrast error of at most $16e$. Thus $e<b\sqrt{na^3}/8$ suffices for a positive contrast when the errors include all residual theory and preparation effects. No such experimental error bound is asserted.

[Calculated] For a hydrogen example use the [Table 2, row labelled Table VII](../paper/main.pdf#page=6), $a=0.07028$ nm. Choose the upper density to equal the central value of the [reported peak condensate density](https://arxiv.org/pdf/physics/9809017#page=3) as a numerical scale. All three rows are illustrative zero-temperature total densities. They are not three observations of that experiment. The atomic mass and units come from [NIST hydrogen-1](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ascii=ascii&ele=H&isotype=all) and [CODATA](https://physics.nist.gov/cuu/Constants/Table/allascii.txt).

| Number density per cubic metre | Leading $R-1$ | Apparent force in N | Apparent $G$ in SI |
| ---: | ---: | ---: | ---: |
| $5.33333\times10^{20}$ | $2.90007\times10^{-5}$ | $1.22210\times10^{-16}$ | $5.25974\times10^{48}$ |
| $2.13333\times10^{21}$ | $5.80014\times10^{-5}$ | $2.44421\times10^{-16}$ | $2.62987\times10^{48}$ |
| $4.80000\times10^{21}$ | $8.70021\times10^{-5}$ | $3.66631\times10^{-16}$ | $1.75325\times10^{48}$ |

[Assumed] For these apparent values set $q=1$ and substitute the leading excess $x=bu$ into $Z_{\rm app}=kn/x$ and $G_{\rm app}=c^4x/(4\pi kn)$. They diagnose the failure. They have no standing as estimates of Newton's constant. The contrast is $5.80014\times10^{-5}$ and the per-row error threshold is $3.62509\times10^{-6}$. The largest direct basis in v0.1 and the [earlier theoretical length](https://arxiv.org/pdf/physics/9812038#page=11) change the magnitudes but give the same factor of three. No gravity input has entered these numbers.

## Separating the scale from ordinary matter

Even if the entire square-root part of $R$ is independently known, an unknown term $\delta n$ hides the slope. Replacing $Z$ by any $W>0$ and $\delta$ by $\delta+k/Z-k/W$ leaves every value of $R$ unchanged. More density points cannot resolve this exact ambiguity. This is a statement about an allowed extra term, not a calculation of its coefficient for hydrogen.

There is a conditional way forward if microscopic physics fixes more of the density dependence. Assume the corrected density coefficient, after known material terms have been removed, is $A_{\rm corr}$. Keep $q=1$, $C=kn$, $H=0$. Suppose the exchange part equals $A_{\rm corr}+d$ for a single unknown **constant** $d$. This condition is on the density gradient coefficient itself, not the ratio. The exchange response then requires the deficit

$$
D(n)=\frac{k}{4n}-A_{\rm corr}(n)
=d+\frac{k^2}{4(Z+kn)}.
$$

For independently determined densities $0<n<m$, take $\Delta=D(n)-D(m)$. Subtraction removes $d$. Multiplying out and taking the positive root gives

$$
\Delta=\frac{k^3(m-n)}{4(Z+kn)(Z+km)},\qquad
Z=\frac{\sqrt{k^2(m-n)^2+k^3(m-n)/\Delta}-k(m+n)}{2}.
$$

The difference and the recovered force must both be positive. A third density must reproduce the same $d$ and $Z$. If the same coefficient governs the null stress and the focusing normalization applies, then $G=c^4/(4\pi Z)$. The formula requires no gravitational input. If $d$ can vary, choosing $d(n)$ to absorb the difference between the two rational functions makes every positive force possible again.

**Sensitivity comparison only.** Now insert the [CODATA reference value](https://physics.nist.gov/cuu/Constants/Table/allascii.txt) of $G$ to ask what would have to be resolved. The target force is about $9.63\times10^{42}$ N. At the highest density $kn/Z$ is only $3.31\times10^{-63}$. Removing the unknown offset by differencing the first and last rows leaves about $3.37\times10^{-189}$ J m$^5$, or $1.08\times10^{-126}$ of the first free density coefficient. The precision of the decimal calculation has no bearing on the uncertainty of an actual experiment.

## What the result changes

The raw hydrogen response fails the straight-line test under the stated dilute assumptions. The conditional inverse is identifiable under a constant residual and unusable here at ordinary laboratory precision. A better target is a physically selected exchange whose independently determined response is itself the null stress. No material has been shown here to supply that calibration. The numerical result for $G$ remains open.


## Reproduce this test

From the repository root, use Python 3.10 or later with its standard library and assertions enabled.

```sh
python3 scale/reproduce.py --from-scratch ../scale-run
```

Choose a new output directory outside the repository. The runner compares the output with [example.txt](example.txt), verifies the table and sensitivity figures at printed precision, and rejects a changed row, a sign error and a reversed inequality. The [calculation](../verification/gas_scale.py) verifies the contrast and the factor of three for all three scattering lengths. It tests recovery on synthetic inputs with an unknown offset and rejects inadmissible differences before using the reference value of $G$ for the final sensitivity comparison. The arithmetic tests cannot establish the physical assumptions.

The [response calculation](../lean/Response.lean) proves the straight-line condition. In the [gas calculation](../lean/GasScale.lean), `gas_obstruction` uses the assumed dilute limit, `robust` bounds error in the contrast, and `absolute` requires both the material calibration and the focusing convention. The [build guide](../lean/README.md) explains how to inspect all hypotheses and reproduce the audits.
