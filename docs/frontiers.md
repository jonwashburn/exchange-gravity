# What a spherical clock cannot tell us

Imagine a circle of freely falling beads surrounding a clock. The circle can stretch along one axis and shrink along the other while its area stays unchanged to first order. A reading of the area alone misses the distortion. That distinction matters as soon as we ask what happens when the source rotates, collides or radiates.

The [proofs in this release](../lean/) cover the spherical projection, clock comparisons, material stress, the scale problem and a hydrogen example. This chapter describes conditional calculations beyond that proof set. The observations linked below are comparisons a physical theory must face. We have no fit to those observations from the spherical calculation.

## Which part of the field equation follows locally?

Ask what determines the **sum** of the relative accelerations per unit separation along three perpendicular axes of a freely falling apparatus. Up to sign convention this measures a time component of the Ricci tensor.

Consider a material state $h$ with two components. Its first derivatives $L_a$ describe how it changes along each spacetime direction. Put $s=\sqrt{1+h\cdot h}$. The [quadratic form for material changes](../lean/ExchangePhysics/ClockGravity/PriceRate.lean) and the [storage cost](../lean/ExchangePhysics/ClockGravity/Whole.lean) are

$$
Q_h(x,y)=x\cdot y-\frac{(h\cdot x)(h\cdot y)}{s^2},\qquad V(h)=s-1.
$$

A local classification uses three assumptions.

1. There is one smooth four-dimensional metric with its torsion-free metric connection. The material equation is $\operatorname{tr}_g\nabla L=-\operatorname{grad}_Q V$, using $Q$ as the metric on the space of material states.
2. The Ricci tensor depends smoothly on $h$ and $L$ alone, by the same rule in every local inertial frame. All first derivatives are available.
3. At the same $h$ and $L$, neighboring solutions permit independent variations of the mixed second derivatives and of the diagonal second derivatives subject to the fixed trace.

Subtract the contracted Bianchi identity for two such solutions. The terms that change isolate the response to each derivative. In particular, the time component of Ricci can depend only on the time derivative at fixed $h$. Changing the observer forces this dependence to be quadratic plus a term independent of the rate. Conservation with the specified material dynamics then ties the quadratic form and storage term to the same coefficient. With signature $+---$, one choice of sign for the vacuum constant gives

$$
\operatorname{Ric}(u,u)=k\,[Q_h(L_u,L_u)-V(h)]-\Lambda
$$

for every unit timelike observer $u$. Taken together these readings give the Einstein tensor form $G_{ab}=kT_{ab}+\Lambda g_{ab}$ for this material stress. **Both constants remain free.** Even a material field evolving on flat space with $k=\Lambda=0$ passes this local argument. Identifying the coefficient with an independently calibrated physical coupling requires more input.

The hardest premise to test is the third. One must construct initial data satisfying the coupled constraints while varying the required second derivatives. A family of equilibrium clocks alone cannot do that. Conversely, if two preparations with the same local state and first derivatives give different Ricci readings for the same observer, the second premise fails. A field with independent initial data or a response to earlier history could produce that difference.

## A wave tests the shape of the circle

There is a useful calculation in the opposite direction. **Supply** the retarded linearized Einstein equation on flat space, with nonzero coupling. At a single event let the energy on each of several known straight trajectories change by a signed amount $\alpha_i$. Write their velocities as $v_i$ in units with $c=1$. Assume no other change in stress. Conservation requires $\sum_i\alpha_i=0$ and $\sum_i\alpha_i v_i=0$.

For an isolated wavefront traveling in direction $n$, the leading tidal signal has an angular tensor proportional to

$$
M(n)=\sum_i\alpha_i
\frac{(v_i-n)(v_i-n)^T+(1-|v_i|^2)(I-nn^T)/2}{1-n\cdot v_i}.
$$

For subluminal velocities each fraction has trace two and maps $n$ to $n-v_i$. The two conservation equations therefore give zero trace and $M(n)n=0$. The two remaining components describe the two transverse distortions of the circle. The calculation predicts the shape of the leading signal for this idealized source **given the wave equation**.

The next task is to derive propagation, emission and detector response from the same exchanges that set the static force. A binary provides a stringent comparison. The energy lost from the orbit and the strain reaching the detector must agree with one normalization. The [GW150914 waveform](https://arxiv.org/abs/1602.03837) tests the evolution through inspiral, merger and ringdown. The [GW170817 and gamma-ray timing comparison](https://arxiv.org/abs/1710.05834) constrains relative propagation speeds once allowance is made for the delay between emissions.

## Scattering must move the target

An independently prepared wave can have the same momentum distribution in two trials and impart opposite impulses. Consider a massless scalar wave incident on a stable spinless target of mass $M$. Superpose an isotropic wave and a dipole with relative phase $+\pi/2$ or $-\pi/2$. The interference term vanishes in the incoming intensity. Scattering changes the relative phase, making that term visible in the mean outgoing momentum. The target takes the opposite change.

For a specified elastic dipole phase linear in low frequency, the leading recoil reverses with the initial phase and scales as frequency squared. This packet calculation assumes the incident momentum scale is much smaller than the target's momentum spread, which is itself much smaller than $M$ in units with $c=1$. A coherent classical wave can also give the sign reversal. It provides no evidence by itself for a quantum mediator.

One proposed extension fails a separate test. Simply evaluating the stationary monopole and dipole phases at the center-of-momentum frequency preserves elastic probabilities. Yet for a regular forward amplitude with scalar crossing symmetry $F(-x)=\overline{F(x)}$, the real part must have zero derivative at zero incident rest-frame energy $x$. In the trial model the real part is proportional, through first order, to $\sqrt{M^2+2Mx}$. Its nonzero slope contradicts crossing. The test assumes a finite forward amplitude and does not cover a singular gravitational forward pole.

Including both crossed target poles and a contact term can cancel the slope at tree level under the assumed pole structure. A complete theory must still establish the target states, conserve probability across all open channels and predict recoil away from the forward direction.

## Black hole entropy and recoverable information

Consider a spherical horizon in units with $c=k_B=1$. On one connected branch, fix the parameter $q$ in the mass relation and supply the signed temperature $\Theta$ and reversible heat law

$$
M(r)=\frac{r-qr^3}{2G},\qquad
\Theta(r)=\frac{\hbar(1-3qr^2)}{4\pi r},\qquad
\Theta\,dS=dM.
$$

Where $\Theta$ stays nonzero, the factor $1-3qr^2$ cancels. Integration gives $\Delta S=\Delta A/(4G\hbar)$ with $A=4\pi r^2$. This fixes differences on that branch. It leaves an additive constant and supplies no count of microscopic states. The temperature was an input. Deriving an outgoing spectrum from collapse requires a separate analysis, as in [Hawking's particle creation calculation](https://www.ift.uam-csic.es/sites/default/files/Hawking%20Particle%20Creation.pdf).

For information recovery, prepare two equal-charge states and their coherent superpositions. Ask whether a single operation on the collected radiation restores all of them, including correlations with an untouched reference. If an inaccessible remnant or recoiling support can distinguish the inputs, exact recovery of arbitrary superpositions fails in the isometric description. [Page's radiation argument](https://arxiv.org/abs/hep-th/9306083) explains why correlations matter. [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034) give the exact recovery criterion. The open physical step is to specify the collapse and evaporation dynamics well enough to identify all those outputs.

## Galaxies need two measurements

In a weak, static metric $ds^2=(1+2\Phi)dt^2-(1-2\Psi)d\mathbf{x}^2$, slow motion probes the gradient of $\Phi$. Light bending probes the transverse gradient of $\Phi+\Psi$ along the ray. For the same attractive $\Phi$, choosing $\Psi=\Phi$ gives twice the contribution of $\Phi$ alone, while $\Psi=-\Phi$ cancels it. These examples illustrate what a rotation curve leaves undetermined. The second choice fails the usual weak-field vacuum equations for an isolated point mass.

A viable extension must predict both observables, including what matter outside the luminous disk contributes. [Faber and Visser](https://arxiv.org/abs/astro-ph/0512213) develop the joint test. [SPARC](https://arxiv.org/abs/1606.09251) provides disk photometry and rotation curves. [KiDS](https://arxiv.org/abs/2106.11677) measures weak lensing around a different galaxy population. A comparison must model the selection of each sample. If a prescribed mass model fits orbital speeds but misses the shear beyond its uncertainties, that joint model fails. The spherical projection supplies no universal galaxy mass profile.

## Can gravity ignore a constant vacuum density?

Suppose the expansion rate squared $H^2$ depends on the history of total density and pressure alone. Demand invariance under $(\rho,p)\mapsto(\rho+C,p-C)$ for every constant $C$. A difficulty arises because different physical components can give exactly the same total history, a form of the [dark degeneracy described by Kunz](https://arxiv.org/abs/astro-ph/0702615).

For a concrete test set $s=a_{\rm today}/a\geq1$. Let pure dust of unit density today give $H^2_{\rm today}=A+f$, and pure radiation of present density $r>0$ give $H^2=A+grs^4$, with $A\geq0$ and positive gains. Impose one extra physical condition. Adding a separately conserved canonical scalar to dust cannot reduce today's $H^2$ when its kinetic energy is positive, its potential is nonnegative and reaches zero, and it solves its equation on the resulting expansion.

Choose $1<b<3/2$, $r=9/(8b)$ and $C=b^3/8$. Give the scalar density $rs^4+C-s^3$ and pressure $rs^4/3-C$. Its density plus pressure is positive and its potential is $(s-b)^2(3s^2+2bs+b^2)/(8b)$. The density obeys $s\,d\rho/ds=3(\rho+p)$, so a monotone scalar can realize this history on the expanding solution. Adding the dust gives exactly the radiation history shifted by $C$.

Shift invariance now gives $A+gr$ today. The extra condition requires $f\leq gr$. Taking $b$ toward $3/2$ gives **$4f\leq3g$**, excluding equal positive gains under these assumptions. A rule sensitive to the separate components can escape the argument. So can a rule that violates the extra condition. Neither escape predicts the actual expansion or the growth of structure. Those predictions must confront observables such as the [Planck temperature, polarization and lensing spectra](https://arxiv.org/abs/1807.06209) with the same material and gravitational parameters.
