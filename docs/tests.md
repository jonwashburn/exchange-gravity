# How to test the spherical law

## A scale that can be ruled out

The paper gives a dimensionless coefficient. To compare with the usual null focusing equation we still need a physical force $Z=\mathcal U L^2$, where $\mathcal U$ converts energy density and $L$ converts length. The matching condition is $4\pi G Z=c^4$. Changing $\mathcal U$ to $\mathcal U/t$ and $G$ to $tG$ preserves this condition for every $t>0$.

Try giving the model the benefit of an attractive atomic interaction. The original homogeneous field requires $2(\mathcal U+D)p+D^2=0$. Divide by $n^2$ and take the dilute limit with $D/n\to Mc^2/2$ and $p/n^2\to g/2$. This gives $4\mathcal U g=-M^2c^4$.

**[Assumed]** Set $LMc=\hbar$ for this excitation and assign the entire atom scattering length $a$ to this interaction via $Mg=4\pi\hbar^2a$. Substitution gives

$$
G=-4c^2a/M.
$$

**[Model input / derived bound]** Use [polarized lithium-7 spectroscopy](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.74.1315), $a=(-27.3\pm0.8)a_0$, the [isotopic mass](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ele=Li) and [CODATA units](https://physics.nist.gov/cuu/Constants/Table/allascii.txt). For comparison, the [Zürich balance experiment, p. 22](https://arxiv.org/pdf/gr-qc/0609027#page=22) reports the measured differential signal and its apparatus calculation at a reference value. Their ratio cancels that reference when multiplied by it.

**[Calculated]** With the central inputs, the atomic prescription gives about $4.46\times10^{34}$ in SI units. The balance gives $6.67259\times10^{-11}(784883.3/784687.8)$, about $6.67425\times10^{-11}$ in the same units. The ratio is between $6.679\times10^{44}$ and $6.680\times10^{44}$. These are arithmetic bounds on the central values. The quoted scattering uncertainty cannot explain the discrepancy. See [the exact rational inputs and bounds](../lean/Number.lean).

This rejects the joint assignment. If a second unknown interaction contributes an additive length $b$, the transformation $a\mapsto ta$, $b\mapsto b+(1-t)a$ preserves the observed total. With $g\mapsto tg$ and the scale change above, every supplied relation survives. Assigning a tiny fraction to the proposed mechanism would need evidence independent of gravity.

## A material calibration that could succeed

Measure energy density, radial and transverse pressures, and flux divided by light speed in the same local frame. Put

$$
D=(\rho-p_r)/2,\quad A=\rho+p_\perp,\quad B=p_r-p_\perp,\quad
\Delta=AB-j^2 .
$$

Use proper time multiplied by light speed and proper radial distance for the two derivative coordinates. Call the corresponding derivatives of $D$ by the names $x,y$.

**[Assumed]** In the original smooth two-component model the two local derivative vectors $t,z$ in an orthonormal material frame have Gram matrix with rows $(A,-j)$ and $(-j,B)$ after multiplication by $\mathcal U$. The projections of the state onto them are $Lx/\mathcal U,Ly/\mathcal U$. This uses the full stress map. A fluid with extra stresses need not satisfy it.

For $\Delta>0$ the two vectors span the plane. Invert the matrix to calculate the squared length of the state and equate it to $S(S+2)$. For $D>0$ the result is

$$
Y=\frac{Bx^2+2jxy+Ay^2}{D\Delta}=\frac{2\mathcal U+D}{Z}.
$$

Two distinct densities give the inverse slope $Z=(D_2-D_1)/(Y_2-Y_1)$. A third independent preparation must lie on the same line with positive slope and intercept. Resolve the determinant and the slope against uncertainty before inversion. An isotropic gas at rest has $\Delta=0$ and cannot perform this calibration. No qualifying material data set is supplied here. See [calibration_line and two_points](../lean/MatterProfile.lean).

A related differential test uses a fractional amplitude gradient and an angular gradient of the same state. If their respective tangents are exactly $h$ and $(-h_2,h_1)$, substitution in the paper's quadratic form gives force coefficients $B_a=Z|h|^2/(1+|h|^2)$ and $C_a=Z|h|^2$ per squared gradient. The difference $1/B_a-1/C_a$ should equal $1/Z$ at every nonzero state. Unknown control gains or other gradient stresses can spoil this test. This is a proposed calibration, outside the numerical tables.

## Predict first, then use the inverse test

1. Prepare a source and determine its state and response from nongravitational data. Include support stresses and the change at the boundary. Fix the units once.
2. Use the outgoing ray equations to predict the inner and outer clocks. Change the source and repeat without refitting. Predict light bending and a freely falling probe from the same evolving metric if a complete solution is available. The present example supplies only the first clock calculation on each prescribed front.
3. Use independent clock and area data to test the predictions. For a curve of fixed-radius readings $Q=(d\tau/du)^2$ on one front, and separate area data $F=1-\mu/r$, the inverse equations are

$$
E=\frac{Q'/Q-F'/F}{4r},\qquad S=\frac{\mu'}{2r^2}-FE,\qquad \mu'=1-F-rF'.
$$

The two recovered quantities must be nonnegative. The residual $2ES(S+2)-(S')^2$ must also be nonnegative. It reveals the square of the internal turn, leaving its sign ambiguous. Two integrated readings alone cannot give these derivatives.

An observable consistency test that eliminates the scale is

$$
(\rho-j)\big[rF Q'/Q-(1-F)\big]=(p_r-j)\mu'.
$$

A resolved failure rejects the joint assumptions. Passing is insufficient to select the coefficient two, and the test degenerates if both stress factors vanish. See [Reverse](../lean/Reverse.lean). Reconstructing the profile from these same readings would lose the independent prediction.

