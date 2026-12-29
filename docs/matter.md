# From one exchange to a source

A pulse crosses a cloud of atoms. To predict what happens to it we need to know how much energy the cloud stores, how much momentum crosses the pulse and how the atoms change while the pulse travels. A count of atoms alone cannot answer those questions.

## How the comparison cost arises

Consider two input channels. Send each unit input through the same linear transformation $A$ and average the two output intensities. Subtract the input intensity. For any orthonormal pair of inputs this gives

$$
\operatorname{price}(A)=\tfrac12\operatorname{tr}(A^\dagger A)-1.
$$

For an invertible complex two by two matrix, giving the inverse the same price forces the two squared singular values to have product one. If the larger is $x$, the price is $(x+1/x)/2-1$. This is nonnegative and vanishes precisely when every intensity is preserved. See [Core](../lean/ExchangePhysics/Core.lean).

Write the two diagonal readings of $A^\dagger A$ as $t+u,t-u$, and represent its complex off-diagonal entry by two real components $h$. Unit determinant gives $t^2-u^2=1+|h|^2$. The price $t-1$ is least at balanced readings $u=0$. Its value there is the store $S=\sqrt{1+|h|^2}-1$.

Let $A_i,A_j$ be two such balanced transformations. Taking the starting output to the ending output requires $A_j A_i^{-1}$. Its squared norm is the trace of the ending Gram matrix times the inverse starting Gram matrix. Multiplying the two matrices gives the cost

$$
J(i,j)=\sqrt{1+|h_i|^2}\sqrt{1+|h_j|^2}-h_i\cdot h_j-1.
$$

[Whole](../lean/ExchangePhysics/ClockGravity/Whole.lean) constructs the move and proves this expression. The choice to pair the state with a physical area radius enters in [section 1 of the paper](../paper/main.pdf). The matrix identity alone does not make that choice.

## What counts as a clock?

A repeating comparison needs both a phase that advances and a way of identifying the same participant on successive readings. For a nonzero two-component signal $\psi=r h$, its local phase change is

$$
d\varphi=\frac{\psi_1\,d\psi_2-\psi_2\,d\psi_1}{|\psi|^2}.
$$

[Material](../lean/ExchangePhysics/ClockGravity/Material.lean) pairs that reading with a material label. Its derivatives along the two null directions are $-4\pi|\psi|^2\varphi_u$ and $4\pi|\psi|^2\varphi_v$. The mixed derivatives agree under the specified wave evolution. Where both phase rates are positive, the two readings give independent local coordinates. The construction fails at zero amplitude and needs additional information to count complete turns.

The paper uses ideal fixed-radius clocks obeying the metric interval. A changing phase supplies a possible tick. Identifying equal ticks with equal proper times for different physical clocks still needs a dynamical argument. Likewise the null directions are supplied in the spherical model. An operational derivation must show how emitted and returned signals select those directions and a common distance scale.

## What changes when an atom recoils?

Write $w$ for energy per volume and $\beta$ for outward radial velocity divided by light speed. A radial stream has flux divided by light speed $j=w\beta$ and radial pressure $p_r=w\beta^2$. Its two source readings are

$$
D=\tfrac12 w(1-\beta^2),\qquad N=w(1-\beta)^2.
$$

For a bound hydrogen atom use the energy of the proton and electron less the binding energy. If using a tabulated atomic mass, the binding correction is already included. A calculation resolving the fields of the two particles must also include their stress.

Take a parent with energy $m_0$ at rest. It emits an outward photon of energy $q$. The daughter has energy $w=m_0-q$ and momentum times light speed $-q$. Work before dividing by the cell volume. The daughter and photon conserve energy and have zero total momentum, but now the radial stress is $q^2/w+q=qm_0/w$. Thus $N$ increases by $qm_0/w$ and $D$ falls by half as much. The two contributions will separate in later cells.

Combining two streams of energies $a,b$ and velocities $x,y$ into their energy-weighted average loses $ab(x-y)^2/(a+b)$ from $N$. The missing term is velocity variance. Grouping matters even when every total energy and momentum agrees. See the recoil and grouping results in [MatterProfile](../lean/MatterProfile.lean).

The accounting above assigns the daughter to the parent explicitly. If different histories exchange identical constituents and leave the same accessible state, a future observation of that state cannot decide which earlier group paid a particular recoil cost. A persistence law must say what follows the body, or an accessible memory must distinguish those histories.

## Why a cloud needs a surface model

On one outgoing front the exact identity

$$
2ES(S+2)=(S')^2+(h_1h'_2-h_2h'_1)^2
$$

sets a minimum cost for changing density. A pure cold prescription $E=S/F$ with $F$ bounded away from zero and bounded $S$ implies $|S'|\le K S$ for some finite $K$. Starting at zero, $e^{-Kr}S$ cannot increase. Such a smooth profile cannot grow out of vacuum at a finite edge.

An alternative is to give the turning motion the cold value and include the extra cost $(S')^2/[2S(S+2)]$ for changing amplitude. This changes the stress at the surface. A calculation of the pressure of a uniform gas supplies no evidence for that surface prescription. The paper's prescribed shell includes its gradients explicitly.

The open problem is to evolve the same constituent preparation through emission, recoil and propagation while producing the measured bulk and surface stresses. Only then could its predicted clock comparison be tested without prescribing the shell by hand.

