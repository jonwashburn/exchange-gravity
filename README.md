# Gravity from Exchange

**Jonathan Washburn · v0.2**

[Read the paper](paper/main.pdf) · [Test the gravitational scale](scale/) · [Reproduce the tables](verification/) · [Inspect the proofs](lean/) · [Tests and open questions](docs/tests.md)

A clock inside a hollow sphere sends light pulses to a second clock outside. If we change what the sphere contains, how much does the interval between arrivals change?

This repository presents a candidate law for spherical gravity. It gives a definite answer for a prescribed material state. It also exposes a problem with the simplest account of matter. Applied directly to a uniform gas, that account gives the wrong pressure sign for cold polarized hydrogen.

## The proposed law

Describe a local material state by two real numbers $h$ and write $U=(\sqrt{1+|h|^2},h)$. Let $r$ be the radius inferred from a sphere's area. Along a radial light ray we propose

$$
\left\langle U,\frac{d^2(rU)}{d\lambda^2}\right\rangle=0,
\qquad
\frac{r''}{r}=-2E,\qquad
E=\frac12\left(|h'|^2-\frac{(h\cdot h')^2}{1+|h|^2}\right).
$$

The internal product subtracts the spatial dot product from the product of the first components. Primes here use an affine parameter along the ray. A change of state makes the second derivative of the radius negative. An expanding sphere can still grow while its expansion slows.

Why two? In the proposed family of kinetic costs, adding the same lightlike contribution to both endpoints leaves the transfer cost unchanged exactly at that coefficient. Applying the result to continuous geometry requires additional assumptions about the clock, the site energy and the limit of small steps. The paper makes each assumption explicit.

## Three ways to challenge the theory

**Change the shell.** In the worked example the material amplitude doubles. The ratio of the inner clock rate to the rate at the outer edge falls from 0.98923621 to 0.95756293. [Table 1](paper/main.pdf#page=3) gives both clock comparisons, including the one relative to infinity. The shell is prescribed on one outgoing light front. These are model calculations.

**Build the source from atoms.** The pressure calculation uses no gravity data. It starts from the change in the electronic wave when two electrons exchange places and follows it through scattering of whole hydrogen atoms. The positive contribution from the electronic energy splitting exceeds the net pressure because attraction offsets much of it. [Tables 2 and 3](paper/main.pdf#page=6) show the cancellation. The tabulated potential gives a scattering length of 0.07028 nm against a [prior theoretical value](https://arxiv.org/pdf/physics/9812038#page=11) of 0.06480 nm. The largest direct orbital calculation gives 0.09310 nm. The magnitude has yet to converge.

A positive total conflicts with the negative pressure required by the original homogeneous field at constant positive storage. A revised collective interaction can reproduce the dilute equation of state if that equation is supplied. Deriving the interaction and the physical scale from the same microscopic dynamics remains open.

**Change the density.** Can a gas tell us the strength of gravity without using any gravitational observations? The proposed law requires a straight line in density for a particular ratio of two material responses. The full static response of a dilute Bose gas has a leading square-root correction. In the leading hydrogen example, multiplying the density by nine divides the apparent value of $G$ by three. The [three-density test](scale/) rules out this direct calibration under the stated assumptions. It also shows exactly which extra material information would allow an independent determination of $G$.

## Where to start

| Question | Argument and evidence |
| --- | --- |
| What is exchanged, and what follows a body through recoil? | [Two channels, binding, clocks and the surface of a cloud](docs/matter.md) |
| How does a change in matter affect the next pulse? | [The law, the finite-spacing counterexample and the shell integral](paper/main.pdf#page=2) |
| Which steps use additional physics? | [The stress map and comparison with general relativity](paper/main.pdf#page=4) |
| What sets Newton's constant? | [The dilute gas calculation and its limits](scale/) and [earlier tests of the scale](docs/tests.md) |
| What about gravitational waves, quantum scattering, horizons, galaxies and vacuum energy? | [What a spherical clock cannot tell us](docs/frontiers.md) |
| Which statements have formal proofs? | [Guide to the proofs](lean/README.md), [99 results for the original paper](lean/VERIFY.txt) and [22 results for the scale test](lean/SCALE_VERIFY.txt) |

The spherical calculation leaves open an absolute value of Newton's constant, universal free fall, a general evolution for nonspherical sources and a quantum theory of gravity. The wider results in the last chapter have their own premises and lie outside these audits.

## Reproduce the release

For the v0.2 [scale test](scale/), run `python3 verification/gas_scale.py` from the repository root. This uses the Python standard library. Compare with [the example output](scale/example.txt).

For the original [paper](paper/main.tex) and its three tables, use Python 3.10 with a new environment and output directory.

~~~sh
python3.10 -m venv ../gravity-env
. ../gravity-env/bin/activate
python -m pip install -r verification/requirements.txt
python verification/reproduce.py --from-scratch ../gravity-run
~~~

The [numerical guide](verification/README.md) explains the inputs, approximations, memory requirements and tests. The runner recalculates all three tables, compares them to the manuscript at printed precision and runs negative controls. For the formal results, install [elan](https://github.com/leanprover/elan) and follow the [build instructions](lean/README.md).

~~~sh
cd lean
lake exe cache get
lake build Gravity
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true GasScaleAudit.lean
~~~

To typeset the paper run `pdflatex main.tex` twice in [paper](paper/). The repository [manifest](SHA256SUMS) covers the distributed files other than the manifest itself. Run `sha256sum -c SHA256SUMS` from the root. The numerical verification software is [MIT licensed](verification/LICENSE). See [CITATION.cff](CITATION.cff) for citation details.

