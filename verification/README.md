# Reproduce the three numerical tables

Use CPython 3.10 in a fresh virtual environment with the versions in
[requirements.txt](requirements.txt). Run these commands from the repository
root. The last command needs no network access.

```sh
python3.10 -m venv ../gravity-env
. ../gravity-env/bin/activate
python -m pip install -r verification/requirements.txt
python verification/reproduce.py --from-scratch ../gravity-run
```

Choose a new path with an existing parent outside the repository. The program
rejects existing output directories and optimized Python. It copies only the
listed Python sources, dependency pins and [manuscript](../paper/main.tex).
All input numbers are in the source. It runs the calculations in that new
directory, using one thread per numerical library and a fixed starting vector
seed. The largest two-electron diagonalization requires several GB of memory.
Floating-point results may differ in the last digits across platforms.

The [Calculated] output in `results.json` includes both shell profiles, the
electronic curves, residuals, scattering lengths and pressure contributions.
The command compares the tables with the manuscript and runs negative
controls. A mismatch returns a nonzero exit code. To compare a changed paper
with the same numerical run, use

```sh
python verification/check_paper.py paper/main.tex ../gravity-run/results.json
```

## What enters the shell calculation

**[Assumed]** The compact profile, dimensionless interval and amplitudes are
prescribed examples in the paper. **[Calculated]** [shell.py](shell.py)
integrates the weight and mass by quadrature, compares the weight at the
inner edge with its closed form and solves the mass equation independently.
The integration stops if the mass reaches the radius. The mass must agree
within 1e-11 and the weight within 1e-12. At the larger amplitude the outer
factor `1 - mu(2)/2` exceeds 0.94. The test concerns initial data only. It
cannot establish dynamical stability, a physical calibration or a fit to
gravitational observations.

## What enters the hydrogen calculation

**[Model input / derived bound]** [hydrogen.py](hydrogen.py) uses the
[NIST hydrogen-1 atomic mass](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ascii=ascii&ele=H&isotype=all)
and the atomic mass constant, electron mass, Bohr radius and Planck constant
in [CODATA 2022](https://physics.nist.gov/cuu/Constants/Table/allascii.txt).
The density comes from [Fried et al., p. 3](https://arxiv.org/pdf/physics/9809017#page=3).
It is the central spectroscopically inferred peak density. The uncertainty in
that calibration enters pressure quadratically. The prior theoretical length
of 0.0648 nm from [Table I and p. 14](https://arxiv.org/pdf/physics/9812038#page=11)
enters only the last comparison row, after the other scattering calculations.

**[Assumed]** The model uses fixed nuclei, a spin-independent Coulomb
Hamiltonian, a hard inner wall at two Bohr radii and a leading dilute-gas
pressure law. It neglects trapping, temperature, nonadiabatic effects and
higher orders in density.

**[Calculated]** For each orbital basis the code diagonalizes both electronic
spin sectors at each separation, using the two-centre monomer subtraction.
The PySCF distribution supplies the basis sets and integrals. The separation
grid runs from 2 to 26 Bohr radii with successive spacings of 0.25, 0.5 and
1, changing at 12 and 18. The largest basis uses every other point.
We spline the midpoint and half-gap after multiplication by the sixth power
of radius. Beyond the grid, the isolated atom dipole sum sets the attractive
sixth-order tail and the half-gap vanishes. Small negative splittings at
large radii remain in the output. The code requires positive splitting
through 10 Bohr radii and electronic residual norms below 1e-9.

**[Model input / derived bound]** The independent curve uses the data columns
of [Table VII and the coefficients below Eq. (61)](https://arxiv.org/pdf/1705.03608#page=27).
Divide the midpoint in rydbergs by two and the splitting by four to obtain
the midpoint and half-gap in hartrees.

**[Assumed]** We interpolate the logarithms of the scaled midpoint magnitude
and half-gap. After 15 Bohr radii we freeze the scaled gap and discard the
gap beyond 40. After 20 we continue the midpoint with sixth and eighth order
multipoles and a tenth order term chosen for continuity. Both models use a
free continuation beyond 100000 Bohr radii.

**[Calculated]** The radial integration accumulates all three energy terms on
the same wave and compares their sum with the exterior length to within
1e-7 Bohr radii. For the largest basis and Table VII we also compare the
half-gap contribution with a central difference of step 1e-4 and require
agreement within 1e-4 Bohr radii. The outputs include the effect of moving
the wall to 2.5 Bohr radii and changing the table interpolation to a
shape-preserving cubic. The latter gives about 1.309 in place of 1.328 Bohr
radii. At fixed wave, a decrease of about 1.328 Bohr radii in the summed
terms would remove the positive pressure in the tabulated calculation.
Changing a potential also changes the wave.

**[Estimated]** The spread across bases and interpolants indicates sensitivity.
The basis sequence has yet to establish convergence. The internal residuals
give no rigorous uncertainty on the physical pressure. No pressure measurement
or observation of gravity enters this calculation.
