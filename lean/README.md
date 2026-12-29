# Gravity from Exchange in Lean

The finite comparison singles out the coefficient 2 when adding the same
future null vector at both ends leaves the link unchanged. The step from
that comparison to the continuum equations needs extra assumptions. Start
with [`spectator_iff`](Projection.lean) and then compare the hypotheses of
[`select_from_work`](Reverse.lean).

## Reproduce the build

Install [elan](https://github.com/leanprover/elan) and Git. From this
directory, run the following commands. The first run needs network access
for Lean, Mathlib and its dependencies.

```sh
lake exe cache get
lake build Gravity
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true GasScaleAudit.lean
```

[`lean-toolchain`](lean-toolchain) selects Lean 4.27.0-rc1.
[`lake-manifest.json`](lake-manifest.json) pins the public packages.
The cache command downloads precompiled dependencies. All 50 modules
under [`ExchangePhysics/`](ExchangePhysics/) build from the supplied
sources. [`Gravity.lean`](Gravity.lean) imports the paper and scale modules.

[`Audit.lean`](Audit.lean) prints the hypotheses, conclusions and axiom
dependencies of the 99 theorems in the first six files below. It also prints
the main assumptions and proposed physical conditions. Compare its output
with [`VERIFY.txt`](VERIFY.txt). To verify the sources against the build
manifest, run `sha256sum -c Public.sha256` and
`sha256sum -c Dependencies.sha256`. On macOS use `shasum -a 256 -c` in
place of `sha256sum -c`.

[`GasScaleAudit.lean`](GasScaleAudit.lean) prints the 22 additional results for the [three-density test](../scale/), including the chart assumptions and the conditional inverse. Compare with [`SCALE_VERIFY.txt`](SCALE_VERIFY.txt). The audits cover mathematical implications. The dilute gas expansion and the identification of the physical stress are inputs.

## Find a result

| Source | What to look for |
| --- | --- |
| [Projection](Projection.lean) | `chord` identifies the signed link with an interval. `spectator_iff` gives the exact invariance condition. `no_exact_block` shows why skipping a step can change the finite equation. |
| [SourceClock](SourceClock.lean) | `shell_clocks` compares two clock rates on a finite ray. `inner_clock` uses an empty inner boundary, the outer normalization and an integrable source. |
| [Reverse](Reverse.lean) | `select_from_work` uses a phase law, a flat reference and two refinement limits with a common conversion factor. `recover_prices` recovers two scalars. `turn_ambiguity` shows what those scalars miss. |
| [Number](Number.lean) | `contact_value` states the extra microscopic assignments. `rival` exhibits the scale ambiguity. `decimal_bounds` bounds rational arithmetic on central inputs and leaves experimental uncertainties untreated. |
| [MatterProfile](MatterProfile.lean) | `ray_sources` relates material quantities to the geometry under a frame condition. `homogeneous` forces negative pressure for positive constant storage in the stated model. |
| [PairPressure](PairPressure.lean) | `exchange_floor` compares electronic energies on a finite set. `pressure` and `positive_balance` give the sign conditions for the specified dilute pair law. |
| [Response](Response.lean) | `chart_line` eliminates the unknown amplitude map. `deficit` specializes it to unit phase and linear stiffness. |
| [GasScale](GasScale.lean) | `gas_obstruction` excludes the full static response in the dilute limit. `linear_rival` exhibits the unresolved slope. `absolute` states the assumptions for recovering the scale. |

The common namespace is `ExchangePhysics.ClockGravity.Projection`. The scale modules add `.Response` and `.GasScale`.
`Number` adds `.Scale`, `MatterProfile` adds `.MatterProfile` and
`PairPressure` adds `.MatterProfile.PairPressure`.

## What remains open

`Candidate`, `PhysicalCompletion` and `PairCompletion` specify conditions
for a physical realization. Existence of an appropriate family of
solutions, the independent calibration of matter and a prediction of
Newton’s constant remain open. The pressure sign result concerns the
specified homogeneous model. Matching a positive pair pressure to a
solution of the coupled equations requires an additional argument.
