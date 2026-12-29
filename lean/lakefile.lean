import Lake
open Lake DSL

package «exchange-gravity» where
  version := v!"0.2.0"
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d7ea5678e6d426e87e9b4a65a48143c4874dc501"

lean_lib ExchangePhysics where
  roots := #[`ExchangePhysics.ClockGravity.SignalGeometry]
  globs := #[.submodules `ExchangePhysics]

lean_lib Projection
lean_lib SourceClock
lean_lib Reverse
lean_lib Number
lean_lib MatterProfile
lean_lib PairPressure
lean_lib Response
lean_lib GasScale

@[default_target]
lean_lib Gravity
