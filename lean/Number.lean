import Reverse

/-! A scale test in SI units. Numerical inputs are decimal transcriptions.
The microscopic assignments are hypotheses, not consequences of Spectator. -/
open Filter Topology
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection.Scale
set_option autoImplicit false

/-- Material scales with the same dimensionless normalization. -/
theorem change_scale {G U L c t : ℝ} (ht : 0 < t)
    (h : 4*Real.pi*G*(U*L^2) = c^4) :
    4*Real.pi*(t*G)*(U/t*L^2) = c^4 := by
  rw [← h]
  field_simp

/-- Flat homogeneous constant store, no external force. The acceleration
equation is the d = dd = 0 case of MatterProfile.homogeneous with v = P.
Here D = n*x and p = n²*y in physical units. -/
theorem stationary {s P U n x y : ℝ} (hs : 0 ≤ s) (hn : 0 < n)
    (acc : 0 = P + s*(s+2)*(P-(1+s)))
    (store : U*s = n*x) (pressure : U*(P/2-s) = n^2*y) :
    2*(U+n*x)*y+x^2 = 0 := by
  have h : 2*(1+s)*(P/2-s)+s^2 = 0 := by
    apply mul_left_cancel₀ (show 1+s ≠ 0 by positivity)
    linear_combination -acc
  apply mul_left_cancel₀ (show n^2 ≠ 0 by positivity)
  calc
    n^2*(2*(U+n*x)*y+x^2) = 2*(U+n*x)*(n^2*y)+(n*x)^2 := by ring
    _ = n^2*0 := by
      rw [← store, ← pressure]
      linear_combination U^2*h

/-- The limits are D/n → Mc²/2 and p/n² → g/2. No exact quadratic
equation of state at positive density is assumed. -/
theorem dilute {n x y : ℕ → ℝ} {U M c g : ℝ}
    (hn : Tendsto n atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 (M*c^2/2))) (hy : Tendsto y atTop (𝓝 (g/2)))
    (law : ∀ i, 2*(U+n i*x i)*y i+(x i)^2 = 0) :
    4*U*g = -(M*c^2)^2 := by
  have lim := (((hn.mul hx).const_add U).const_mul 2 |>.mul hy).add (hx.pow 2)
  have z : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h := tendsto_nhds_unique lim (z.congr fun i => (law i).symm)
  linear_combination 4*h

/-- An extra Compton length assignment and the dilute contact convention.
a is exclusively the part assigned to the native pressure. -/
theorem contact_value {U L G M c h g a : ℝ}
    (hu : 0 < U) (hl : 0 < L) (hm : 0 < M)
    (normalization : 4*Real.pi*G*(U*L^2) = c^4)
    (length : L*M*c = h) (pair : 4*U*g = -(M*c^2)^2)
    (contact : g*M = 4*Real.pi*h^2*a) :
    G = -4*c^2*a/M := by
  rw [← length] at contact
  apply (eq_div_iff hm.ne').mpr
  apply mul_left_cancel₀ (show 4*Real.pi*(U*L^2)*M^2 ≠ 0 by positivity)
  linear_combination M^3*normalization + M*pair - 4*U*contact

/-- A positive rescaling preserves all the supplied dilute constraints
and the same total low-energy scattering length. The short contribution
is free. No extension to a complete material trajectory is asserted. -/
theorem rival {U L G M c h g a b total t : ℝ}
    (ht : 0 < t) (hu : 0 < U) (hg : 0 < G) (ne : t ≠ 1)
    (normalization : 4*Real.pi*G*(U*L^2) = c^4)
    (length : L*M*c = h) (pair : 4*U*g = -(M*c^2)^2)
    (contact : g*M = 4*Real.pi*h^2*a) (obs : a+b = total) :
    0 < U/t ∧ 0 < t*G ∧ t*G ≠ G ∧
    4*Real.pi*(t*G)*(U/t*L^2) = c^4 ∧ L*M*c = h ∧
    4*(U/t)*(t*g) = -(M*c^2)^2 ∧
    (t*g)*M = 4*Real.pi*h^2*(t*a) ∧ t*a+(b+(1-t)*a) = total := by
  refine ⟨by positivity, by positivity, ?_, change_scale ht normalization, length, ?_, ?_, ?_⟩
  · intro e
    exact ne (mul_right_cancel₀ hg.ne' (e.trans (one_mul G).symm))
  · rw [← pair]
    field_simp
  · linear_combination t*contact
  · linear_combination obs

/-- An arbitrary nonzero gravity reference cancels if it was used
to express the apparatus factor B as an equivalent balance reading. -/
theorem reference_cancels {B ref G signal : ℝ} (hb : B ≠ 0) (hr : ref ≠ 0)
    (measured_signal : signal = G*B) : ref*signal/(ref*B) = G := by
  rw [measured_signal]
  field_simp

def zurich : ℚ := (6.67259 / 10^11) * 784883.3 / 784687.8
def lithium : ℚ := -4 * 299792458^2 * (-27.3 * (5.29177210544 / 10^11)) /
  (7.0160034366 * (1.66053906892 / 10^27))

/-- Bounds on arithmetic with the central inputs, not error bars. -/
theorem decimal_bounds :
    6.6742524 / 10^11 < zurich ∧ zurich < 6.6742525 / 10^11 ∧
    4.4578 * 10^34 < lithium ∧ lithium < 4.4579 * 10^34 ∧
    6.679 * 10^44 < lithium / zurich ∧ lithium / zurich < 6.680 * 10^44 := by
  norm_num [zurich, lithium]

end ExchangePhysics.ClockGravity.Projection.Scale
