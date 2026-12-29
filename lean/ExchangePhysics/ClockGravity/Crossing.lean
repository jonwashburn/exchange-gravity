import ExchangePhysics.ClockGravity.Aperture

noncomputable section
namespace ExchangePhysics.ClockGravity

/-- A reversible change of reciprocal opening. Every amount can be split,
and the same isolated calibration as pulse (1/2) is possible. -/
def rival : Update := fun a b p => a / (1 + a*b^2*p)

theorem rival_passage : Passage rival := by
  constructor
  · intros; simp [rival]
  · intro a b x ha hb hx hxa
    refine ⟨(a-x)/(a*b^2*x), div_nonneg (sub_nonneg.mpr hxa) (by positivity), ?_⟩
    unfold rival
    have hp : 0 ≤ (a-x)/(a*b^2*x) :=
      div_nonneg (sub_nonneg.mpr hxa) (by positivity)
    rw [div_eq_iff (by positivity)]
    field_simp
    ring
  · intro a b p q ha hb hp hq hx he
    unfold rival at he
    rw [div_eq_div_iff (by positivity) (by positivity)] at he
    apply mul_left_cancel₀ (show a*b^2 ≠ 0 by positivity)
    exact add_left_cancel (a := (1 : ℝ)) (mul_left_cancel₀ ha.ne' he.symm)
  · intro a b p q ha hb hp hq hx
    unfold rival
    field_simp
    ring
  · intro a b p k ha hb hp hk
    unfold rival
    field_simp

theorem crossed_rival :
    rival 1 1 1 = pulse (1/2) 1 1 1 ∧
    rival 1 (rival 1 1 1) 1 = 4/5 ∧
    pulse (1/2) 1 (pulse (1/2) 1 1 1) 1 = 1/2 ∧ ¬ Transparent rival := by
  refine ⟨by norm_num [rival, pulse], by norm_num [rival], by norm_num [pulse], ?_⟩
  intro h
  have H := h 1 1 1 1 one_pos one_pos zero_le_one zero_le_one
    (by norm_num [rival]) (by norm_num [rival])
  norm_num [rival] at H

/-- For unequal pulses even the final determinant differs between the
two orders. A common rescaling of the null axes cannot repair this. -/
theorem unequal_cross :
    rival 1 1 1 * rival 1 (rival 1 1 1) 2 = 1/3 ∧
    rival 1 (rival 1 1 2) 1 * rival 1 1 2 = 3/10 := by
  norm_num [rival]

/-- Stripping off the zero and the per-radius calibration, the two
opposite derivatives see one and the same crossing fraction. -/
def room (g r m : ℝ) : ℝ := 1 - g*m/r

theorem room_inside (g r a b : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    room g r (inside g r a b) = a*b/r^2 := by
  unfold room inside
  field_simp
  ring

/-- Four-corner crossing identity. -/
theorem four_cuts (g r a b p q : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    room g r (inside g r a b) * room g r (inside g r (a-g*p) (b-g*q)) =
    room g r (inside g r (a-g*p) b) * room g r (inside g r a (b-g*q)) := by
  simp only [room_inside g r _ _ hg hr]
  ring

/-- Energy seen outside a moving shell. v is the rate of its radius
per unit proper time, d the outward normal rate on its inner side.
The term in e² counts the shell's own binding exactly once. -/
theorem moving_shell (g r d v e : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    inside g r (r*(d+v)-g*e/2) (r*(d-v)-g*e/2) =
      inside g r (r*(d+v)) (r*(d-v)) + d*e - g*e^2/(4*r) := by
  unfold inside
  field_simp
  ring

/-- Reading an isolated freely incident shell on an otherwise empty
round cut is enough. No transport law through pre-existing mass is
assumed here. The extra premise is that those two openings suffice
to decide the total energy on that cut. -/
theorem calibration_forces_mass (M : ℝ → ℝ → ℝ) (g r : ℝ)
    (hg : 0 < g) (hr : 0 < r)
    (inv : ∀ a b k : ℝ, 0 < a → 0 < b → 0 < k → M (k*a) (b/k) = M a b)
    (free : ∀ p : ℝ, 0 ≤ p → 0 < r - g*p → M (r - g*p) r = p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a*b ≤ r^2) :
    M a b = inside g r a b := by
  have he : r - g * inside g r a b = (b/r)*a := by
    unfold inside
    field_simp
    ring
  have E := free (inside g r a b)
    (div_nonneg (sub_nonneg.mpr hc) (by positivity)) (by rw [he]; positivity)
  have H := inv a b (b/r) ha hb (by positivity)
  have hy : b / (b / r) = r := by field_simp
  rw [hy] at H
  rw [he, H] at E
  exact E

end ExchangePhysics.ClockGravity
