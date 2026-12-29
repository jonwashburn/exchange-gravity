import ExchangePhysics.ClockGravity.Received

/-!
A pair of incident histories can be cut from the rotation of the
body itself. Both have identical local prices even before integration.
The triangle in the running phase can be placed to balance the two
turn integrals. The response and the cost of a later read use the
same transverse row.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open MeasureTheory

/-- ψ=ρ e(θ), ψ_v=j e(θ)+ρ t J e(θ), r_v=β.
j includes the derivative of the body's own radial envelope.
At t=±1 each price is that of the original uniform phase run. -/
theorem reuse_motion {r : ℝ} (hr : 0 < r) (β ρ θ j t : ℝ) :
    let h := atHand (ρ/r) θ
    let b := atHand (j/r-β*ρ/r^2) θ + acrossHand (ρ*t/r) θ
    stored h = stored (ρ/r,0) ∧
    bill b = ((j/r-β*ρ/r^2)^2+(ρ*t/r)^2)/2 ∧
    sphere r*spin h b = 4*Real.pi*ρ^2*t := by
  refine ⟨congrArg (· - 1) (hand_price (ρ/r) θ), ?_, ?_⟩
  · simp [bill,pairing,atHand,acrossHand,quarter,hand]
    linear_combination ((j/r-β*ρ/r^2)^2+(ρ*t/r)^2) * Real.sin_sq_add_cos_sq θ
  · simp [sphere,spin,atHand,acrossHand,quarter,hand]
    linear_combination (norm := (field_simp; ring))
      4*Real.pi*ρ^2*t * Real.sin_sq_add_cos_sq θ

def firstTurn (ρ : ℝ → ℝ) (d x : ℝ) := ∫ t in x..x+d, ρ t ^ 2
def returnAngle (x d v : ℝ) := min (v-x) (x+2*d-v)
def triangleCost (ρ : ℝ → ℝ) (d x : ℝ) :=
  4*Real.pi*(firstTurn ρ d x - firstTurn ρ d (x+d))

/-- The weights ρ² need not be equal at the endpoints.
A window on the increasing side and one on the decreasing
side suffice. The actual phase speed determines the labels. -/
theorem equal_turn_site (ρ : ℝ → ℝ) (d : ℝ) {l r : ℝ}
    (lr : l ≤ r) (cts : Continuous (firstTurn ρ d))
    (left : firstTurn ρ d l ≤ firstTurn ρ d (l+d))
    (right : firstTurn ρ d (r+d) ≤ firstTurn ρ d r) :
    ∃ x ∈ Set.Icc l r, triangleCost ρ d x = 0 := by
  have c : Continuous (fun x => firstTurn ρ d x - firstTurn ρ d (x+d)) :=
    cts.sub (cts.comp (continuous_id'.add continuous_const))
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc lr c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (firstTurn ρ d l - firstTurn ρ d (l+d))
      (firstTurn ρ d r - firstTurn ρ d (r+d)) from
        ⟨sub_nonpos.mpr left,sub_nonneg.mpr right⟩)
  exact ⟨x,hx,by unfold triangleCost; rw [show firstTurn ρ d x -
    firstTurn ρ d (x+d) = 0 from h, mul_zero]⟩

theorem positive_angle {x d v : ℝ} (short : d < Real.pi)
    (hv : v ∈ Set.Ioo x (x+2*d)) :
    0 < returnAngle x d v ∧ returnAngle x d v < Real.pi := by
  constructor
  · exact lt_min (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)
  · have u := min_le_left (v-x) (x+2*d-v)
    have w := min_le_right (v-x) (x+2*d-v)
    unfold returnAngle
    linarith

/-- If X and Y begin at the same transverse row of the
running clock, its *mean* transverse component is unchanged
through the two opposite phase paths. -/
theorem conserved_reader {a b : ℝ} {X Y : ℝ → Dial} {P θ : ℝ → ℝ}
    (plus : Drives X 1 P θ a b) (minus : Drives Y 1 P (-θ) a b) :
    (X b).2 + (Y b).2 = (X a).2 + (Y a).2 := by
  have h : ∀ v ∈ Set.uIcc a b, HasDerivAt
      (fun s => (X s).2 + (Y s).2) 0 v := by
    intro v hv
    have proj : ∀ (Z : ℝ → Dial) (z : Dial), HasDerivAt Z z v →
        HasDerivAt (fun s => (Z s).2) z.2 v := by
      intro Z z e
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v e
    have j := (proj _ _ (plus v hv)).add (proj _ _ (minus v hv))
    simpa [atHand,hand] using j
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt h intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at e
  exact sub_eq_zero.mp e.symm

/-- The two histories start on the same rotating writing, with
P equal to tailPrice times the running envelope. The terminal
writing is common, the incident v-row b₀ can be any common
read after the reversal. At the terminal section the direction
of this one physical change is certified for all three readings.
The two incident time paths differ only by reflection. -/
theorem clock_and_gravity {a d r ρ k F α β : ℝ} {P : ℝ → ℝ}
    {X Y : ℝ → Dial}
    (hd : 0 < d) (short : d < Real.pi)
    (hr : 0 < r) (hρ : 0 < ρ) (ha : α < 0) (hf : 0 < F) (hk : 0 < k)
    (pos : ∀ v ∈ Set.Ioo a (a+2*d), 0 < P v)
    (hi : IntervalIntegrable (driveY 1 P (returnAngle a d)) volume a (a+2*d))
    (same : X a = Y a) (running : 0 < (X a).2)
    (plus : Drives X 1 P (returnAngle a d) a (a+2*d))
    (minus : Drives Y 1 P (-(returnAngle a d)) a (a+2*d))
    (b₀ : Dial) :
    let h : Dial := (ρ/r,0)
    let u := actualU r α h (X (a+2*d))
    let v := actualU r α h (Y (a+2*d))
    properRate F α β h u b₀ < properRate F α β h v b₀ ∧
    changeInMass r F α h u < changeInMass r F α h v ∧
    changeInRun r k α v < changeInRun r k α u := by
  have posD := strict_response (show a < a+2*d by linarith) zero_lt_one
    (fun v hv => ⟨pos v hv, positive_angle short hv⟩) hi
  have gap := remember_turn same plus minus hi
  have m := conserved_reader plus minus
  have avg : 0 < ((X (a+2*d)).2 + (Y (a+2*d)).2)/2 := by
    rw [m,← same]
    linarith
  obtain ⟨u,v,w⟩ := one_reading hr ha hρ F k β b₀ gap
  have a2 : 0 < α^2 := sq_pos_of_ne_zero ha.ne
  refine ⟨sub_neg.mp (u.trans_lt (div_neg_of_pos_of_neg
    (mul_pos (Real.sqrt_pos.2 hf) posD) (mul_neg_of_neg_of_pos ha hρ))), ?_, ?_⟩
  · exact sub_neg.mp (v.trans_lt (div_neg_of_neg_of_pos (by
      rw [neg_mul, neg_mul, neg_mul, neg_mul]
      exact neg_neg_of_pos (by positivity)) a2))
  · apply sub_pos.mp
    rw [w]
    exact div_pos (by positivity) (by positivity)

end ExchangePhysics.ClockGravity
