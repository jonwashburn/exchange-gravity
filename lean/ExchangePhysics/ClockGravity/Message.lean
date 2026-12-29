import ExchangePhysics.ClockGravity.Diamond

/-!
Two incident histories with identical prices and identical terminal
input. The communicated distinction is in ψ_u after both incoming
paths have returned, where ψ=r h. It survives arbitrary subsequent
common data on that characteristic. Turn is read against a paid
second writing. Signs use the hand at the start as the first axis.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open MeasureTheory

def otherHand (x : Dial) : Dial := (x.1,-x.2)

theorem price_of_reversal (h a : Dial) :
    stored (otherHand h) = stored h ∧ bill (otherHand a) = bill a ∧
    spin (otherHand h) (otherHand a) = - spin h a := by
  simp [stored, scaleOf, bill, pairing, spin, otherHand]
  ring

/-- ψ=r h keeps both the turn flux and its sign. -/
theorem native_turn (r β : ℝ) (h b : Dial) :
    4*Real.pi*spin (r • h) (β • h + r • b) = sphere r*spin h b := by
  simp [sphere,spin]
  ring

/-- Per unit incoming label, with ψ of constant magnitude ρ,
h=ψ/r, β=r_v. The radial price is even in θ and its derivative. -/
theorem received_cost {r : ℝ} (hr : 0 < r) (β ρ θ d : ℝ) :
    let h := atHand (ρ/r) θ
    let b := atHand (-β*ρ/r^2) θ + acrossHand (ρ*d/r) θ
    stored h = stored (ρ/r,0) ∧
    bill b = (β^2*ρ^2/r^4+ρ^2*d^2/r^2)/2 ∧
    sphere r*spin h b = 4*Real.pi*ρ^2*d := by
  refine ⟨congrArg (· - 1) (hand_price (ρ/r) θ), ?_, ?_⟩
  · simp [bill,pairing,atHand,acrossHand,quarter,hand]
    linear_combination (norm := (field_simp; ring))
      (β^2*ρ^2/r^4+ρ^2*d^2/r^2) * Real.sin_sq_add_cos_sq θ
  · simp [sphere,spin,atHand,acrossHand,quarter,hand]
    linear_combination (norm := (field_simp; ring))
      4*Real.pi*ρ^2*d * Real.sin_sq_add_cos_sq θ

theorem no_net_turn {a b : ℝ} {θ d : ℝ → ℝ}
    (ρ : ℝ) (returns : θ b = θ a)
    (law : ∀ v ∈ Set.uIcc a b, HasDerivAt θ (d v) v)
    (hi : IntervalIntegrable d volume a b) :
    (∫ v in a..b, 4*Real.pi*ρ^2*d v) = 0 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt law hi, returns, sub_self, mul_zero]

def driveY (ρ : ℝ) (P θ : ℝ → ℝ) (v : ℝ) := ρ*P v*Real.sin (θ v)

/-- Projection of the characteristic equation. No linearized
or prescribed propagation coefficient is required. P is the
actual tailPrice, common because r,O,α,β and |h| are common
on this incident characteristic. -/
theorem impulse_pair (ρ P θ : ℝ) :
    let x := (-P) • atHand ρ θ
    let y := (-P) • atHand ρ (-θ)
    x - y = ((0,-2*(ρ*P*Real.sin θ)) : Dial) := by
  ext <;> simp [atHand, hand]
  ring

def Drives (X : ℝ → Dial) (ρ : ℝ) (P θ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ v ∈ Set.uIcc a b, HasDerivAt X ((-P v) • atHand ρ (θ v)) v

theorem remember_turn {a b ρ : ℝ} {P θ : ℝ → ℝ} {X Y : ℝ → Dial}
    (same : X a = Y a)
    (plus : Drives X ρ P θ a b) (minus : Drives Y ρ P (-θ) a b)
    (hi : IntervalIntegrable (driveY ρ P θ) volume a b) :
    X b - Y b = ((0,-2*(∫ v in a..b, driveY ρ P θ v)) : Dial) := by
  have h : ∀ v ∈ Set.uIcc a b, HasDerivAt (X-Y)
      (driveY ρ P θ v • ((0,-2) : Dial)) v := by
    intro v hv
    have j := (plus v hv).sub (minus v hv)
    rw [Pi.neg_apply, impulse_pair] at j
    simpa [driveY, mul_comm] using j
  have hi' : IntervalIntegrable (fun v => driveY ρ P θ v • ((0,-2) : Dial)) volume a b :=
    ⟨Integrable.smul_const hi.1 _, Integrable.smul_const hi.2 _⟩
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt h hi'
  rw [intervalIntegral.integral_smul_const,Pi.sub_apply,Pi.sub_apply,same,sub_self,sub_zero] at k
  rw [← k]
  simp [mul_comm]

/-- No further forcing is needed for the two transverse rows to
differ. This is an exact finite persistence statement on a ray. -/
theorem no_erasure {a b : ℝ} {X Y R : ℝ → Dial}
    (plus : ∀ v ∈ Set.uIcc a b, HasDerivAt X (R v) v)
    (minus : ∀ v ∈ Set.uIcc a b, HasDerivAt Y (R v) v) :
    X b - Y b = X a - Y a := by
  have h : ∀ v ∈ Set.uIcc a b, HasDerivAt (X-Y) (0 : Dial) v := by
    intro v hv
    simpa only [sub_self] using (plus v hv).sub (minus v hv)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt h intervalIntegrable_const
  rw [intervalIntegral.integral_zero,Pi.sub_apply,Pi.sub_apply] at e
  exact sub_eq_zero.mp e.symm

theorem strict_response {a b ρ : ℝ} {P θ : ℝ → ℝ}
    (lt : a < b) (pos : 0 < ρ)
    (ok : ∀ v ∈ Set.Ioo a b, 0 < P v ∧ 0 < θ v ∧ θ v < Real.pi)
    (hi : IntervalIntegrable (driveY ρ P θ) volume a b) :
    0 < ∫ v in a..b, driveY ρ P θ v := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi ?_ lt
  intro v hv
  exact mul_pos (mul_pos pos (ok v hv).1) (Real.sin_pos_of_pos_of_lt_pi
    (ok v hv).2.1 (ok v hv).2.2)

end ExchangePhysics.ClockGravity
