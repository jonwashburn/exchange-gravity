import ExchangePhysics.ClockGravity.Whole

/-!
A single refinement calibration is shared by all complete
comparisons. The operational difference quotient, even with
variable slopes, includes the change of the common reference.
-/
open Filter Topology

noncomputable section
namespace ExchangePhysics.ClockGravity

def gainSlope (h w : Dial) := pairing h w / scaleOf h
def tangentPrice (h x y : Dial) :=
  pairing x y - gainSlope h x * gainSlope h y
def rateCost (h w : Dial) := tangentPrice h w w / 2

/-- Rationalized difference of gains, also defined at e = 0. -/
def stepSlope (h w : Dial) (e : ℝ) :=
  (2*pairing h w + e*pairing w w)/(scaleOf (h+e • w)+scaleOf h)

theorem step_change (h w : Dial) (e : ℝ) :
    scaleOf (h+e • w) - scaleOf h = e*stepSlope h w e := by
  have a := (positive_scale (h+e • w)).2
  have b := (positive_scale h).2
  have p := add_pos (positive_scale (h+e • w)).1 (positive_scale h).1
  rw [stepSlope,← mul_div_assoc]
  apply (eq_div_iff p.ne').mpr
  simp only [pairing,Prod.fst_add, Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    at a b ⊢
  linear_combination a-b

theorem step_account (h w : Dial) (e : ℝ) :
    price (wholeStep h (h+e • w)) = e^2*(bill w - stepSlope h w e ^ 2/2) := by
  have a := shift_gap h (h+e • w)
  rw [add_sub_cancel_left,(pass_cost _).2,step_change] at a
  have b : bill (e • w) = e^2 * bill w := by simp [bill,pairing]; ring
  rw [b] at a
  linarith

theorem limit_account (h w : Dial) (v : ℝ → Dial) (k : ℝ → ℝ)
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 w))
    (hk : Tendsto (fun e => k e * e^2) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun e => k e * price (wholeStep h (h+e • v e))) (𝓝[≠] 0)
      (𝓝 (rateCost h w)) := by
  have ss : Continuous (fun x : ℝ × Dial => stepSlope h x.2 x.1) := by
    unfold stepSlope
    refine Continuous.div ?_ ?_ (fun x =>
      (add_pos (positive_scale _).1 (positive_scale _).1).ne')
    · unfold pairing
      fun_prop
    · unfold scaleOf pairing
      fun_prop
  have s : stepSlope h w 0 = gainSlope h w := by
    have hp := (positive_scale h).1
    simp only [stepSlope,gainSlope,zero_smul,add_zero,zero_mul]
    field_simp
    ring
  have l := (ss.tendsto (0,w)).comp
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds hv)
  change Tendsto (fun e => stepSlope h (v e) e) _ (𝓝 (stepSlope h w 0)) at l
  rw [s] at l
  have bc : Continuous bill := by unfold bill pairing; fun_prop
  have a := hk.mul (((bc.tendsto w).comp hv).sub ((l.pow 2).div_const 2))
  have d : rateCost h w = 1*(bill w-gainSlope h w ^ 2/2) := by
    unfold rateCost tangentPrice bill
    ring
  rw [d]
  apply a.congr'
  filter_upwards with e
  simp only [Function.comp_apply,step_account,mul_assoc]

/-- A unit slope at an empty store fixes the scale of every
other slope. The calibration can be quite irregular. -/
theorem price_from_one_read (k : ℝ → ℝ)
    (unit : Tendsto (fun e => k e * price (wholeStep 0 (e • ((1,0):Dial))))
      (𝓝[≠] 0) (𝓝 (1/2 : ℝ))) (h w : Dial) (v : ℝ → Dial)
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 w)) :
    Tendsto (fun e => k e * price (wholeStep h (h+e • v e))) (𝓝[≠] 0)
      (𝓝 (rateCost h w)) := by
  apply limit_account _ _ _ _ hv
  have a : Continuous (fun e : ℝ => scaleOf (e • ((1,0) : Dial)) + 1) := by
    unfold scaleOf pairing
    fun_prop
  have b := unit.mul (a.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
  have d : (1/2:ℝ)*(scaleOf ((0:ℝ) • ((1,0):Dial))+1) = 1 := by
    simp [scaleOf,pairing]
    norm_num
  rw [d] at b
  apply b.congr'
  filter_upwards with e
  have s := (positive_scale (e • ((1,0):Dial))).2
  have c : comparePrice 0 (e • ((1,0):Dial)) = scaleOf (e • ((1,0):Dial))-1 := by
    simp [comparePrice,show scaleOf 0 = 1 by simp [scaleOf,pairing],pairing]
  rw [(direct_move ..).2.1,c]
  simp [pairing] at s ⊢
  linear_combination k e*s

/-- The cost is strictly positive on every nonzero slope even
at large amplitude. The twist component is charged in full. -/
theorem radial_discount (h w : Dial) :
    2*(scaleOf h)^2 * rateCost h w = pairing w w + spin h w ^ 2 ∧
      bill w - rateCost h w = (gainSlope h w)^2/2 := by
  have s := (positive_scale h).1
  constructor
  · unfold rateCost tangentPrice gainSlope
    field_simp
    rw [(positive_scale h).2]
    unfold pairing spin
    ring
  · unfold rateCost tangentPrice bill
    ring

end ExchangePhysics.ClockGravity
