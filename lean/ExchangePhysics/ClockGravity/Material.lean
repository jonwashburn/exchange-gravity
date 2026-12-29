import ExchangePhysics.ClockGravity.Cauchy

/-!
A clock and a material label formed by two readings of the same
motion. For ψ=r h the turn equation is a closed differential, with
Q_u=−4π ψ×ψ_u and Q_v=4π ψ×ψ_v. Where the two turns are positive
Q follows the matter and the phase is its own increasing clock.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

def turnU (h a : Dial) : ℝ := -4*Real.pi*spin h a
def turnV (h b : Dial) : ℝ := 4*Real.pi*spin h b
def phaseChange (h a : Dial) : ℝ := spin h a / pairing h h
def countSize (h : Dial) : ℝ := 4*Real.pi*pairing h h

/-- The mixed derivatives of the two Q readings agree by the
same propagation equation, for any value of the mass coefficient. -/
theorem material_label (h X Y : Dial) (P : ℝ) :
    turnU Y X + turnU h ((-P) • h) = turnV X Y + turnV h ((-P) • h) := by
  simp [turnU,turnV,spin]
  ring

theorem initial_label (r : ℝ) (h p w : Dial) :
    turnV (r • h) ((1/2:ℝ) • h + r • cv p w) -
    turnU (r • h) ((-1/2:ℝ) • h + r • cu p w) = sphere r * spin h p := by
  simp [turnV,turnU,cu,cv,spin,sphere]
  ring

theorem count_front {h : Dial} (pos : 0 < pairing h h) (X Y : Dial) :
    turnU h X = -countSize h * phaseChange h X ∧
    turnV h Y = countSize h * phaseChange h Y := by
  unfold turnU turnV countSize phaseChange
  constructor <;> field_simp

/-- C = 4π|ψ|². x and y are the two phase derivatives. When
both are positive the labels have a nonzero Jacobian. A causal
comparison over a finite element is exact, in both directions. -/
theorem own_coordinates {x y C : ℝ} (u : 0 < x) (v : 0 < y) (s : 0 < C) (a b : ℝ) :
    0 < x*(C*y) - y*(-C*x) ∧
    (x*a+y*b)^2 - ((-C*x*a+C*y*b)/C)^2 = 4*x*y*a*b ∧
    (a*b = 0 ↔ (-C*x*a+C*y*b)^2 = C^2*(x*a+y*b)^2) := by
  have h : (x*a+y*b)^2 - ((-C*x*a+C*y*b)/C)^2 = 4*x*y*a*b := by
    field_simp
    ring
  refine ⟨by nlinarith [show 0 < x*C*y by positivity], h, ?_⟩
  have e : (-C*x*a+C*y*b)^2 - C^2*(x*a+y*b)^2 = -(4*C^2*x*y)*(a*b) := by ring
  have n : -(4*C^2*x*y) ≠ 0 := neg_ne_zero.mpr (by positivity)
  conv_rhs => rw [← sub_eq_zero,e,mul_eq_zero]
  simp [n]

/-- The radius gradient in (phase,Q) and the proper frequency
give the original opening product. There is no independent field
in this change of coordinates. -/
theorem material_room {O x y C : ℝ} (ho : 0 < O) (hx : 0 < x) (hy : 0 < y)
    (rφ rQ : ℝ) :
    openRun O (x*(rφ-C*rQ)) (y*(rφ+C*rQ)) =
    (4*x*y/O)*(C^2*rQ^2-rφ^2) := by
  unfold openRun
  field_simp
  ring

/-- The signed proper rate in the rest frame of the turn
is the norm of its phase gradient. Both null derivatives count
the same local phase per exchange of the two runs. -/
def intrinsicSq (O : ℝ) (h a b : Dial) :=
  4 * phaseChange h a * phaseChange h b / O

theorem material_clock {α β O : ℝ} (ha : α ≠ 0) (hb : β ≠ 0) (ho : 0 < O)
    (h a b : Dial) (hp : 0 < pairing h h) :
    let p := timeRate β⁻¹ α⁻¹ b a
    let w := spaceRate β⁻¹ α⁻¹ b a
    intrinsicSq O h a b =
      openRun O α β * (phaseChange h p ^ 2 - phaseChange h w ^ 2) := by
  simp only [intrinsicSq,phaseChange,spin,openRun,timeRate,spaceRate,Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  field_simp
  ring

/-- Constant Q means the two null comparisons count equal
phase. This is a timelike path even during the twist if x,y>0. -/
theorem carried_tick {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < C) :
    0 < y/x ∧ -C*x*(y/x)+C*y = 0 ∧ x*(y/x)+y = 2*y ∧
    ∀ t : ℝ, -C*x*t+C*y = 0 → t = y/x := by
  refine ⟨div_pos hy hx,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · intro t e
    apply (eq_div_iff hx.ne').2
    apply mul_left_cancel₀ hc.ne'
    linarith

/-- Difference of the flux integrals. Mean row r, signed
difference d, respective derivatives R,D. The first pair of terms
on the right is exactly the endpoint derivative. -/
theorem label_integral (p q X Y : Dial) :
    spin p X - spin q Y =
      (spin (midpointRow X Y) (p-q) + spin (midpointRow p q) (X-Y)) +
        2*spin (p-q) (midpointRow X Y) := by
  simp [spin,midpointRow]
  ring

end ExchangePhysics.ClockGravity
