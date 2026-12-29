import ExchangePhysics.ClockGravity.MovingRead

/-!
Two independent choices in disjoint bands. Only a response to
both of them can survive subtraction of the two separate signals.
The outgoing read uses the actual mixed change of the area radius
and its opening product, and can be compared to the stored price.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

abbrev FourRuns := Bool → Bool → ℝ
def joint (u : FourRuns) : ℝ :=
  (u true true-u true false-u false true+u false false)/4
def innerOdd (u : FourRuns) : ℝ :=
  (u true true+u true false-u false true-u false false)/4
def outerOdd (u : FourRuns) : ℝ :=
  (u true true-u true false+u false true-u false false)/4
def meanRun (u : FourRuns) : ℝ :=
  (u true true+u true false+u false true+u false false)/4

theorem joint_product (u v : FourRuns) :
    joint (fun a b => u a b*v a b) =
      meanRun u*joint v + joint u*meanRun v +
      innerOdd u*outerOdd v + outerOdd u*innerOdd v := by
  unfold joint meanRun innerOdd outerOdd
  ring

theorem independent_release (u : FourRuns) :
    joint u = 0 ↔ ∃ a b : Bool → ℝ, ∀ i j, u i j = a i + b j := by
  unfold joint
  constructor
  · intro h
    refine ⟨fun i => u i false, fun j => u false j-u false false, ?_⟩
    intro i j
    cases i <;> cases j <;> dsimp only <;> linarith
  · rintro ⟨a,b,h⟩
    simp only [h]
    ring

theorem one_query_suffices (u : FourRuns) {c : ℝ} (bound : joint u ≤ -c) :
    u true true-u true false ≤ -2*c ∨ 2*c ≤ u false true-u false false := by
  unfold joint at bound
  by_cases h : u true true-u true false ≤ -2*c
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem one_message_suffices (u : FourRuns) {c : ℝ} (bound : joint u ≤ -c) :
    u true true-u false true ≤ -2*c ∨ 2*c ≤ u true false-u false false := by
  unfold joint at bound
  by_cases h : u true true-u false true ≤ -2*c
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- At fixed x the two moving strips are disjoint. The integral
of each indicator is bounded by e. The same bound works at fixed y.
Only the constant terms along that leg must be charged for its length. -/
theorem double_front_leg {N e d a b c t : ℝ}
    (hn : 0 < N) (he : 0 < e) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    let A := N*e^2+e*a
    let B := N*e^2+e*b
    d*A*B+e^2*(A+B) ≤
      (d+2/N)*frontWeight N e a c*frontWeight N e b t := by
  let A := N*e^2+e*a
  let B := N*e^2+e*b
  have pa : 0 ≤ A := by unfold A; positivity
  have pb : 0 ≤ B := by unfold B; positivity
  have h : d*A*B+e^2*(A+B) ≤ (d+2/N)*A*B := by
    field_simp
    unfold A B
    linarith only [show 0 ≤ N*e^3*a by positivity, show 0 ≤ N*e^3*b by positivity,
      show 0 ≤ e^2*a*b by positivity]
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (show A ≤ frontWeight N e a c from
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) he.le))
      (by positivity))
    (show B ≤ frontWeight N e b t from
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) he.le))
    pb (by unfold frontWeight; positivity))

/-- Observed using the mixed change of the radius and two opening
rates. O = exp l is the two-way normalization. -/
def mixedReading (r O α β change : ℝ) :=
  4*change/(r*O)+(1-openRun O α β)/r^2

theorem local_gravity_read {r O : ℝ} (hr : 0 < r) (ho : 0 < O)
    (α β k : ℝ) (h : Dial) :
    mixedReading r O α β (areaStep r O k α β h) = k*stored h := by
  unfold mixedReading areaStep openRun share
  field_simp
  ring

theorem mixed_invariant {r O a b : ℝ} (hr : 0 < r) (ho : 0 < O)
    (ha : 0 < a) (hb : 0 < b) (α β S : ℝ) :
    mixedReading r (a*b*O) (a*α) (b*β) (a*b*S) = mixedReading r O α β S := by
  unfold mixedReading openRun
  field_simp

def mixedObserved (c : CrossingData) (x : Label) :=
  mixedReading (c.r x) (Real.exp (c.l x)) (alongU c.r x) (alongV c.r x)
    (alongV (alongU c.r) x)

theorem received_gravity {k : ℝ} {c : CrossingData} {x : Label}
    (live : ThreeChanges k c x) : mixedObserved c x = k*stored (c.h x) := by
  unfold mixedObserved
  rw [live.2.1]
  exact local_gravity_read live.1 (Real.exp_pos _) _ _ _ _

theorem four_gravity (k : ℝ) (u v : FourRuns)
    (link : ∀ a b, u a b = k*v a b) :
    joint u = k*joint v := by
  simp only [joint,link]
  ring

end ExchangePhysics.ClockGravity
