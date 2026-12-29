import ExchangePhysics.ClockGravity.Optics

/-!
A rotating localized solution is a moving writing. Here the radial
problem is specified separately from the evolution in physical time.
The reduction works at every time and keeps the actual charge,
both components of the writing, and both mass derivatives.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

def sphere (r : ℝ) : ℝ := 4*Real.pi*r^2
def hand (θ : ℝ) : Dial := (Real.cos θ, Real.sin θ)
def turns (ω t : ℝ) : Dial := hand (ω*t)
def atHand (x θ : ℝ) : Dial := x • hand θ
def acrossHand (x θ : ℝ) : Dial := x • quarter (hand θ)

theorem hand_unit (θ : ℝ) : pairing (hand θ) (hand θ) = 1 := by
  simp only [pairing, hand]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem hand_derivatives (x ω t : ℝ) :
    HasDerivAt (fun y => atHand x (ω*y)) (acrossHand (ω*x) (ω*t)) t ∧
    HasDerivAt (fun y => acrossHand x (ω*y)) (atHand (-ω*x) (ω*t)) t := by
  have d : HasDerivAt (fun y : ℝ => ω*y) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have a := d.cos.const_mul x
  have b := d.sin.const_mul x
  constructor
  · convert a.prodMk b using 1
    ext <;> simp [acrossHand, quarter, hand] <;> ring
  · have n := (d.sin.neg).const_mul x
    convert n.prodMk a using 1
    ext <;> simp [atHand, hand] <;> ring

theorem hand_price (x θ : ℝ) :
    scaleOf (atHand x θ) = scaleOf (x,0) := by
  have e : pairing (atHand x θ) (atHand x θ) = pairing (x,0) (x,0) := by
    simp only [pairing, atHand, hand, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination x^2 * Real.sin_sq_add_cos_sq θ
  rw [scaleOf,e,scaleOf]

theorem in_rotation (x z j θ : ℝ) :
    let h := atHand x θ
    let p := acrossHand z θ
    let w := atHand j θ
    stored h = stored (x,0) ∧ kinetic p w = (z^2+j^2)/2 ∧
    spin h p = x*z ∧ spin h w = 0 ∧ pairing p w = 0 := by
  refine ⟨congrArg (· - 1) (hand_price x θ), ?_, ?_, ?_, ?_⟩
  all_goals simp [kinetic, bill, pairing, spin, acrossHand, quarter, atHand, hand]
  · linear_combination (z^2+j^2)/2 * Real.sin_sq_add_cos_sq θ
  · linear_combination x*z * Real.sin_sq_add_cos_sq θ
  · ring
  · ring

/-- f is the amplitude, j its derivative, z the magnitude of the
signed time row, B the exterior weight. They are radial functions. -/
structure Rotor where
  f : ℝ → ℝ
  j : ℝ → ℝ
  z : ℝ → ℝ
  B : ℝ → ℝ
  m : ℝ → ℝ
  ω : ℝ

def freePart (g : ℝ) (b : Rotor) (r : ℝ) := room g r (b.m r)
def pace (g : ℝ) (b : Rotor) (r : ℝ) := b.B r * freePart g b r
def rollBill (b : Rotor) (r : ℝ) := sphere r * ((b.z r)^2+(b.j r)^2)/2
def restBill (b : Rotor) (r : ℝ) := sphere r * stored (b.f r,0)
def turnBill (b : Rotor) (r : ℝ) := sphere r * b.f r * b.z r
def down (g : ℝ) (b : Rotor) (r : ℝ) := sphere r * pace g b r * b.j r
def rotorForce (b : Rotor) (r : ℝ) :=
  sphere r * (b.B r * b.f r / scaleOf (b.f r,0) - b.ω * b.z r)
def RotatesAt (g : ℝ) (b : Rotor) (r : ℝ) : Prop :=
  HasDerivAt b.f (b.j r) r ∧
  pace g b r * b.z r = b.ω * b.f r ∧
  HasDerivAt (down g b) (rotorForce b r) r ∧
  HasDerivAt b.m (freePart g b r * rollBill b r + restBill b r) r ∧
  HasDerivAt b.B (-slope g r * rollBill b r * b.B r) r

def bodyH (b : Rotor) (t r : ℝ) := atHand (b.f r) (b.ω*t)
def bodyP (b : Rotor) (t r : ℝ) := acrossHand (b.z r) (b.ω*t)
def bodyW (b : Rotor) (t r : ℝ) := atHand (b.j r) (b.ω*t)
def forceFlux (g : ℝ) (b : Rotor) (t r : ℝ) :=
  (sphere r * pace g b r) • bodyW b t r

/-- Full evolution at t,r. The divergent form of the momentum law
allows a direct comparison with the outside energy generator. -/
def MovesAt (g : ℝ) (b : Rotor) (t r : ℝ) : Prop :=
  HasDerivAt (bodyH b t) (bodyW b t r) r ∧
  HasDerivAt (fun s => bodyH b s r) (pace g b r • bodyP b t r) t ∧
  (∃ L : Dial, HasDerivAt (forceFlux g b t) L r ∧
    HasDerivAt (fun s => sphere r • bodyP b s r)
      (L - (b.B r * sphere r) • gradCost (bodyH b t r)) t) ∧
  HasDerivAt b.m
    (sphere r * radialBill (freePart g b r) (bodyH b t r) (bodyP b t r) (bodyW b t r)) r ∧
  HasDerivAt (fun _ : ℝ => b.m r)
    (pace g b r * sphere r * freePart g b r * pairing (bodyP b t r) (bodyW b t r)) t ∧
  HasDerivAt b.B
    (-slope g r * (sphere r * kinetic (bodyP b t r) (bodyW b t r)) * b.B r) r ∧
  sphere r * spin (bodyH b t r) (bodyP b t r) = turnBill b r ∧
  spin (bodyH b t r) (bodyW b t r) = 0

theorem live_rotor {g r : ℝ} {b : Rotor} (rot : RotatesAt g b r) (t : ℝ) :
    MovesAt g b t r := by
  obtain ⟨f, z, j, m, B⟩ := rot
  obtain ⟨k,v,s,u,l⟩ := in_rotation (b.f r) (b.z r) (b.j r) (b.ω*t)
  refine ⟨f.smul_const _, ?_, ⟨atHand (rotorForce b r) (b.ω*t), ?_, ?_⟩,
    ?_, ?_, ?_, ?_, u⟩
  · unfold bodyP
    rw [acrossHand, smul_smul,z]
    exact (hand_derivatives (b.f r) b.ω t).1
  · have H : forceFlux g b t = (fun x => down g b x • hand (b.ω*t)) := by
      funext x
      unfold forceFlux bodyW atHand down
      rw [smul_smul]
    rw [H]
    exact j.smul_const _
  · have H : (fun y => sphere r • bodyP b y r) =
        (fun y => acrossHand (sphere r * b.z r) (b.ω*y)) := by
      funext y
      rw [bodyP, acrossHand, smul_smul]
      rfl
    rw [H]
    convert (hand_derivatives (sphere r * b.z r) b.ω t).2 using 1
    unfold gradCost bodyH
    rw [hand_price]
    unfold atHand rotorForce
    rw [smul_smul,smul_smul,← sub_smul]
    congr 1
    ring
  · unfold bodyH bodyP bodyW radialBill
    rw [k,v]
    convert m using 1
    unfold rollBill restBill
    ring
  · unfold bodyP bodyW
    rw [l,mul_zero]
    exact hasDerivAt_const _ _
  · unfold bodyP bodyW
    rw [v,← mul_div_assoc]
    exact B
  · unfold bodyH bodyP turnBill
    rw [s, mul_assoc]

/-- The whole history is periodic. At half a cycle the actual signed
writing reverses even though all three local prices agree. -/
theorem actual_tick (b : Rotor) (r t : ℝ) (hw : 0 < b.ω) :
    bodyH b (t+2*Real.pi/b.ω) r = bodyH b t r ∧
    bodyH b (t+Real.pi/b.ω) r = -bodyH b t r := by
  have h : b.ω*(t+2*Real.pi/b.ω) = b.ω*t+2*Real.pi := by field_simp
  have j : b.ω*(t+Real.pi/b.ω) = b.ω*t+Real.pi := by field_simp
  simp [bodyH, atHand, hand, h,j]

/-- Smooth localized radial data, with free asymptotic time and no
additional boundary source. The integrals count every radius once. -/
def Localized (g q M : ℝ) (b : Rotor) : Prop :=
  0 < b.ω ∧ b.ω < 1 ∧ 0 < M ∧ M < q ∧ b.m 0 = 0 ∧ b.j 0 = 0 ∧
  HasDerivAt b.f 0 0 ∧ Continuous b.f ∧ Continuous b.j ∧ Continuous b.z ∧ Continuous b.B ∧
  Continuous b.m ∧ Tendsto b.B atTop (𝓝 1) ∧ Tendsto b.m atTop (𝓝 M) ∧
  (∀ r, 0 ≤ r → 0 < b.f r ∧ 0 < b.B r ∧ 0 < freePart g b r) ∧
  (∀ r, 0 < r → RotatesAt g b r) ∧
  MeasureTheory.IntegrableOn (turnBill b) (Set.Ioi 0) ∧
  (∫ r in Set.Ioi (0:ℝ), turnBill b r) = q ∧
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ r, 0 ≤ r →
    |b.f r| + |b.j r| + |b.z r| ≤ C * Real.exp (-a*r)

/-- Open function-space statement for the persistent branch.
Nonzero g and an open interval of charges are essential. -/
def WeakBodyFamily : Prop :=
  ∃ q₀ d : ℝ, 0 < d ∧ d < q₀ ∧ ∀ g q : ℝ, 0 ≤ g → g < d → |q-q₀| < d →
    ∃ M : ℝ, ∃ b : Rotor, Localized g q M b

end ExchangePhysics.ClockGravity
