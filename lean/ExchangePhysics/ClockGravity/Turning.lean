import ExchangePhysics.ClockGravity.WholeLaw

/-!
One exact all-time test of the complete transfer. Reuse Rotor
with amplitude f = sinh a, priced radial row j = a' and
transverse time row z. The actual radial derivative is s j.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

def rotorGain (b : Rotor) (r : ℝ) := scaleOf (b.f r,0)
def turnForce (b : Rotor) (r : ℝ) :=
  sphere r * (b.B r*b.f r - b.ω*rotorGain b r*b.z r)
def turnSlope (b : Rotor) (t r : ℝ) :=
  atHand (rotorGain b r * b.j r) (b.ω*t)
def turnFlux (g : ℝ) (b : Rotor) (t r : ℝ) :=
  (sphere r*pace g b r) • turnSlope b t r

def DirectRotorAt (g : ℝ) (b : Rotor) (r : ℝ) : Prop :=
  HasDerivAt b.f (rotorGain b r*b.j r) r ∧
  HasDerivAt (rotorGain b) (b.f r*b.j r) r ∧
  pace g b r*b.z r = b.ω*b.f r ∧
  HasDerivAt (down g b) (turnForce b r) r ∧
  HasDerivAt b.m (freePart g b r*rollBill b r+restBill b r) r ∧
  HasDerivAt b.B (-slope g r*rollBill b r*b.B r) r

theorem turn_rows (f z j θ : ℝ) :
    let s := scaleOf (f,0)
    let h := atHand f θ
    let p := acrossHand z θ
    let w := atHand (s*j) θ
    shortRow h p = p ∧ shortRow h w = atHand j θ ∧
    tangentPrice h p w = 0 ∧ tangentPrice h p p = z^2 ∧
    tangentPrice h w w = j^2 := by
  intro s h p w
  have a : pairing h p = 0 := by
    simp [pairing,h,p,atHand,acrossHand,quarter,hand]
    ring
  have b : shortRow h p = p := by simp [shortRow,gainSlope,a]
  have l : pairing h (atHand j θ) = f*j := by
    simp [h,atHand,hand,pairing]
    linear_combination f*j*Real.sin_sq_add_cos_sq θ
  have d : f^2 = s^2-1 := by
    have v : s^2 = 1+pairing (f,0) (f,0) := (positive_scale (f,0)).2
    simp [pairing] at v
    nlinarith
  have k : j+f*j/(s+1)*f = s*j := by
    have u : 0 < s := (positive_scale (f,0)).1
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*j) d]
  have c : shortRow h w = atHand j θ := by
    have m : fullRow h (atHand j θ) = w := by
      rw [fullRow,l,show scaleOf h = s from hand_price f θ]
      unfold w h atHand
      rw [smul_smul,← add_smul,k]
    rw [← m,(row_inverse ..).2]
  refine ⟨b,c,?_,?_,?_⟩
  · rw [← (priced_rows h p w).1,b,c]
    exact (in_rotation f z j θ).2.2.2.2
  · rw [← (priced_rows h p p).1,b]
    simp [p,pairing,acrossHand,quarter,hand]
    linear_combination z^2 * Real.sin_sq_add_cos_sq θ
  · rw [← (priced_rows h w w).1,c]
    simp [pairing,atHand,hand]
    linear_combination j^2 * Real.sin_sq_add_cos_sq θ

def turnMotion (g : ℝ) (b : Rotor) (t r : ℝ) : Prop :=
  let h := bodyH b t r
  let p := bodyP b t r
  let w := turnSlope b t r
  let F := freePart g b r
  let v := tangentPrice h p p
  let u := tangentPrice h w w
  HasDerivAt (bodyH b t) w r ∧
  HasDerivAt (fun s => bodyH b s r) (pace g b r • p) t ∧
  (∃ L : Dial, HasDerivAt (turnFlux g b t) L r ∧
    HasDerivAt (fun s => sphere r • bodyP b s r)
      (L - (sphere r*b.B r*(scaleOf h-F*(v-u))) • h) t) ∧
  HasDerivAt b.m (sphere r * (F*((v+u)/2)+stored h)) r ∧
  HasDerivAt (fun _ : ℝ => b.m r)
    (pace g b r*sphere r*F*tangentPrice h p w) t ∧
  HasDerivAt b.B (-slope g r*(sphere r*((v+u)/2))*b.B r) r ∧
  sphere r * spin h p = turnBill b r ∧ spin h w = 0

theorem rotating_motion {g r : ℝ} {b : Rotor} (rot : DirectRotorAt g b r) (t : ℝ) :
    turnMotion g b t r := by
  obtain ⟨f,s,z,j,m,B⟩ := rot
  have v : (rotorGain b r)^2 = 1+(b.f r)^2 := by
    have a := (positive_scale (b.f r,0)).2
    simp [pairing] at a
    unfold rotorGain
    nlinarith
  obtain ⟨_,_,n,o,q⟩ := turn_rows (b.f r) (b.z r) (b.j r) (b.ω*t)
  obtain ⟨k,_,l,i,_⟩ := in_rotation (b.f r) (b.z r) (rotorGain b r*b.j r) (b.ω*t)
  unfold turnMotion bodyH bodyP turnSlope
  dsimp only
  unfold rotorGain at i ⊢
  rw [n,o,q,k,l,i]
  refine ⟨f.smul_const _,?_,?_,?_,?_,?_,by unfold turnBill; ring,rfl⟩
  · rw [acrossHand,smul_smul,z]
    exact (hand_derivatives (b.f r) b.ω t).1
  · let L := b.f r*b.j r*down g b r + rotorGain b r*turnForce b r
    refine ⟨atHand L (b.ω*t),?_,?_⟩
    · have e : turnFlux g b t =
          fun x => (rotorGain b x*down g b x) • hand (b.ω*t) := by
        funext x
        unfold turnFlux turnSlope atHand down
        rw [smul_smul]
        congr 1
        ring
      rw [e]
      exact (s.mul j).smul_const _
    · have e : (fun y => sphere r • bodyP b y r) =
          (fun y => acrossHand (sphere r*b.z r) (b.ω*y)) := by
        funext y
        rw [bodyP,acrossHand,smul_smul]
        rfl
      change HasDerivAt (fun y => sphere r • bodyP b y r) _ t
      rw [e,hand_price]
      convert (hand_derivatives (sphere r*b.z r) b.ω t).2 using 1
      unfold atHand
      rw [smul_smul,← sub_smul]
      congr 1
      change L - sphere r*b.B r*(rotorGain b r-freePart g b r*((b.z r)^2-(b.j r)^2))*b.f r =
        -b.ω*(sphere r*b.z r)
      unfold L turnForce down pace
      unfold pace at z
      linear_combination
        -sphere r*b.ω*b.z r*v + sphere r*b.f r*b.z r*z
  · convert m using 1
    unfold rollBill restBill
    ring
  · rw [mul_zero]
    exact hasDerivAt_const _ _
  · convert B using 1
    unfold rollBill
    ring

def SelfHeld (g Q M : ℝ) (b : Rotor) : Prop :=
  0 < b.ω ∧ b.ω < 1 ∧ 0 < M ∧ M < Q ∧ b.m 0 = 0 ∧ b.j 0 = 0 ∧
  HasDerivAt b.f 0 0 ∧ Continuous b.f ∧ Continuous b.j ∧ Continuous b.z ∧
  Continuous b.B ∧ Continuous b.m ∧ Tendsto b.B atTop (𝓝 1) ∧ Tendsto b.m atTop (𝓝 M) ∧
  (∀ r, 0 ≤ r → 0 < b.f r ∧ 0 < b.B r ∧ 0 < freePart g b r) ∧
  (∀ r, 0 < r → DirectRotorAt g b r ∧ b.j r < 0) ∧
  MeasureTheory.IntegrableOn (turnBill b) (Set.Ioi 0) ∧
  (∫ r in Set.Ioi (0:ℝ), turnBill b r) = Q ∧
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ r, 0 ≤ r →
    |b.f r| + |b.j r| + |b.z r| ≤ C * Real.exp (-a*r)

/-- The existence and binding target. -/
def DiluteFamily : Prop :=
  ∀ g : ℝ, 0 < g → ∃ d I : ℝ, 0 < d ∧ 0 < I ∧
    ∃ Q M : ℝ → ℝ,
    (∀ e, 0 < e → e < d → ∃ b : Rotor, SelfHeld g (Q e) (M e) b ∧ b.ω^2 = 1-e^2) ∧
    Tendsto (fun e => g*Q e/e) (𝓝[>] 0) (𝓝 I) ∧
    Tendsto (fun e => g*(M e-Q e)/e^3) (𝓝[>] 0) (𝓝 (-I/6))

end ExchangePhysics.ClockGravity
