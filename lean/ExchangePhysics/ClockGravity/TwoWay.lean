import ExchangePhysics.ClockGravity.Interaction

/-!
One localized rotating body. Two choices of signed spatial turn,
one per band. Read outside both bands using r and φ, or Q and φ.
The joint observation requires four trials with a common cost.
This is an open uniform estimate for the smooth equations.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def polarity (b : Bool) : ℝ := if b then 1 else -1

def twoBands (b : Rotor) (χ W : ℝ → ℝ) (R d e : ℝ) (m : ℝ → ℝ) (i j : Bool) :
    CutData :=
  let pick := fun r : ℝ => if r < R then activeCut b χ W (R-d) e (polarity i) m
    else activeCut b χ W (R+d) e (polarity j) m
  { h := fun r => (pick r).h r
    p := fun r => (pick r).p r
    w := fun r => (pick r).w r
    m := m }

def noJointPast (R d e : ℝ) (c : Bool → Bool → CrossingData) : Prop :=
  (∀ i j j', ∀ x ∈ causalTriangle (R-4*d) (R+d), MatchAt (c i j) (c i j') x) ∧
  (∀ j i i', ∀ x ∈ causalTriangle (R-d+e) (R+8*d), MatchAt (c i j) (c i' j) x)

def pulseRegion (R d : ℝ) (x : Label) :=
  R-3*d < -x.1 ∧ -x.1 < R-3*d/2 ∧ R+5*d < x.2 ∧ x.2 < R+7*d

def excess (b : Rotor) (c : CrossingData) (x : Label) :=
  stored (c.h x)-stored (b.f (c.r x),0)
def correctedGravity (k : ℝ) (b : Rotor) (c : CrossingData) (x : Label) :=
  mixedObserved c x-k*stored (b.f (c.r x),0)

theorem local_excess {k : ℝ} {c : CrossingData} {x : Label}
    (live : ThreeChanges k c x) (b : Rotor) :
    correctedGravity k b c x = k*excess b c x := by
  unfold correctedGravity excess
  rw [received_gravity live,mul_sub]

def jointObservation (k d e I K coeff : ℝ) (b : Rotor)
    (c : Bool → Bool → CrossingData) (a : Bool → Bool → Label) : Prop :=
  let u := joint fun i j => excess b (c i j) (a i j)
  let v := joint fun i j => correctedGravity k b (c i j) (a i j)
  |u-coeff*I^2*e^4| ≤ K*d*e^4 ∧ u ≤ coeff*I^2*e^4/2 ∧ u < 0 ∧ v = k*u ∧ v < 0

def readyToReply (b : Rotor) (g R : ℝ) :=
  let k := 4*Real.pi*g
  let f := b.f R
  let s := scaleOf (f,0)
  let j := b.j R
  let z := b.z R
  let L := z/j
  let F := freePart g b R
  let S := initialArea R k F (f,0)
  j < 0 ∧ s^2 < L^2 ∧ k*R^2*(s-1) < 1 ∧ 0 < f*j+R*(j^2+z^2) ∧
    0 < displacementSlope k R f F s L j S

def outsideSignals (b : Rotor) (g R d e K I φ : ℝ)
    (c : Bool → Bool → CrossingData) (Q : Bool → Bool → Label → ℝ) : Prop :=
  let k := 4*Real.pi*g
  let f := b.f R
  let s := scaleOf (f,0)
  let j := b.j R
  let z := b.z R
  let L := z/j
  let F := freePart g b R
  let S := initialArea R k F (f,0)
  ∃ a t : Bool → Bool → Label,
    (∀ i j, pulseRegion R d (a i j) ∧ pulseRegion R d (t i j) ∧
      (c i j).r (a i j) = R+2*d ∧ Q i j (t i j) = 0 ∧
      localAngle (c i j) (a i j) = φ ∧ localAngle (c i j) (t i j) = φ ∧
      R+d+2*e < (c i j).r (t i j)) ∧
    jointObservation k d e I K (sphereInteraction k R f F s L j) b c a ∧
    jointObservation k d e I K (matterInteraction k R f F s L j S z) b c t

def JointReply : Prop :=
  ∀ g q M R : ℝ, ∀ b : Rotor, ∀ χ W : ℝ → ℝ,
    0 < g → 0 < R → Localized g q M b → readyToReply b g R → Window χ W →
    (∀ t, |b.f R * deriv χ t| < b.z R/2) →
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ d e : ℝ, 0 < d → d < δ → 0 < e → e ≤ d/8 →
    let a := R-4*d
    let b' := R+8*d
    let D := R+2*d
    let I := ∫ t in (0:ℝ)..1, χ t
    let t₀ := d*b.z R/b.f R
    ∃ B : ℝ, ∃ m : ℝ → ℝ, ∃ c : Bool → Bool → CrossingData,
      ∃ Q : Bool → Bool → Label → ℝ,
        let u := twoBands b χ W R d e m
        0 < a ∧ M < B ∧ B ≤ M+K*e ∧ B < q ∧
        (∀ i j, InitialTwins (u true true) (u i j) ∧ Initial g q B (u i j) ∧
          Released g a b' (u i j) (c i j) ∧ livingPath a b' D (c i j) (Q i j)) ∧
        noJointPast R d e c ∧
        ∀ φ ∈ Set.Icc (4*t₀) (9*t₀/2), outsideSignals b g R d e K I φ c Q

def ReturningBodies : Prop :=
  ∃ q₀ c R : ℝ, 0 < R ∧ 0 < c ∧ c < q₀ ∧
    ∀ g q : ℝ, 0 < g → g < c → |q-q₀| < c →
      ∃ b : Rotor, ∃ M : ℝ, Localized g q M b ∧ readyToReply b g R

end ExchangePhysics.ClockGravity
