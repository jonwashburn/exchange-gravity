import ExchangePhysics.ClockGravity.FixedDelay

/-!
A receiver at a fixed distance from the sending band as the
band narrows. Its event labels are its conserved turn and its
own phase. This specifies the full uniform small-width estimate.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

def localScale (b : Rotor) (W : ℝ → ℝ) (R e : ℝ) :=
  (∫ r in R-e..R+2*e, turnBill b r*(1-W ((r-R)/e))) /
  (∫ r in R-e..R+2*e, sphere r*b.f r*b.j r/r*(1-W ((r-R)/e)))

def turningZ (b : Rotor) (W : ℝ → ℝ) (R e r : ℝ) :=
  let w := W ((r-R)/e)
  w*b.z r+(1-w)*(localScale b W R e/r)*b.j r

def activeCut (b : Rotor) (χ W : ℝ → ℝ) (R e sign : ℝ) (m : ℝ → ℝ) : CutData :=
  let θ := twistShape b χ R e
  { h := fun r => atHand (b.f r) (sign*θ r)
    w := fun r => bend (b.f r) (b.j r) (sign*θ r) (sign*deriv θ r)
    p := fun r => turningTime (localScale b W R e/r) (b.f r)
      (turningZ b W R e r) (sign*θ r) (sign*deriv θ r)
    m := m }

def materialSpeed (c : CrossingData) (x : Label) :=
  Real.sqrt (intrinsicSq (Real.exp (c.l x)) (c.h x) (alongU c.h x) (alongV c.h x))
def localAngle (c : CrossingData) (x : Label) :=
  Real.arctan ((c.h x).2/(c.h x).1)

def livingPath (a b D : ℝ) (c : CrossingData) (q : Label → ℝ) : Prop :=
  q (launchPoint D) = 0 ∧
    ∀ x ∈ causalTriangle a b,
      let h := c.h x
      let l := c.r x
      ContDiffAt ℝ 1 q x ∧ 0 < h.1 ∧
      alongU q x = -sphere l * spin h (alongU c.h x) ∧
      alongV q x = sphere l * spin h (alongV c.h x) ∧
      alongU q x < 0 ∧ 0 < alongV q x

def readsNow (R d e φ : ℝ) (c : CrossingData) (q : Label → ℝ) (x : Label) :=
  x ∈ causalTriangle (R-10*d) (R+4*d) ∧ -x.1 < R-e ∧ R+2*e < x.2 ∧
    q x = 0 ∧ localAngle c x = φ

def movingOmega (b : Rotor) (g r : ℝ) := b.ω/(b.B r*Real.sqrt (freePart g b r))

def atShift (b : Rotor) (R : ℝ) := comovingShift R (b.f R)
  (b.j R) (b.z R / b.j R) (b.z R)
def velocityCoeff (b : Rotor) (g R : ℝ) :=
  rateGap (localTail b g R) (4*Real.pi*g) (b.z R) (freePart g b R)
    (deriv (movingOmega b g) R) (atShift b R)
def openingCoeff (b : Rotor) (g R : ℝ) :=
  roomGap (4*Real.pi*g) R (b.f R) (b.z R) (freePart g b R)
    (scaleOf (b.f R,0)) (b.z R / b.j R) (deriv (freePart g b) R) (atShift b R)

def transferred (u : Reception) (φ d e K I : ℝ) (b : Rotor) (g R : ℝ) : Prop :=
  let v := observed u materialSpeed φ
  let G := observed u detectedRoom φ
  let a := observed u CrossingData.r φ
  v < 0 ∧ G < 0 ∧
  |v-velocityCoeff b g R*I*e^2| ≤ K*d*e^2 ∧
  |G-openingCoeff b g R*I*e^2| ≤ K*d*e^2 ∧
  |a-atShift b R*I*e^2| ≤ K*d*e^2

/-- The same matter labels, a finite waiting time and a fixed
interval of received phase, independent of the small width e.
The only control after launch is evolution by the local equations. -/
def MaterialRead : Prop :=
  ∀ g q M R : ℝ, ∀ b : Rotor, ∀ χ W : ℝ → ℝ,
    0 < g → 0 < R → Localized g q M b → Window χ W →
    b.j R < 0 → 0 < localTail b g R →
    velocityCoeff b g R < 0 → openingCoeff b g R < 0 →
    (∀ s, |b.f R * deriv χ s| < b.z R/2) →
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ d e : ℝ, 0 < d → d < δ → 0 < e → e ≤ d/8 →
    let a := R-10*d
    let b' := R+4*d
    let D := R-3*d
    let I := ∫ t in (0:ℝ)..1, χ t
    let t₀ := d*b.z R/b.f R
    ∃ u : Reception, ∃ Q S : Label → ℝ,
      let m := activeCut b χ W R e 1 u.enclosed
      let n := activeCut b χ W R e (-1) u.enclosed
      0 < a ∧ M < u.total ∧ u.total ≤ M+K*e ∧
      InitialTwins m n ∧ Initial g q u.total m ∧ Initial g q u.total n ∧
      Released g a b' m u.plus ∧ Released g a b' n u.minus ∧
      livingPath a b' D u.plus Q ∧ livingPath a b' D u.minus S ∧
      (∀ x ∈ causalTriangle a R, MatchAt u.plus u.minus x ∧ Q x = S x) ∧
      ∀ φ ∈ Set.Icc (11*t₀/2) (6*t₀),
        readsNow R d e φ u.plus Q (u.hit φ) ∧
        readsNow R d e φ u.minus S (u.alt φ) ∧ transferred u φ d e K I b g R

/-- The target includes a nonempty open range of weakly coupled
bodies to which the read applies. No measured constants here. -/
def UsableBodies : Prop :=
  ∃ q₀ c : ℝ, 0 < c ∧ c < q₀ ∧
    ∀ g q : ℝ, 0 < g → g < c → |q-q₀| < c →
      ∃ b : Rotor, ∃ M R : ℝ, Localized g q M b ∧ 0 < R ∧
        b.j R < 0 ∧ 0 < localTail b g R ∧ deriv (freePart g b) R = 0 ∧
        velocityCoeff b g R < 0 ∧ openingCoeff b g R < 0

end ExchangePhysics.ClockGravity
