import ExchangePhysics.ClockGravity.Transfer

/-!
Open smooth Cauchy construction and measured consequences.
A polar spacelike preparation, fixed area receiver and a tagged
incoming run determined by its initial area. The three initial
rows in each test are generated from the same localized body.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

def causalTriangle (a b : ℝ) : Set Label := {x | a ≤ -x.1 ∧ -x.1 ≤ x.2 ∧ x.2 ≤ b}
def launchPoint (r : ℝ) : Label := (-r,r)

def Released (g a b : ℝ) (w : CutData) (c : CrossingData) : Prop :=
  let k := 4*Real.pi*g
  let s := causalTriangle a b
  FlowsOn k c s ∧
  (∀ x ∈ s, alongU c.r x < 0 ∧ 0 < alongV c.r x ∧ sideU k c x = 0 ∧ sideV k c x = 0) ∧
  ∀ r ∈ Set.Icc a b,
    let x := launchPoint r
    let F := room g r (w.m r)
    c.r x = r ∧ c.h x = w.h r ∧ c.l x = -Real.log F ∧
    alongU c.r x = -1/2 ∧ alongV c.r x = 1/2 ∧
    alongU c.h x = cu (w.p r) (w.w r) ∧ alongV c.h x = cv (w.p r) (w.w r) ∧
    alongU c.l x = initialLu r k F (w.h r) (w.p r) (w.w r) ∧
    alongV c.l x = initialLv r k F (w.h r) (w.p r) (w.w r)

def Window (χ W : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 χ ∧ ContDiff ℝ 3 W ∧
  (∀ s, 0 ≤ χ s ∧ 0 ≤ W s ∧ W s ≤ 1) ∧
  (∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < χ s) ∧
  (∀ s ∉ Set.Ioo (0:ℝ) 1, χ s = 0) ∧
  (∀ s ∈ Set.Icc (0:ℝ) 1, W s = 0) ∧
  (∀ s ∉ Set.Ioo (-1:ℝ) 2, W s = 1)

def twistShape (b : Rotor) (χ : ℝ → ℝ) (R e r : ℝ) :=
  Real.arcsin (e*R*b.f R*χ ((r-R)/e)/(r*b.f r))

def emission (b : Rotor) (χ W : ℝ → ℝ) (R e : ℝ) (d : ℝ → ℝ) (r : ℝ) :=
  b.z r * W ((r-R)/e) + d r * χ ((r-R)/e - 5)

/-- This one number restores exactly the removed turn on a common
outer collar of width e. It does not enter the reception triangle. -/
def restoration (b : Rotor) (χ W : ℝ → ℝ) (R e : ℝ) :=
  (∫ r in R-e..R+2*e, turnBill b r*(1-W ((r-R)/e))) /
  (∫ r in R+5*e..R+6*e, sphere r*b.f r*χ ((r-R)/e-5))

def launchTurn (b : Rotor) (χ W : ℝ → ℝ) (R e : ℝ) :=
  emission b χ W R e (fun _ => restoration b χ W R e)

def detectedRoom (c : CrossingData) (x : Label) :=
  openRun (Real.exp (c.l x)) (alongU c.r x) (alongV c.r x)
def detectedP (c : CrossingData) (x : Label) :=
  timeRate (alongV c.r x)⁻¹ (alongU c.r x)⁻¹ (alongV c.h x) (alongU c.h x)
def detectedW (c : CrossingData) (x : Label) :=
  spaceRate (alongV c.r x)⁻¹ (alongU c.r x)⁻¹ (alongV c.h x) (alongU c.h x)
def detectedRate (c : CrossingData) (x : Label) :=
  properRate (detectedRoom c x) (alongU c.r x) (alongV c.r x)
    (c.h x) (alongU c.h x) (alongV c.h x)
def detectedCharge (c : CrossingData) (x : Label) :=
  sphere (c.r x)*spin (c.h x) (detectedP c x)
def detectedMassSlope (c : CrossingData) (x : Label) :=
  sphere (c.r x)*radialBill (detectedRoom c x) (c.h x) (detectedP c x) (detectedW c x)

structure Reception where
  plus : CrossingData
  minus : CrossingData
  hit : ℝ → Label
  alt : ℝ → Label
  total : ℝ
  enclosed : ℝ → ℝ

def observed (u : Reception) (Y : CrossingData → Label → ℝ) (s : ℝ) :=
  Y u.plus (u.hit s) - Y u.minus (u.alt s)

def atRadius (R e s : ℝ) (c : CrossingData) (x : Label) :=
  x ∈ causalTriangle (R-10*e) (R+4*e) ∧ x.2 = R+e*s ∧ c.r x = R-3*e

def FromBody (b : Rotor) (χ W : ℝ → ℝ) (g q M R e : ℝ) (u : Reception) : Prop :=
  let θ := twistShape b χ R e
  let z := launchTurn b χ W R e
  let a := turnCut b u.enclosed z θ (deriv θ)
  let a' := turnCut b u.enclosed z (-θ) (-(deriv θ))
  let l := R-10*e
  let r := R+4*e
  0 < l ∧ M < u.total ∧ InitialTwins a a' ∧
  Initial g q u.total a ∧ Initial g q u.total a' ∧
  Released g l r a u.plus ∧ Released g l r a' u.minus ∧
  (∀ x ∈ causalTriangle l R, MatchAt u.plus u.minus x) ∧
  (∀ s ∈ Set.Icc (0:ℝ) 3, atRadius R e s u.plus (u.hit s) ∧
    atRadius R e s u.minus (u.alt s)) ∧
  0 < detectedRate u.plus (u.hit 3) ∧
  detectedRate u.plus (u.hit 3) < detectedRate u.minus (u.alt 3) ∧
  0 < observed u detectedRoom (1/2) ∧ observed u detectedRoom 3 < 0

def localTail (b : Rotor) (g R : ℝ) :=
  tailPrice R (freePart g b R)⁻¹ (4*Real.pi*g) (-1/2) (1/2) (b.f R,0)

/-- Open smooth estimate. Both tagged fronts start on the original
time slice. The leading change in the local slope of the actual
energy price uses the frequency of this same unperturbed body. -/
def PaidReception : Prop :=
  ∀ g q M R : ℝ, ∀ b : Rotor, ∀ χ W : ℝ → ℝ,
    0 < g → 0 < R → Localized g q M b → Window χ W → 0 < localTail b g R →
    let f := b.f R
    let F := freePart g b R
    let P := localTail b g R
    let I := ∫ s in (0:ℝ)..1, χ s
    ∃ u : ℝ → Reception,
      (∀ᶠ e in 𝓝[>] (0:ℝ), FromBody b χ W g q M R e (u e)) ∧
      Tendsto (fun e => (u e).total) (𝓝[>] 0) (𝓝 M) ∧
      Tendsto (fun e => observed (u e) detectedRate 3/e^2) (𝓝[>] 0)
        (𝓝 (-2*Real.sqrt F*P*I)) ∧
      Tendsto (fun e => observed (u e) detectedCharge 3/e^2) (𝓝[>] 0)
        (𝓝 (-2*sphere R*P*f^2*I)) ∧
      Tendsto (fun e => (b.B R*observed (u e) detectedMassSlope 3 -
        b.ω*observed (u e) detectedCharge 3)/e^2) (𝓝[>] 0) (𝓝 0)

end ExchangePhysics.ClockGravity
