import ExchangePhysics.ClockGravity.MovingBasis
import ExchangePhysics.ClockGravity.FirstSphere

/-!
The actual change has the connection of the complete transfer.
The frame rows are evaluated in a target frame that is parallel
at the point. A and B are the spacetime boosts, not choices of
the target frame.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

/-- Derivatives of retention along time and space are h·t
and h·z for the two priced rows t,z. -/
def wholeEnergy (h t z : Dial) (v : FrameRows) :=
  pairing h t + pairing t v.t₀ + pairing z v.z₀
def wholePressure (h t z : Dial) (v : FrameRows) :=
  pairing t v.t₁ + pairing z v.z₁ - pairing h z

def wholeBalance (A B C : ℝ) (h t z : Dial) (v : FrameRows) : Dial :=
  timeFaces A B (localPrice h t z) (pairing t z) (wholeEnergy h t z v) (timeCurrent t z v)
    + radialFaces A B C (pairing t z) (normalPrice h t z)
        (spaceCurrent t z v) (wholePressure h t z v)
    + (0,-2*C*angularPrice h t z)

def wholeResidual (u r : ℝ) (h z K : Dial) :=
  h - u^2 • K - (2*(u/r)) • z

/-- K is the mixed covariant derivative in the priced target basis.
No choice of uncovariant derivative is implicit here. -/
theorem work_projections {u A B : ℝ} (r : ℝ) (h : Dial)
    {t z K : Dial} {v : FrameRows} (rows : InFrame u A B t z K v) :
    wholeBalance A B (u/r) h t z v =
     (pairing t (wholeResidual u r h z K), -pairing z (wholeResidual u r h z K)) := by
  ext <;> simp [wholeBalance,timeFaces,radialFaces,wholeEnergy,wholePressure,
    timeCurrent,spaceCurrent,localPrice,normalPrice,angularPrice,planePrice,
    wholeResidual,bill,pairing,rows.1,rows.2] <;> ring

theorem whole_work {u : ℝ} (hu : 0 < u) (R N D C : ℝ)
    (h t z : Dial) (v : FrameRows) :
    let A := normalBoost u R N D (localPrice h t z)
    let B := lengthBoost u N (pairing t z)
    let e := wholeEnergy h t z v-spaceCurrent t z v-2*C*pairing t z-u*D*pairing t z
    u*((wholeBalance A B C h t z v).1-e) =
      pairing t z * (R+N*stored h-u^2*D) := by
  dsimp only [wholeBalance,timeFaces,radialFaces,Prod.fst_add]
  have f := shell_obstruction hu R N D (localPrice h t z) (pairing t z)
    (normalPrice h t z)
  have s : localPrice h t z-normalPrice h t z = 2*stored h := by
    unfold localPrice planePrice normalPrice
    ring
  rw [s] at f
  dsimp only at f
  linear_combination f

def WholeTest (u r R N D : ℝ) (h t z K : Dial) : Prop :=
  let A := normalBoost u R N D (localPrice h t z)
  let B := lengthBoost u N (pairing t z)
  ∃ v : FrameRows, InFrame u A B t z K v ∧
    wholeEnergy h t z v - spaceCurrent t z v - 2*(u/r)*pairing t z = u*D*pairing t z ∧
    wholeBalance A B (u/r) h t z v = 0

/-- At all derivative pairs, including the stationary and zero
writing cases, the mixed responses are fixed. -/
theorem whole_forced {u : ℝ} (hu : 0 < u) (r R N : ℝ) (h : Dial)
    (D : Dial → Dial → ℝ) (K : Dial → Dial → Dial)
    (d₁ : ∀ z, Continuous (fun t => D t z)) (d₂ : ∀ t, Continuous (D t))
    (k₁ : ∀ z, Continuous (fun t => K t z)) (k₂ : ∀ t, Continuous (K t))
    (test : ∀ t z, WholeTest u r R N (D t z) h t z (K t z)) :
    ∀ t z, D t z = curvature (u^2) R N h ∧ wholeResidual u r h z (K t z) = 0 := by
  have obs : ∀ t z, pairing t z*(R+N*stored h-u^2*D t z) = 0 ∧
      pairing (wholeResidual u r h z (K t z)) t = 0 ∧
      pairing (wholeResidual u r h z (K t z)) z = 0 := by
    intro t z
    obtain ⟨v,q,e,f⟩ := test t z
    have b := whole_work hu R N (D t z) (u/r) h t z v
    dsimp only at b
    rw [f,e] at b
    rw [work_projections r h q] at f
    have p : _ = ((0:ℝ), (0:ℝ)) := f
    simp only [Prod.mk.injEq,neg_eq_zero] at p
    refine ⟨by simpa using b.symm,?_⟩
    simpa only [pairing,mul_comm] using p
  have j := off_rotation 0
    (fun t z => (R+N*stored h-u^2*D t z,0))
    (fun z => (continuous_const.sub (continuous_const.mul (d₁ z))).prodMk continuous_const)
    (fun t => (continuous_const.sub (continuous_const.mul (d₂ t))).prodMk continuous_const)
    (by
      intro t z p
      rw [sub_zero] at p
      exact Prod.ext ((mul_eq_zero.mp (obs t z).1).resolve_left p) rfl)
  have c := force_from_rows (fun t z => wholeResidual u r h z (K t z))
    (fun z => (continuous_const.sub (continuous_const.smul (k₁ z))).sub continuous_const)
    (fun t => (continuous_const.sub (continuous_const.smul (k₂ t))).sub
      (continuous_const.smul continuous_id)) (fun t z => (obs t z).2)
  intro t z
  refine ⟨?_,c t z⟩
  have x : R+N*stored h-u^2*D t z = 0 := congrArg Prod.fst (j t z)
  apply (eq_div_iff (by positivity : u^2 ≠ 0)).mpr
  linarith

def directResponse (r F : ℝ) (h X Y : Dial) :=
  (scaleOf h/F + tangentPrice h X Y) • h - r⁻¹ • (X+Y)
def mixedRow (h X Y H : Dial) :=
  shortRow h (H - tangentPrice h X Y • h)

theorem mixed_equation {u : ℝ} (hu : 0 < u) (r : ℝ) (h X Y H : Dial) :
    wholeResidual u r h (shortRow h (spaceRate u u Y X)) (mixedRow h X Y H) = 0 ↔
      H = directResponse r (u^2) h X Y := by
  have l : ∀ x y, fullRow h (x-y) = fullRow h x - fullRow h y := by
    intro x y
    ext <;> simp [fullRow,pairing,div_eq_mul_inv] <;> ring
  have m : ∀ (a : ℝ) x, fullRow h (a • x) = a • fullRow h x := by
    intro a x
    ext <;> simp [fullRow,pairing,div_eq_mul_inv] <;> ring
  have q : ∀ x, fullRow h x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro eqn
      rw [← (row_inverse h x).2,eqn]
      simp [shortRow,gainSlope,pairing]
    · intro eqn
      simp [eqn,fullRow,pairing]
  rw [← q,wholeResidual,l,l,m,m,mixedRow,(row_inverse ..).1,(row_inverse ..).1,
    natural_gradient]
  have a : scaleOf h • h - u^2 • (H - tangentPrice h X Y • h) -
      (2*(u/r)) • spaceRate u u Y X = u^2 • (directResponse r (u^2) h X Y - H) := by
    have e : u^2 * (scaleOf h /u^2) = scaleOf h := by field_simp
    rw [directResponse,smul_sub,smul_sub,smul_sub,smul_smul,smul_smul,
      mul_add (u^2) (scaleOf h/u^2),e]
    ext <;> simp [spaceRate,div_eq_mul_inv] <;> ring
  rw [a,smul_eq_zero]
  rw [or_iff_right (by positivity : u^2 ≠ 0),sub_eq_zero]
  exact eq_comm

def passedDensity (F : ℝ) (h X : Dial) := stored h + F * rateCost h X
def directLoss (F R N D : ℝ) (h X : Dial) :=
  R+N*passedDensity F h X - F*D - N*F*rateCost h X

/-- Differentiate the Y price with X. The last term includes
the connection of the direct comparison. -/
def directMass (r F R N D : ℝ) (h X Y H : Dial) :=
  (2/r+D)*passedDensity F h Y + gainSlope h X +
  (R+N*passedDensity F h X)*rateCost h Y +
    F*tangentPrice h Y (H - tangentPrice h X Y • h - D • Y)

theorem actual_balances {F : ℝ} (hf : F ≠ 0) (r R N : ℝ) (h X Y : Dial) :
    let D := curvature F R N h
    let H := directResponse r F h X Y
    directMass r F R N D h X Y H = directMass r F R N D h Y X H ∧
    directLoss F R N D h X = 0 := by
  intro D H
  have price : R+N*stored h = F*D := by unfold D curvature; field_simp
  have a : H - tangentPrice h X Y • h = (scaleOf h/F) • h - r⁻¹ • (X+Y) := by
    unfold H directResponse
    rw [add_smul]
    abel
  have b : tangentPrice h Y X = tangentPrice h X Y := by
    unfold tangentPrice gainSlope pairing
    ring
  constructor
  · have f (v w : Dial) :
        F*tangentPrice h v ((scaleOf h/F) • h - r⁻¹ • (v+w) - D • v) =
        gainSlope h v - F*r⁻¹*(tangentPrice h v v+tangentPrice h v w)
          - F*D*tangentPrice h v v := by
      have p := (positive_scale h).1
      have hs := (positive_scale h).2
      have g : tangentPrice h v h = gainSlope h v/scaleOf h := by
        have q : pairing v h = pairing h v := by unfold pairing; ring
        unfold tangentPrice gainSlope
        rw [q,show pairing h h = (scaleOf h)^2-1 by linarith]
        field_simp
        ring
      have l : tangentPrice h v ((scaleOf h/F) • h - r⁻¹ • (v+w) - D • v) =
          (scaleOf h/F)*tangentPrice h v h - r⁻¹*(tangentPrice h v v+tangentPrice h v w)
           - D*tangentPrice h v v := by
        simp [tangentPrice,gainSlope,pairing,div_eq_mul_inv]
        ring
      rw [l,g]
      field_simp
    rw [directMass,directMass,b,a,f X Y, add_comm X Y,f Y X,b]
    unfold passedDensity rateCost
    linear_combination (tangentPrice h Y Y-tangentPrice h X X)/2 * price
  · unfold directLoss passedDensity
    linear_combination price

/-- Every free radial pair is compatible. The coupled equations
do not require adjusting either price on the next shell. -/
theorem complete_test {u : ℝ} (hu : 0 < u) (r R N : ℝ) (h X Y : Dial) :
    let t := shortRow h (timeRate u u Y X)
    let z := shortRow h (spaceRate u u Y X)
    let H := directResponse r (u^2) h X Y
    WholeTest u r R N (curvature (u^2) R N h) h t z (mixedRow h X Y H) ∧
      turnCross r h X Y H = 0 ∧ directLoss (u^2) R N (curvature (u^2) R N h) h X = 0 := by
  intro t z H
  refine ⟨?_,?_,(actual_balances (by positivity : u^2 ≠ 0) r R N h X Y).2⟩
  · let K := mixedRow h X Y H
    let D := curvature (u^2) R N h
    let A := normalBoost u R N D (localPrice h t z)
    let B := lengthBoost u N (pairing t z)
    let v : FrameRows := ⟨0+A • z-B • t-u^2 • K,0,0+A • t-B • z,0⟩
    have q : InFrame u A B t z K v := ⟨rfl,rfl⟩
    have p : wholeBalance A B (u/r) h t z v = 0 := by
      rw [work_projections r h q]
      have k : wholeResidual u r h z K = 0 :=
        (mixed_equation hu r h X Y H).mpr rfl
      rw [k]
      ext <;> simp [pairing]
    refine ⟨v,q,?_,p⟩
    have a := whole_work hu R N D (u/r) h t z v
    dsimp only at a
    have d : R+N*stored h -u^2*D = 0 := by unfold D curvature; field_simp; ring
    rw [p,d,mul_zero] at a
    have b := (mul_eq_zero.mp a).resolve_left hu.ne'
    simp only [Prod.fst_zero] at b
    linarith
  · simp [turnCross,H,directResponse,spin]
    ring

/-- A direct pulse with a radial component can tell the two
protocols apart even when their start and their turn agree. -/
theorem different_opening {g r A : ℝ} (hg : 0 < g) (hr : 0 < r) (ha : 0 < A)
    {h v : Dial} (a : pairing h v ≠ 0) :
    -g*A/r*bill v < -g*A/r*rateCost h v := by
  have p : 0 < gainSlope h v ^ 2 / 2 :=
    half_pos (sq_pos_of_ne_zero (div_ne_zero a (positive_scale h).1.ne'))
  rw [← (radial_discount h v).2] at p
  apply mul_lt_mul_of_neg_left (sub_pos.mp p)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hg) ha) hr

end ExchangePhysics.ClockGravity
