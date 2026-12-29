import ExchangePhysics.ClockGravity.TwoWay

/-!
Local face accounting. The clock, a tilt of factor two in the
two null accounts, and balances on a small triangular patch
determine the momentum flux on a spatial face. Changing the tilt
direction from radial to tangential moves the inactive derivative
into the unchanged part of the price.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def frameTime (C S : ℝ) (t z : Dial) := C • t + S • z
def frameSpace (C S : ℝ) (t z : Dial) := S • t + C • z
def planePrice (V : ℝ) (t z : Dial) := V + bill t + bill z

/-- C=5/4, S=3/4 is the very calibration used in two_observers. -/
theorem same_tilt (L U : ℝ) (Y X : Dial) :
    let t := timeRate L U Y X
    let z := spaceRate L U Y X
    frameTime (5/4) (3/4) t z = timeRate (2*L) (U/2) Y X ∧
    frameSpace (5/4) (3/4) t z = spaceRate (2*L) (U/2) Y X := by
  constructor <;> ext <;> simp [frameTime,frameSpace,timeRate,spaceRate] <;> ring

/-- e',-j' are the energy and momentum on a tilted time face
as read in its own frame. On the original time face they are e,-j.
The spatial face carries the two unknown rates q, P. Compare both
components after converting the tilted pair back using the inverse
boost. This is additivity on faces, prior to any rate equation. -/
def FaceAgreement (V q P : ℝ) (t z : Dial) : Prop :=
  let C : ℝ := 5/4
  let S : ℝ := 3/4
  let y := frameTime C S t z
  let w := frameSpace C S t z
  let e := planePrice V t z
  let j := pairing t z
  let e' := planePrice V y w
  let j' := pairing y w
  C*e-S*q = C*e'-S*j' ∧ -C*j-S*P = S*e'-C*j'

theorem tilted_face (V q P : ℝ) (t z : Dial) :
    FaceAgreement V q P t z ↔ q = -pairing t z ∧ P = bill t + bill z - V := by
  simp only [FaceAgreement,planePrice,frameTime,frameSpace,bill,pairing,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def localPrice (h t z : Dial) := planePrice (stored h) t z
def normalPrice (h t z : Dial) := bill t + bill z - stored h
def angularPrice (h t z : Dial) := bill t - bill z - stored h

def PricedFaces (h t z : Dial) (q P y p b : ℝ) : Prop :=
  FaceAgreement (stored h) q P t z ∧
  FaceAgreement (stored h+bill z) y p t 0 ∧
  -(5/4)*pairing t z - (3/4)*b = -pairing (frameTime (5/4) (3/4) t 0) z

/-- Angular tilt also tests transport of radial momentum. In
spherical symmetry the field has zero angular derivative. -/
theorem faces_fixed (h t z : Dial) (q P y p b : ℝ) :
    PricedFaces h t z q P y p b ↔
    q = -pairing t z ∧ P = normalPrice h t z ∧ y = 0 ∧
      p = angularPrice h t z ∧ b = 0 := by
  simp [PricedFaces,tilted_face,normalPrice,angularPrice,pairing,bill,frameTime]
  constructor
  · rintro ⟨⟨a,c⟩,⟨d,e⟩,f⟩
    exact ⟨a,c,d,by linarith,by linarith⟩
  · rintro ⟨a,c,d,e,f⟩
    exact ⟨⟨a,c⟩,⟨d,by linarith⟩,by linarith⟩

/-- For any boost, these are precisely the energy and directed
flux that the same tilted derivative rows cost. -/
theorem all_radial_faces {C S : ℝ} (boost : C^2-S^2 = 1) (h t z : Dial) :
    let e := localPrice h t z
    let P := normalPrice h t z
    let j := pairing t z
    let u := frameTime C S t z
    let v := frameSpace C S t z
    localPrice h u v = C^2*e + 2*C*S*j + S^2*P ∧
    pairing u v = C*S*(e+P)+(C^2+S^2)*j := by
  simp only [localPrice,normalPrice,planePrice,frameTime,frameSpace,bill,pairing,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  constructor
  · linear_combination -stored h*boost
  · ring

/-- Treating the stationary store as two independent radial
streams assigns the full energy to pressure. This is incompatible
with the same price read on a tilted slice for every live store. -/
theorem pressure_obstruction (h t z : Dial) (q : ℝ) (live : 0 < stored h) :
    ¬ FaceAgreement (stored h) q (localPrice h t z) t z := by
  intro hq
  have a := ((tilted_face _ _ _ _ _).mp hq).2
  unfold localPrice planePrice at a
  linarith

end ExchangePhysics.ClockGravity
