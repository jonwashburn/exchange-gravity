import ExchangePhysics.ClockGravity.Faces

/-!
Balance an infinitesimal shell with no additional force. A is the
boost rate of a fixed-radius clock, B the proper rate of change of
radial length and C the fractional radial expansion on one angular axis.
Both components in the face sum are compared in one orthonormal frame.
The mass and local work compare different readings of a single flow.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

structure FrameRows where
  t₀ : Dial
  t₁ : Dial
  z₀ : Dial
  z₁ : Dial

def timeEnergy (h t z : Dial) (v : FrameRows) :=
  pairing (gradCost h) t + pairing t v.t₀ + pairing z v.z₀
def timeCurrent (t z : Dial) (v : FrameRows) :=
  pairing v.t₀ z + pairing t v.z₀
def spaceCurrent (t z : Dial) (v : FrameRows) :=
  pairing v.t₁ z + pairing t v.z₁
def radialForce (h t z : Dial) (v : FrameRows) :=
  pairing t v.t₁ + pairing z v.z₁ - pairing (gradCost h) z

/-- Time faces, radial faces, angular faces. The two extra
boost terms compare the normal frames on opposite sides.
The angular pressure makes a radial contribution from each
of the two angular axes. -/
def timeFaces (A B e j et jt : ℝ) : Dial :=
  (et+B*e-A*j, -jt-B*j+A*e)
def radialFaces (A B C j P jr Pr : ℝ) : Dial :=
  (-jr-(A+2*C)*j+B*P, Pr+(A+2*C)*P-B*j)
def onShell (A B C P p : ℝ) (h t z : Dial) (v : FrameRows) : Dial :=
  timeFaces A B (localPrice h t z) (pairing t z) (timeEnergy h t z v) (timeCurrent t z v)
    + radialFaces A B C (pairing t z) P (spaceCurrent t z v) (radialForce h t z v)
    + (0,-2*C*p)

def balanceFaces (A B C : ℝ) (h t z : Dial) (v : FrameRows) : Dial :=
  onShell A B C (normalPrice h t z) (angularPrice h t z) h t z v

def properChange (A B C : ℝ) (h t z : Dial) (v : FrameRows) :=
  v.t₀-v.z₁ + B • t - (A+2*C) • z + gradCost h

/-- No equation for the second derivatives is used. The only
identity is interchange of the two differentiations in a moving frame. -/
theorem face_reduction (A B C : ℝ) (h t z : Dial) (v : FrameRows)
    (order : v.z₀ = v.t₁ + A • t - B • z) :
    balanceFaces A B C h t z v =
      (pairing t (properChange A B C h t z v), -pairing z (properChange A B C h t z v)) := by
  ext <;> simp [balanceFaces,onShell,timeFaces,radialFaces,timeEnergy,timeCurrent,
    spaceCurrent,radialForce,properChange,localPrice,normalPrice,angularPrice,
    planePrice,bill,pairing,order] <;> ring

def normalBoost (u R N D e : ℝ) := u*D-(R+N*e)/(2*u)
def lengthBoost (u N j : ℝ) := -N*j/(2*u)

/-- u=√F, T=(1/c)∂t. Taking a derivative of m_r=A e against
T m=A j gives the left equality for the proper time derivative
of e, where z is the proper space derivative of j. -/
theorem area_compatibility {u r c a : ℝ}
    (hu : 0 < u) (hc : 0 < c) (ha : 0 < a)
    (j z et D : ℝ) :
    a*(c/u)*et = a*c*(2/r*j+D*j+z/u) ↔ et-z-2*(u/r)*j = u*D*j := by
  constructor
  · intro h
    linear_combination (norm := (field_simp; ring)) (u/(a*c))*h
  · intro h
    linear_combination (norm := (field_simp; ring)) (a*c/u)*h

/-- No momentum equation or turn condition enters this identity.
P is arbitrary. The measured pressure must pay the actual work of
a changing proper volume. -/
theorem shell_obstruction {u : ℝ} (hu : 0 < u) (R N D e j P : ℝ) :
    let A := normalBoost u R N D e
    let B := lengthBoost u N j
    u*(u*D*j+B*(e+P)-2*A*j) = j*(R+N*(e-P)/2-u^2*D) := by
  simp only [normalBoost,lengthBoost]
  field_simp
  ring

/-- Exact defect seen by the fixed-radius clock for any D.
The factor j explains why testing just steady clocks misses it. -/
theorem local_work {u : ℝ} (hu : 0 < u) (R N D C : ℝ)
    (h t z : Dial) (v : FrameRows)
    (outside : timeEnergy h t z v - spaceCurrent t z v - 2*C*pairing t z =
      u*D*pairing t z) :
    let A := normalBoost u R N D (localPrice h t z)
    let B := lengthBoost u N (pairing t z)
    u*(balanceFaces A B C h t z v).1 =
      pairing t z * (R+N*stored h-u^2*D) := by
  dsimp only [balanceFaces,onShell,timeFaces,radialFaces,Prod.fst_add]
  have f := shell_obstruction hu R N D (localPrice h t z) (pairing t z)
    (normalPrice h t z)
  have s : localPrice h t z - normalPrice h t z = 2*stored h := by
    unfold localPrice planePrice normalPrice
    ring
  rw [s] at f
  dsimp only at f
  linear_combination f + u*outside

end ExchangePhysics.ClockGravity
