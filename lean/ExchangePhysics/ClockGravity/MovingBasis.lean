import ExchangePhysics.ClockGravity.PriceRate

/-!
The radial part of a slope is shortened by the mean gain s.
The orthogonal part passes unchanged. Vectors in this moving
orthonormal basis can be used directly in the clock-face test.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def shortRow (h x : Dial) : Dial :=
  x - (gainSlope h x / (scaleOf h+1)) • h
def fullRow (h x : Dial) : Dial :=
  x + (pairing h x / (scaleOf h+1)) • h

theorem short_dot (h x : Dial) :
    pairing h (shortRow h x) = gainSlope h x ∧
      pairing h (fullRow h x) = scaleOf h * pairing h x := by
  have p := (positive_scale h).1
  have k := (positive_scale h).2
  have s : pairing h h = (scaleOf h)^2 - 1 := by linarith
  have d (a : ℝ) : pairing h (x-a • h) = pairing h x-a*pairing h h := by
    simp [pairing]; ring
  have e (a : ℝ) : pairing h (x+a • h) = pairing h x+a*pairing h h := by
    simp [pairing]; ring
  rw [shortRow,fullRow,d,e,s,gainSlope]
  constructor <;> field_simp <;> ring

theorem row_inverse (h x : Dial) :
    fullRow h (shortRow h x) = x ∧ shortRow h (fullRow h x) = x := by
  constructor
  · rw [fullRow,(short_dot h x).1,shortRow,sub_add_cancel]
  · have a := (positive_scale h).1
    rw [shortRow,gainSlope,(short_dot h x).2,mul_div_cancel_left₀ _ a.ne',
      fullRow,add_sub_cancel_right]

theorem priced_rows (h x y : Dial) :
    pairing (shortRow h x) (shortRow h y) = tangentPrice h x y ∧
      bill (shortRow h x) = rateCost h x ∧
      spin h (shortRow h x) = spin h x := by
  have p := (positive_scale h).1
  have k := (positive_scale h).2
  have s : pairing h h = (scaleOf h)^2 - 1 := by linarith
  have dot (v : Dial) :
      pairing (shortRow h x) (shortRow h v) = tangentPrice h x v := by
    have a (l m : ℝ) :
        pairing (x-l • h) (v-m • h) =
        pairing x v - l*pairing h v - m*pairing h x + l*m*pairing h h := by
      simp [pairing]; ring
    rw [shortRow,shortRow,a,s,tangentPrice,gainSlope,gainSlope]
    field_simp
    ring
  exact ⟨dot y,by rw [bill,dot,rateCost],by simp [spin,shortRow]; ring⟩

theorem natural_gradient (h : Dial) :
    fullRow h h = scaleOf h • h := by
  have a := (positive_scale h).1
  have k := (positive_scale h).2
  have t : pairing h h / (scaleOf h + 1) = scaleOf h - 1 := by
    apply (div_eq_iff (by positivity : scaleOf h+1 ≠ 0)).mpr
    linarith
  rw [fullRow,t,sub_smul,one_smul,add_sub_cancel]

theorem metric_derivative (h x y z : Dial) :
    let derivative := fun w => (pairing x w - gainSlope h x * gainSlope h w)/scaleOf h;
    -(derivative y * gainSlope h z + gainSlope h y * derivative z) =
      tangentPrice h (-(tangentPrice h x y) • h) z +
      tangentPrice h y (-(tangentPrice h x z) • h) := by
  intro derivative
  have p := (positive_scale h).1
  have s : pairing h h = (scaleOf h)^2 - 1 := by linarith [(positive_scale h).2]
  have a (u : Dial) (l : ℝ) : tangentPrice h (l • h) u =
      l * gainSlope h u/scaleOf h := by
    have d (w : Dial) : pairing (l • h) w = l*pairing h w := by simp [pairing]; ring
    have e : pairing h (l • h) = l*pairing h h := by simp [pairing]; ring
    simp only [tangentPrice,gainSlope,d,e,s]
    field_simp
    ring
  have b (v w : Dial) : tangentPrice h v w = tangentPrice h w v := by
    unfold tangentPrice gainSlope pairing
    ring
  rw [a,b y,a]
  unfold derivative tangentPrice
  ring

end ExchangePhysics.ClockGravity
