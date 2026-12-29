import ExchangePhysics.ClockGravity.Reply

/-!
Joint response of the two signed counterturns. Values are normalized
by the two positive shape factors. The only leading overlap is the
outward strip of the inner turn and the inward strip of the outer.
The equations for the coefficients of s and H use s²=1+h·h and s H=h.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def crossedScale (s L : ℝ) := 1/s-L^2/s^3
def crossedGradient (s f L : ℝ) := f*(3*L^2-s^2)/s^5

/-- U=(L,1), V=(-L,1). First coefficients of s are a and -a.
Only the local h,h Hessian is being evaluated here. The response of
h at the remote reading is included separately. -/
theorem crossing_hessian {f s : ℝ} (hs : 0 < s) (law : s^2 = 1+f^2) (L : ℝ) :
    let a := f*L/s
    let b := crossedScale s L
    let H := f/s
    let D := L/s^3
    let E := crossedGradient s f L
    s*a = f*L ∧ s*b-a^2 = pairing (L,1) (-L,1) ∧
    s*D+a*H = L ∧ s*E+b*H-2*a*D = 0 ∧ s*0+a/s-a/s = 0 := by
  simp only [crossedScale,crossedGradient,pairing]
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp
  · field_simp
    ring_nf
    rw [law]
    ring
  · field_simp
    linear_combination -L*law
  · field_simp
    ring
  · ring

def radialInteraction (k R f F s L : ℝ) :=
  k*f^2/(16*F)*((1/R-k*R*(s-1))*(1-L^2)+R*crossedScale s L)

def priceInteraction (k f F s L : ℝ) :=
  f^4/(16*F*s^6)*((s^2-3*L^2)+k*s^4*(1-3*L^2))

def sphereInteraction (k R f F s L j : ℝ) :=
  priceInteraction k f F s L - f/s*j*radialInteraction k R f F s L

/-- The correction l=Γ-k|h|²/2 contributes -k(U·V).
Both single area responses participate in the write equation.
The component parallel to the phase tangent cancels. -/
theorem reply_coefficients {R F s : ℝ} (hr : 0 < R) (hF : 0 < F)
    (hs : 0 < s) (k f L : ℝ) :
    let O := F⁻¹
    let du := k*O*R/4*(f*L/s)
    let dv := k*O*R/4*(-f*L/s)
    let l := -k*pairing (L,1) (-L,1)
    let S := -O*l/(4*R) + k*O*R/4*((s-1)*l+crossedScale s L)
    let X := f*S+du*(-L)+dv*L-O*R/4*(crossedGradient s f L+l*f/s)
    let Y := du*1+dv*1
    f^2/4*S = radialInteraction k R f F s L ∧
    f/s*(f^2/4*(X-f*S)/R) = priceInteraction k f F s L ∧
    Y = 0 := by
  simp only [radialInteraction,priceInteraction,crossedGradient,pairing]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem sphere_elimination (S X f s j I : ℝ) :
    f/s*(X-j*S)*I = (f/s*X-f/s*j*S)*I := by ring

theorem crossed_signs {k R f F s L j : ℝ}
    (hk : 0 < k) (hr : 0 < R) (hf : 0 < f) (hF : 0 < F)
    (hs : 1 < s) (hj : j < 0) (angle : s^2 < L^2)
    (small : k*R^2*(s-1) < 1) :
    radialInteraction k R f F s L < 0 ∧ priceInteraction k f F s L < 0 ∧
    sphereInteraction k R f F s L j < 0 := by
  have s0 : 0 < s := by linarith
  have hL : 1 < L^2 := by nlinarith
  have h1 : 0 < 1/R-k*R*(s-1) := sub_pos.mpr <| (lt_div_iff₀ hr).2 (by linarith)
  have g : crossedScale s L < 0 := by
    unfold crossedScale
    field_simp
    linarith
  have a : radialInteraction k R f F s L < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (add_neg
      (mul_neg_of_pos_of_neg h1 (by linarith)) (mul_neg_of_pos_of_neg hr g))
  have b : priceInteraction k f F s L < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (add_neg (by linarith)
      (mul_neg_of_pos_of_neg (by positivity) (by linarith)))
  exact ⟨a,b,sub_neg.mpr (b.trans (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (div_pos hf s0) hj) a))⟩


def displacementSlope (k R f F s L j S : ℝ) :=
  f^2*L/s*(S/R-F⁻¹/(4*s^3)) - f/s*j*dArea k R f F s*L

def matterInteraction (k R f F s L j S z : ℝ) :=
  sphereInteraction k R f F s L j +
    displacementSlope k R f F s L j S*comovingShift R f j L z

/-- The first leg integral for each sign. Here S = r_uv on
the unperturbed sphere. The direct contribution of the changing
radius to ψ=r h cancels before evaluation of the price. -/
theorem radial_read_slope {R : ℝ} (hr : 0 < R)
    (k f F s L j S : ℝ) :
    let D := dArea k R f F s*L
    let dh := f*L
    let X := D*f+S*dh-F⁻¹*R/4*(dh/s^3)
    let angular := (X-f*D)/R
    f/s*(angular-j*D) = displacementSlope k R f F s L j S := by
  dsimp only [displacementSlope]
  ring_nf
  field_simp

/-- Equal first-order contributions (a/2, a/2) with equal
displacements (b/2, b/2). A steady profile is removed at its
actual radius. d goes with the linear response to motion. -/
theorem matched_shifts (a b c d : ℝ) :
    joint (fun i j =>
      let s : ℝ := if i then 1 else -1
      let t : ℝ := if j then 1 else -1
      let x := a/2*(s+t)
      let y := b/2*(s+t)
      x*y + c*s*t + d*x) = c + a*b/2 := by
  simp [joint]
  ring

theorem center_shift {R f j z : ℝ}
    (hr : 0 < R) (hj : j < 0) (hz : 0 < z)
    (core : 0 < f*j+R*(j^2+z^2)) :
    comovingShift R f j (z/j) z < 0 := by
  apply div_neg_of_neg_of_pos _ hz
  apply neg_of_mul_pos_left _ hj.le
  have id : j*(f/R+j+z/j*z) = (f*j+R*(j^2+z^2))/R := by
    have h := hj.ne
    field_simp
    ring
  rw [mul_comm, id]
  exact div_pos core hr

theorem two_readers {k R f F s L j S z : ℝ}
    (inside : sphereInteraction k R f F s L j < 0)
    (motion : comovingShift R f j L z < 0)
    (slope : 0 < displacementSlope k R f F s L j S) :
    matterInteraction k R f F s L j S z < sphereInteraction k R f F s L j ∧
      matterInteraction k R f F s L j S z < 0 := by
  have h := add_lt_of_neg_right (sphereInteraction k R f F s L j)
    (mul_neg_of_pos_of_neg slope motion)
  exact ⟨h,h.trans inside⟩

theorem returning_sign {e d I K u v : ℝ}
    (width : 0 < e) (shape : 0 < I) (neg : v < 0)
    (small : K*d ≤ -v*I^2/2)
    (err : |u-v*I^2*e^4| ≤ K*d*e^4) :
    u ≤ v*I^2*e^4/2 ∧ u < 0 := by
  have pos := pow_pos width 4
  have t := mul_le_mul_of_nonneg_right small pos.le
  have b := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg (pow_pos shape 2)) pos
  constructor <;> linarith only [b,t,(abs_le.mp err).2]

end ExchangePhysics.ClockGravity
