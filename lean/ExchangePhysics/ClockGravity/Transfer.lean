import ExchangePhysics.ClockGravity.Return

/-!
The post-pulse field transfers turn and energy at a common rate.
A finite identity controls the first correction away from the
rotor, including the price of binding. The opening change is
obtained by integrating the two null balances out from the part
that is related by an exact reflection.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def midpointRow (x y : Dial) := (2:ℝ)⁻¹ • (x+y)

theorem rows_between (x y : Dial) :
    bill x - bill y = pairing (midpointRow x y) (x-y) := by
  simp [midpointRow, bill, pairing]
  ring

theorem turns_between (h H p P : Dial) :
    spin h p - spin H P =
      spin (h-H) (midpointRow p P) + spin (midpointRow h H) (p-P) := by
  simp [midpointRow,spin]
  ring

/-- For a comparison at the same radius. The leading transfer
from a time row cancels identically. The coefficient in the last
line is zero at the reference rotor. The term in F-G charges any
corresponding change in gravity to the same comparison. -/
theorem transfer_defect {B C ω f z : ℝ} (turn : B*C*z = ω*f)
    (F G : ℝ) (h H p P w W : Dial) :
    B*(radialBill F h p w - radialBill G H P W) - ω*(spin h p - spin H P) =
      B*(stored h - stored H + (F-G)*kinetic P W) -
      ω*spin (h-H) (midpointRow p P) +
      B*F*pairing (midpointRow w W) (w-W) +
      pairing ((B*F) • midpointRow p P - ω • quarter (midpointRow h H) -
        ((0,B*C*z-ω*f) : Dial)) (p-P) := by
  rw [turn,sub_self,turns_between]
  have a := rows_between p P
  have b := rows_between w W
  simp only [midpointRow, pairing, spin, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add, quarter, radialBill,
    kinetic] at a b ⊢
  linear_combination B*F*a + B*F*b

/-- Frozen coefficients of the returned pulse, with both initial
feet back on the steady writing. The difference of polar time rows
is (0,−2P f I) in units of the squared pulse width. -/
theorem energy_per_turn {A f B F z ω P I : ℝ} (turn : B*F*z = ω*f)
    (area : 0 < A) (amplitude : 0 < f) (weight : 0 < P)
    (shape : 0 < I) (rate : 0 < F) :
    let d := ((0,-2*P*f*I) : Dial)
    let dq := A*spin (f,0) d
    let dm := A*F*pairing (0,z) d
    let dν := Real.sqrt F * spin (f,0) d / pairing (f,0) (f,0)
    dq < 0 ∧ dν < 0 ∧ B*dm = ω*dq ∧
      Real.sqrt F * dq = A*f^2*dν := by
  dsimp only [spin,pairing]
  simp only [mul_zero,sub_zero,add_zero]
  refine ⟨?_,?_,?_,?_⟩
  · rw [neg_mul,neg_mul,neg_mul,mul_neg,mul_neg]
    exact neg_lt_zero.mpr (by positivity)
  · rw [neg_mul,neg_mul,neg_mul,mul_neg,mul_neg,neg_div]
    exact neg_lt_zero.mpr (by positivity)
  · linear_combination -2*A*P*f*I*turn
  · field_simp

/-- The two arguments are the initial emission radii, in units
of the width around R. A reference at (0,1) sees a reflected
nonrotating preparation, so the mass difference is zero there.
W is the common initial time-row mask. -/
theorem integrated_return {x y D : ℝ} (ax : x ≤ 0) (by' : 1 ≤ y)
    {M : ℝ → ℝ → ℝ} {W L : ℝ → ℝ}
    (base : M 0 1 = 0)
    (inner : ∀ t ∈ Set.Icc x 0, HasDerivAt (fun s => M s y) (-D*W t) t)
    (outer : ∀ t ∈ Set.Icc 1 y, HasDerivAt (M 0) (-D*W t) t)
    (hl : ∀ t ∈ Set.Icc x y, HasDerivAt L (W t) t) :
    M x y = D*((L 0-L x) - (L y-L 1)) := by
  have g : ∀ t ∈ Set.uIcc 1 y, HasDerivAt (fun s => -D*(L s-L 1)) (-D*W t) t := by
    rw [Set.uIcc_of_le by']
    intro t h
    exact ((hl _ ⟨by linarith [h.1],h.2⟩).sub_const _).const_mul _
  have b := identical_run (a := 1) (b := y) (X := M 0)
    (by rw [base,sub_self,mul_zero]) (by rwa [Set.uIcc_of_le by']) g
  have j : ∀ t ∈ Set.uIcc x 0, HasDerivAt
      (fun s => M s y - D*(L 0-L s)) (0 : ℝ) t := by
    rw [Set.uIcc_of_le ax]
    intro t h
    have k := (inner _ h).sub (((hl t ⟨h.1,by linarith [h.2]⟩).const_sub (L 0)).const_mul D)
    convert k using 1
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt j intervalIntegrable_const
  rw [intervalIntegral.integral_zero,b] at e
  linarith

/-- Opposite signs for the opening during transit and after
the direct pulse has left. D is the positive post-pulse price
A F z f P I, N the positive in-pulse factor A F z f/(2R). -/
theorem reversal {g R D N L H a : ℝ} (coupling : 0 < g) (radius : 0 < R)
    (price : 0 < D) (inter : 0 < N) (active : 0 < L)
    (longer : H < L) (ins : 0 < a) :
    0 < -g/R*(-N*L*a) ∧ -g/R*(D*(L-H)) < 0 := by
  rw [neg_div,neg_mul,neg_mul,neg_mul,neg_mul,mul_neg,neg_neg]
  exact ⟨by positivity,neg_lt_zero.mpr (mul_pos (by positivity)
    (mul_pos price (sub_pos.mpr longer)))⟩

end ExchangePhysics.ClockGravity
