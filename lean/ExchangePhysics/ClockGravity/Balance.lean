import ExchangePhysics.ClockGravity.Writing

/-!
Local two-direction balances. r is the area radius. In any two crossing
labels u,v put alpha=r_u<0 and beta=r_v>0. The unknowns D,H are r_uv
and h_uv divided by alpha beta. X=h_u/alpha, Y=h_v/beta. A=4πr².
F is the surviving fraction. R is its radius derivative at fixed m,
N is A times its m derivative. No equation for D or H is used in
expanding the two balances. All products are real.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

def gradCost (h : Dial) : Dial := (scaleOf h)⁻¹ • h
def density (F : ℝ) (h X : Dial) := stored h + F * bill X
def changeF (F R N : ℝ) (h X : Dial) := R + N * density F h X
def radialMix (r : ℝ) (X Y H : Dial) := H + r⁻¹ • (X+Y)

/-- Derivative in the first direction of A beta times the second
density, divided by A alpha beta. The last term differentiates Y. -/
def massCross (r F R N D : ℝ) (h X Y H : Dial) :=
  (2/r + D) * density F h Y + pairing (gradCost h) X +
  changeF F R N h X * bill Y + F * pairing Y (H - D • Y)

/-- The sum of the derivatives of the two signed rotation currents
A (h × h_v), A (h × h_u), divided by A alpha beta. -/
def turnCross (r : ℝ) (h X Y H : Dial) : ℝ :=
  2/r * spin h Y + spin X Y + spin h H +
  (2/r * spin h X + spin Y X + spin h H)

def BothBooks (r F R N D : ℝ) (h X Y H : Dial) : Prop :=
  massCross r F R N D h X Y H = massCross r F R N D h Y X H ∧
    turnCross r h X Y H = 0

/-- Compare the orders BEFORE imposing any propagation law. -/
theorem balance_identity (r F R N D : ℝ) (h X Y H : Dial) :
    massCross r F R N D h X Y H - massCross r F R N D h Y X H =
      pairing (Y-X) (F • radialMix r X Y H - gradCost h) +
      (bill Y - bill X) * (R + N * stored h - F * D) ∧
    turnCross r h X Y H = 2 * spin h (radialMix r X Y H) := by
  constructor
  · simp only [massCross, changeF, density, radialMix, bill, pairing,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, div_eq_mul_inv]
    ring
  · simp only [turnCross, radialMix, spin, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_add, Prod.snd_add, div_eq_mul_inv]
    ring

/-- The tilted affine opening loss, after dividing by alpha² or beta²
and multiplying by F. N = -g A/r. The result is independent of which
side is used. The term N bill X uses the *passing* charge only. -/
def lossResidual (F R N D : ℝ) (h X : Dial) : ℝ :=
  changeF F R N h X - F * D - N * F * bill X

theorem loss_residual (F R N D : ℝ) (h X : Dial) :
    lossResidual F R N D h X = R + N * stored h - F * D := by
  unfold lossResidual changeF density
  ring

def curvature (F R N : ℝ) (h : Dial) : ℝ := (R+N*stored h)/F
def response (r F : ℝ) (h X Y : Dial) : Dial :=
  F⁻¹ • gradCost h - r⁻¹ • (X+Y)

theorem response_live {F : ℝ} (hf : F ≠ 0) (r R N : ℝ) (h X Y : Dial) :
    BothBooks r F R N (curvature F R N h) h X Y (response r F h X Y) ∧
    lossResidual F R N (curvature F R N h) h X = 0 := by
  have L : R + N * stored h - F * curvature F R N h = 0 := by
    unfold curvature
    field_simp
    ring
  obtain ⟨p,q⟩ := balance_identity r F R N (curvature F R N h) h X Y (response r F h X Y)
  have E : radialMix r X Y (response r F h X Y) = F⁻¹ • gradCost h := sub_add_cancel _ _
  rw [L, E, smul_inv_smul₀ hf, sub_self] at p
  rw [E] at q
  refine ⟨⟨sub_eq_zero.mp ?_, ?_⟩, (loss_residual ..).trans L⟩
  · simpa [pairing] using p
  · rw [q]
    simp [gradCost, spin]
    ring

theorem two_tests {h w z : Dial} (key : pairing h w ≠ 0)
    (a : pairing w z = 0) (b : spin h z = 0) : z = 0 := by
  ext
  · apply mul_left_cancel₀ key
    simp only [pairing, Prod.fst_zero, mul_zero] at *
    unfold spin at b
    linear_combination h.1 * a - w.2 * b
  · apply mul_left_cancel₀ key
    simp only [pairing, Prod.snd_zero, mul_zero] at *
    unfold spin at b
    linear_combination h.2 * a + w.1 * b

/-- The same affine crossing on ONE side fixes both evolutions
at an instant of changing amplitude. -/
theorem joint_response {r F R N D : ℝ} {h X Y H : Dial} (hf : F ≠ 0)
    (key : pairing h (Y-X) ≠ 0) (b : BothBooks r F R N D h X Y H)
    (loss : lossResidual F R N D h X = 0) :
    D = curvature F R N h ∧ H = response r F h X Y := by
  rw [loss_residual] at loss
  obtain ⟨p,q⟩ := balance_identity r F R N D h X Y H
  rw [b.1, sub_self, loss, mul_zero, add_zero] at p
  have z : spin h (radialMix r X Y H) = 0 := by linarith [b.2]
  have u : spin h (F • radialMix r X Y H - gradCost h) = 0 := by
    simp only [spin, gradCost, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    unfold spin at z
    linear_combination F * z
  have U := sub_eq_zero.mp (two_tests key p.symm u)
  constructor
  · unfold curvature
    apply (eq_div_iff hf).mpr
    nlinarith
  · unfold response
    apply eq_sub_iff_add_eq.mpr
    rw [← U, inv_smul_smul₀ hf]
    rfl

/-- Counterexample family. It adds a smooth rotation-invariant
response scaled by k, preserving the balances everywhere and agreeing
on every constant-amplitude rotation, even when there is a flux. -/
def bias (h X Y : Dial) : ℝ := pairing h (Y-X)
def otherD (F R N k : ℝ) (h X Y : Dial) :=
  curvature F R N h + k * bias h X Y ^ 2
def otherH (r F k : ℝ) (h X Y : Dial) : Dial :=
  response r F h X Y + (k * bias h X Y * (bill Y - bill X)) • h

theorem same_books {F : ℝ} (hf : F ≠ 0) (r R N k : ℝ) (h X Y : Dial) :
    BothBooks r F R N (otherD F R N k h X Y) h X Y (otherH r F k h X Y) ∧
    lossResidual F R N (otherD F R N k h X Y) h X = -F * k * bias h X Y ^ 2 := by
  have L : R + N * stored h - F * otherD F R N k h X Y =
      -F * k * bias h X Y ^ 2 := by
    unfold otherD curvature
    field_simp
    ring
  obtain ⟨p,q⟩ := balance_identity r F R N (otherD F R N k h X Y) h X Y (otherH r F k h X Y)
  have E : radialMix r X Y (otherH r F k h X Y) =
      F⁻¹ • gradCost h + (k * bias h X Y * (bill Y - bill X)) • h := by
    unfold radialMix otherH response
    abel
  rw [L, E, smul_add, smul_inv_smul₀ hf, add_sub_cancel_left] at p
  rw [E] at q
  refine ⟨⟨sub_eq_zero.mp ?_, ?_⟩, (loss_residual ..).trans L⟩
  · rw [p]
    simp [bias, pairing]
    ring
  · rw [q]
    simp [gradCost, spin]
    ring

end ExchangePhysics.ClockGravity
