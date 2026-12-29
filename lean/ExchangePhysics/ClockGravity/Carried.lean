import ExchangePhysics.ClockGravity.Counterturn

/-!
Compare two receptions at the same enclosed turn and the same
advance of the hand. Both labels belong to the matter. These are
coefficient identities after the two direct fronts, in units of
the positive integrated twist times width squared.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

def comovingShift (R f j L z : ℝ) := (f/R + j + L*z)/z
def dArea (k R f F s : ℝ) := k*R*f^2/(4*F*s)
def rateGap (P k z F n σ : ℝ) := -Real.sqrt F*(2*P+k*z^2)+n*σ
def roomGap (k R f z F s L m σ : ℝ) :=
  F*(4*dArea k R f F s*L - 2*k*z*f)+m*σ

/-- The change in Q is calculated along fixed v, by integrating
the change in the signed area of the path. The leading ψ difference
there is R f (L,1) χ. The last factor is the mean value of ψ_x. -/
theorem q_shift {R : ℝ} (hr : 0 < R) (f j L z : ℝ) :
    8*Real.pi*spin (R*f*L,R*f) ((f+R*j)/2,-R*z/2) =
      -sphere R*f*(f/R+j+L*z) := by
  unfold sphere spin
  field_simp
  ring

/-- δu, δv are the label shifts that remove both differences.
Normalized shifts of phase and material position fix them, without
a radius observer or a chosen clock rate. -/
theorem material_match {R f z : ℝ} (hr : 0 < R) (hf : 0 < f) (hz : 0 < z)
    (j L u v : ℝ) :
    ((z/(2*f))*(u+v) = 0 ∧
      -sphere R*f*(f/R+j+L*z)+sphere R*f*z/2*(v-u) = 0) ↔
      u = -comovingShift R f j L z ∧ v = comovingShift R f j L z := by
  unfold comovingShift
  have hs : sphere R ≠ 0 := by unfold sphere; positivity
  constructor
  · rintro ⟨a,b⟩
    have e := (mul_eq_zero.mp a).resolve_left (by positivity)
    have t : z*(v-u) = 2*(f/R+j+L*z) := by
      apply mul_left_cancel₀ (mul_ne_zero hs hf.ne')
      linear_combination 2*b
    constructor
    · rw [← neg_div]
      apply (eq_div_iff hz.ne').2
      linear_combination z/2*e - t/2
    · apply (eq_div_iff hz.ne').2
      linear_combination z/2*e + t/2
  · rintro ⟨rfl,rfl⟩
    constructor
    · ring
    · field_simp
      ring

/-- Both null phase rates get the same correction. The log
normalization comes from the triangle moment, not an extra
running clock. At this stage n and m denote the two unperturbed
radial derivatives, and σ the shift of the material position. -/
theorem same_tick_response {R f z F : ℝ} (hr : 0 < R) (hf : 0 < f) (hz : 0 < z)
    (hF : 0 < F) (k s L P n m σ : ℝ) :
    let X := R*f*(R*z/2)
    let dX := -P*(R*f)^2
    let dl := 2*k*z*f
    let d := dArea k R f F s*L
    let ν := Real.sqrt F*z/f
    ν*((dX/X+dX/X-dl)/2)+n*σ = rateGap P k z F n σ ∧
    F*((-d)/(-1/2)+d/(1/2)-dl)+m*σ = roomGap k R f z F s L m σ ∧
    0 < ν := by
  refine ⟨?_,?_,by positivity⟩
  · unfold rateGap
    field_simp
    ring
  · unfold roomGap
    ring

/-- A descending profile at an extremum of the free opening.
A small bound on the effect of radial transport is needed only
for the frequency. It follows in the weak coupling limit. -/
theorem material_separation {k R f z F s L P n σ : ℝ}
    (hk : 0 < k) (hr : 0 < R) (hf : 0 < f) (hz : 0 < z)
    (hF : 0 < F) (hs : 0 < s) (fall : L < 0)
    (motion : n*σ < Real.sqrt F*(2*P+k*z^2)) :
    rateGap P k z F n σ < 0 ∧ roomGap k R f z F s L 0 σ < 0 := by
  constructor
  · unfold rateGap
    linarith
  · unfold roomGap dArea
    rw [zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg hF (sub_neg.mpr
      ((mul_neg_of_pos_of_neg (by positivity) fall).trans (by positivity)))

/-- A strict negative coefficient implies a genuine interval
of finite effects even if higher order errors have either sign. -/
theorem actual_separation {x y : ℝ → ℝ} {q : ℝ}
    (limit : Tendsto (fun e => (x e-y e)/e^2) (𝓝[>] 0) (𝓝 q)) (sign : q < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), x e < y e := by
  filter_upwards [limit.eventually (gt_mem_nhds sign), self_mem_nhdsWithin] with e h p
  have he : 0 < e := p
  exact sub_neg.mp ((div_neg_iff.mp h).resolve_left
    (fun a => (not_lt.mpr (sq_nonneg e)) a.2)).1

end ExchangePhysics.ClockGravity
