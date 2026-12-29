import ExchangePhysics.ClockGravity.Turning

/-!
What is needed for gravitational binding. The same amplitudes pay
for the pressure, the turn, the gravitational constraint and the
remaining mass at infinity. The branch itself is DiluteFamily.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

/-- s = cosh a, f = sinh a, L = ω/c. No extra material pressure. -/
theorem turn_contraction (r F D A z j L f s jr zr : ℝ)
    (zfield : zr = L*s*j-D*z)
    (jfield : F*jr = f-F*(L*s*z+(2/r+D)*j)) :
    F*A*(z*zr+j*jr)-A*f*j =
      -2*F*D*(A*(z^2+j^2)/2) - 2/r*F*A*j^2 := by
  rw [zfield]
  linear_combination A*j*jfield

/-- First variation at fixed g. da varies the hyperbolic radius,
df = s da. Active mass uses active_source with turn_contraction. -/
theorem turn_variation {A B F ω f z j : ℝ}
    (K J Z Br Zr T d dr s da dj dz : ℝ)
    (turn : B*F*z = ω*f)
    (b : Br = -J*K*B)
    (lin : Zr = J*K*Z + F*(A*(z*dz+j*dj)) + A*f*da)
    (charge : T = A*(s*da*z+f*dz))
    (mul : d = A*(B*F)*j)
    (eq : dr = A*(B*f-ω*s*z)) :
    Br*Z+B*Zr - (dr*da + d*dj) = ω*T := by
  rw [b,lin,charge,mul,eq]
  linear_combination A*dz*turn

/-- The dimensionless derivative of the proper lapse is D-Fr/(2F).
This local identity controls the sign of pressure at a zero. -/
theorem pressure_slope (r F D Fr z j f zr jr L s : ℝ)
    (zfield : zr = L*s*j-D*z)
    (jfield : F*jr = f-F*(L*s*z+(2/r+D)*j)) :
    Fr*(z^2+j^2)/2+F*(z*zr+j*jr)-f*j =
      -(F*D-Fr/2)*(z^2+j^2) - 2/r*F*j^2 := by
  linear_combination turn_contraction r F D 1 z j L f s jr zr zfield jfield

theorem inward_pull {m r A g F e j : ℝ} (hm : 0 < m) (hr : 0 < r) (hA : 0 < A)
    (hg : 0 < g) (hF : 0 < F) (he : 0 < e) (p : ℝ) (hp : 0 ≤ p) :
    let l := g*(m+r*A*p)/(2*r^2*F)
    0 < l ∧ -(e+p)*l-2*F*j^2/r < 0 := by
  intro l
  have h : 0 < l := by unfold l; positivity
  exact ⟨h,sub_neg.mpr (lt_of_lt_of_le
    (mul_neg_of_neg_of_pos (by linarith) h) (by positivity))⟩

theorem stationary_maximum {w s f t : ℝ} (hs : 1 < s) (hw : 0 < w)
    (hf : 0 < f) (ht : 0 < t) (p : 2*t < w*(s+1)) :
    f*(1-w*s/t) < 0 := by
  exact mul_neg_of_pos_of_neg hf (sub_neg.mpr ((lt_div_iff₀ ht).mpr (by nlinarith)))

/-- In the rescaled equation X is μ/x, C is cosh a, E is exp(δ b)
and J is (exp(δ b)-1)/(δ b), including its continuous extension. -/
def shapeTerm (δ X b J C w κ : ℝ) :=
  1-X-(1-δ)*(b*J*C+δ*w/κ)

theorem regular_shape (δ X b J C w κ E : ℝ)
    (e : E-1 = δ*b*J) (s : C-1 = δ^2*w/κ) :
    δ * shapeTerm δ X b J C w κ = (1-δ*X)-(1-δ)*E*C := by
  unfold shapeTerm
  linear_combination (1-δ)*C*e + (1-δ)*s

theorem newton_shape (X b w κ : ℝ) :
    shapeTerm 0 X b 1 1 w κ = 1-(X+b) := by
  simp [shapeTerm]
  ring

theorem no_flat_limit {I T : ℝ} (i : 0 < I) (t : 0 ≤ T) (eqn : T+I = 0) : False :=
  (ne_of_gt (add_pos_of_nonneg_of_pos t i)) eqn

/-- I mass, T squared gradient, D full symmetric interaction.
U reads a single radial order. -/
theorem binding_sixth {I T D U : ℝ} (hi : 0 < I)
    (dilate : D = 4*T) (eqn : T+I = D) (ordered : 2*U = D) :
    T/2-U/2 = -I/6 ∧ T/2-U/2 < 0 ∧ T/2-D/2 ≠ -I/6 := by
  constructor
  · linarith
  constructor
  · linarith
  · intro e
    linarith

/-- Independent derivative calculation. Units are gQ/ε and gM/ε.
If the linear and cubic coefficients of Q are I and a, equality
of the two variations fixes the cubic coefficient of M. -/
theorem marginal_sixth (I a b : ℝ) (variation : 3*b = 3*a-I/2) :
    b-a = -I/6 := by linarith

/-- Fixed nonzero turn with small total cost. t ≥ 1,
L=t⁻⁴ and |log L| ≤ 4t. The three costs and the plateau
estimate are sufficient, independently of what the edge does. -/
theorem flat_trial {t Q C G W I : ℝ} (ht : 1 ≤ t)
    (hI : t^4 ≤ 12*I/Real.pi)
    (hg : G ≤ C*t^2/t^4) (hw : W ≤ 32*Real.pi/(3*t^4)) :
    Q^2/(2*I)+G+W ≤ (6*Q^2/Real.pi+C+32*Real.pi/3)/t^2 := by
  have p : 0 < t := by linarith
  have a := (le_div_iff₀ Real.pi_pos).mp hI
  have b : 0 < I := by linarith [show 0 < t^4*Real.pi by positivity]
  have e : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have f : Q^2/(2*I) ≤ 6*Q^2/Real.pi/t^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_right e Real.pi_pos.le) a) (sq_nonneg Q)]
  have g : G ≤ C/t^2 := by
    apply hg.trans
    apply le_of_eq
    field_simp
  have w : W ≤ (32*Real.pi/3)/t^2 := by
    apply hw.trans
    rw [show (32*Real.pi/3)/t^2 = 32*Real.pi/(3*t^2) by field_simp]
    gcongr
  linarith [show (6*Q^2/Real.pi+C+32*Real.pi/3)/t^2 =
    6*Q^2/Real.pi/t^2+C/t^2+(32*Real.pi/3)/t^2 by ring]

/-- The scaling row w has L₊w = -2u and c_w = c > 1.
The Volterra equation is (L₊ + 2u ⊗ c_)V = 0. The input
volterra is exactly the remaining analytic Wronskian test. -/
theorem kernel_reduction {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] E) (a : E →ₗ[ℝ] ℝ) (w u : E) (hu : u ≠ 0)
    (scale : L w = (-2:ℝ) • u) (center : 1 < a w)
    (volterra : ∀ x, L x + (2*a x) • u = 0 → x = 0) :
    Function.Injective L := by
  have zero : ∀ v, L v = 0 → v = 0 := by
    intro v hv
    let t := a v/(a w - 1)
    have e : t*(a w-1) = a v := div_mul_cancel₀ _ (by linarith)
    have b : v-t • w = 0 := by
      apply volterra
      rw [map_sub,L.map_smul,hv,scale,map_sub,a.map_smul,smul_eq_mul,
        smul_smul,zero_sub,← neg_smul,← add_smul]
      rw [show -(t*(-2))+2*(a v-t*a w) = 0 by linarith,zero_smul]
    rw [sub_eq_zero.mp b] at hv ⊢
    rw [L.map_smul,scale,smul_smul,smul_eq_zero] at hv
    have p := (mul_eq_zero.mp (hv.resolve_right hu)).resolve_right (by norm_num)
    rw [p,zero_smul]
  intro x y h
  exact sub_eq_zero.mp (zero (x-y) (by rw [map_sub,h,sub_self]))

end ExchangePhysics.ClockGravity
