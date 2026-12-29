import ExchangePhysics.ClockGravity.Binding

/-!
The charge of a writing and its price at infinity can separate
arbitrarily far, even while every opening is positive. The precise
barrier concerns GLOBAL minimization at nonzero coupling. No
formation history or nonlinear instability follows.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

/-- A narrow ring has amplitude f(r/e), momentum
q f(r/e)/(e³I), I the integral of sphere(x) f(x)². -/
def bandTime (e q I : ℝ) (f : ℝ → ℝ) (r : ℝ) := q*f (r/e)/(e^3*I)
def bandK (e q I : ℝ) (f j : ℝ → ℝ) (r : ℝ) :=
  sphere r * (bandTime e q I f r ^ 2 + (j (r/e)/e)^2) / 2
def bandW (e : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  sphere r * stored (f (r/e),0)

theorem band_charge {e I : ℝ} (he : 0 < e) (hi : 0 < I)
    (f J : ℝ → ℝ) (q : ℝ)
    (start : J 1 = 0) (finish : J 2 = I)
    (j : ∀ x ∈ Set.Icc 1 2, HasDerivAt J (sphere x * f x ^ 2) x) :
    let Q := fun r => q*J (r/e)/I
    Q e = 0 ∧ Q (2*e) = q ∧
      ∀ r ∈ Set.Icc e (2*e), HasDerivAt Q
        (sphere r * spin (f (r/e),0) (0,bandTime e q I f r)) r := by
  dsimp only
  have c : 2*e/e = 2 := mul_div_cancel_right₀ _ he.ne'
  refine ⟨by rw [div_self he.ne', start, mul_zero, zero_div],
    by rw [c,finish,mul_div_cancel_right₀ _ hi.ne'], ?_⟩
  intro r hr
  have k : r/e ∈ Set.Icc 1 2 :=
    ⟨(one_le_div he).2 hr.1, (div_le_iff₀ he).2 hr.2⟩
  have u := (j _ k).comp r ((hasDerivAt_id' r).div_const e)
  convert (u.const_mul q).div_const I using 1
  unfold sphere spin bandTime
  field_simp
  ring

/-- The sign is independent of the price of the radial and
time rows, however large. -/
theorem unspent_derivative {r g : ℝ} (hr : 0 < r)
    {m B : ℝ → ℝ} {K W : ℝ}
    (a : HasDerivAt m (room g r (m r) * K + W) r)
    (b : HasDerivAt B (-slope g r * K * B r) r) :
    HasDerivAt (fun x => B x * (x - g*m x)) (B r*(1-g*W)) r := by
  have d := b.mul ((hasDerivAt_id' r).sub (a.const_mul g))
  convert d using 1
  unfold room slope
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Start empty inside the ring. It can never shut its own
opening as long as gW<1. The entire exterior energy is at most
2e/g no matter how large the kinetic bill. -/
theorem band_barrier {e g : ℝ} (he : 0 < e) (hg : 0 < g)
    {B m K W : ℝ → ℝ} (m0 : m e = 0)
    (a : CostCut g e (2*e) m K W) (b : RateCut g e (2*e) B K)
    (small : ∀ r ∈ Set.Icc e (2*e), 0 < B r ∧ g*W r < 1) :
    (∀ r ∈ Set.Icc e (2*e), 0 < room g r (m r)) ∧ m (2*e) < 2*e/g := by
  have le : e ≤ 2*e := by linarith
  have d : ∀ r ∈ Set.Icc e (2*e),
      HasDerivAt (fun x => B x*(x-g*m x)) (B r*(1-g*W r)) r := by
    intro r hr
    have k : r ∈ Set.uIcc e (2*e) := by rwa [Set.uIcc_of_le le]
    exact unspent_derivative (he.trans_le hr.1) (a r k) (b r k)
  have inc : MonotoneOn (fun x => B x*(x-g*m x)) (Set.Icc e (2*e)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have k := interior_subset hx
      rw [(d x k).deriv]
      exact (mul_pos (small x k).1 (sub_pos.mpr (small x k).2)).le
  have pos : ∀ r ∈ Set.Icc e (2*e), g*m r < r := by
    intro r hr
    have k : e ∈ Set.Icc e (2*e) := ⟨le_rfl, le⟩
    have c := inc k hr hr.1
    dsimp only at c
    rw [m0, mul_zero, sub_zero] at c
    exact sub_pos.mp (pos_of_mul_pos_right ((mul_pos (small e k).1 he).trans_le c)
      (small r hr).1.le)
  refine ⟨?_, (lt_div_iff₀ hg).2 ?_⟩
  · intro x hx
    exact sub_pos.mpr ((div_lt_one (he.trans_le hx.1)).2 (pos x hx))
  · rw [mul_comm]
    exact pos _ ⟨le,le_rfl⟩

/-- K dominates the time price. Integrating B'/B over the ring
then bounds the interior clock factor exponentially in e⁻⁴. -/
theorem charge_has_delay {r e g I : ℝ}
    (hr : 0 < r) (he : 0 < e) (hg : 0 < g) (hi : 0 < I) (le : r ≤ 2*e)
    (q : ℝ) (f j : ℝ → ℝ) :
    g*q^2/(4*e^4*I) * (sphere (r/e)*f (r/e)^2/(e*I)) ≤
      g/r * bandK e q I f j r := by
  unfold bandK bandTime sphere
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr le)
    (show 0 ≤ q^2 * (f (r/e))^2 by positivity),
    show 0 ≤ 2*e^5*I^2*j (r/e)^2 by positivity]

/-- An exterior time bound that sees what the exterior mass
misses. The rate B e is the entire empty interior rate.
The normalization is B(2e)=1. -/
theorem band_delay {e g I : ℝ} (he : 0 < e) (hg : 0 < g) (hi : 0 < I)
    (q : ℝ) (f j J B : ℝ → ℝ)
    (start : J 1 = 0) (finish : J 2 = I)
    (pay : ∀ x ∈ Set.Icc 1 2, HasDerivAt J (sphere x * f x ^ 2) x)
    (rate : RateCut g e (2*e) B (bandK e q I f j))
    (pos : ∀ r ∈ Set.Icc e (2*e), 0 < B r)
    (outer : B (2*e) = 1) :
    B e ≤ Real.exp (-(g*q^2/(4*e^4*I))) := by
  have le : e ≤ 2*e := by linarith
  let L := g*q^2/(4*e^4*I)
  let c := fun r => Real.log (B r) - L*(J (r/e)/I)
  have H : ∀ r ∈ Set.Icc e (2*e), HasDerivAt c
      (g/r * bandK e q I f j r - L*(sphere (r/e)*f (r/e)^2/(e*I))) r := by
    intro r hr
    have k : r ∈ Set.uIcc e (2*e) := by rwa [Set.uIcc_of_le le]
    have u : r/e ∈ Set.Icc 1 2 :=
      ⟨(one_le_div he).2 hr.1, (div_le_iff₀ he).2 hr.2⟩
    have d := (((pay _ u).comp r ((hasDerivAt_id' r).div_const e)).div_const I).const_mul L
    have h := (rate r k).log (pos r hr).ne'
    convert h.sub d using 1
    rw [mul_div_cancel_right₀ _ (pos r hr).ne']
    unfold slope
    ring
  have inc : MonotoneOn c (Set.Icc e (2*e)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (H x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (H x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have k := interior_subset hx
      rw [(H x k).deriv]
      exact sub_nonneg.mpr (charge_has_delay (he.trans_le k.1) he hg hi k.2 q f j)
  have k : e ∈ Set.Icc e (2*e) := ⟨le_rfl,le⟩
  have v := inc k ⟨le,le_rfl⟩ le
  unfold c at v
  rw [div_self he.ne',mul_div_cancel_right₀ _ he.ne',start,finish,outer,
    Real.log_one,div_self hi.ne',zero_div,mul_zero,sub_zero,mul_one,zero_sub] at v
  exact (Real.log_le_iff_le_exp (pos e k)).mp v

end ExchangePhysics.ClockGravity
