import ExchangePhysics.ClockGravity.SameFlow

/-!
Z is the fixed-time radius derivative and T the slope-normalized
proper derivative on fixed radius. Z=(V+U)/2 and T=(V-U)/2 where
U=∂u/r_u and V=∂v/r_v. The bracket [Z,T] = -D T. A time
label commuting with radius therefore has derivative c T with c'=D c.
The single generator is the energy read on the outer cut.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

def kinetic (p w : Dial) : ℝ := bill p + bill w
def radialBill (F : ℝ) (h p w : Dial) := stored h + F * kinetic p w

/-- X=w-p and Y=w+p. These are identities for the energy in
the body and its crossing current, including binding. -/
theorem polar_energy {F : ℝ} (hF : 0 ≤ F) (h p w : Dial) :
    (density F h (w+p) + density F h (w-p))/2 = radialBill F h p w ∧
    (density F h (w+p) - density F h (w-p))/2 = F * pairing p w ∧
    0 ≤ density F h (w+p) := by
  refine ⟨?_,?_,?_⟩
  · simp [density, radialBill, kinetic, bill, pairing]
    ring
  · simp [density, bill, pairing]
    ring
  · have hs : 0 ≤ stored h := by
      obtain ⟨hpos,hs⟩ := positive_scale h
      unfold stored
      unfold pairing at hs
      nlinarith [mul_self_nonneg h.1,mul_self_nonneg h.2]
    have hk : 0 ≤ bill (w+p) :=
      div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num)
    exact add_nonneg hs (mul_nonneg hF hk)

/-- At a scalar f, let P=Tf, S=Zf and Q=f_uv/(alpha beta).
Then U(Vf)=Q-D(S+P) and V(Uf)=Q-D(S-P). The same mixed
derivative fixes the rate of ANY coordinate change, including when
f has no relation to the storage dynamics. -/
theorem commutation_test (P S Q D c cr : ℝ) :
    cr*P + c*((Q-D*(S+P)) - (Q-D*(S-P)))/2 = (cr-c*D)*P := by ring

/-- The common propagation rate divided by F is the integrating
factor B for the energy variation. Here N=A F_m. -/
theorem rate_is_weight {F B R N D Fr Br : ℝ} (h p w : Dial)
    (hf : F ≠ 0)
    (d : D = curvature F R N h)
    (mass : Fr = R + N * radialBill F h p w) :
    (Br*F + B*Fr = D*(B*F)) ↔ Br = -N * kinetic p w * B := by
  have r : Fr = F*D + N*F*kinetic p w := by
    rw [d, mass]
    unfold radialBill curvature
    field_simp
    ring
  rw [r]
  constructor
  · intro q
    apply mul_right_cancel₀ hf
    linarith
  · intro q
    rw [q]
    ring

/-- Outer energy and its marginal prices. A is absorbed here into
K and W, so Jm is F_m. Z is an arbitrary variation of the mass.
The last equality allows the coupling itself to vary, Jg = F_g. -/
theorem marginal (m mr F B Br K W Jm Jg Z Zr dK dW dg : ℝ)
    (eq : mr = F*K+W) (f : F = 1+Jm*m)
    (b : Br = -Jm*K*B)
    (lin : Zr = Jm*K*Z + F*dK + dW + Jg*K*dg) :
    Br*m + B*mr = B*(K+W) ∧
    Br*Z + B*Zr = B*(F*dK + dW + Jg*K*dg) := by
  rw [eq,f,b,lin,f]
  constructor <;> ring

/-- Given the mixed rule, compute the acceleration of the ACTUAL
writing using Z²h-T²h = H-Dw, without postulating a force.
p=Th, w=Zh. No numerical gravitational potential is added. -/
theorem intrinsic_acceleration (r F D : ℝ) (h p w Zw Tp : Dial)
    (mix : Zw - Tp = response r F h (w-p) (w+p) - D • w) :
    Tp = Zw + (2/r+D) • w - F⁻¹ • gradCost h := by
  rw [sub_eq_iff_eq_add] at mix
  rw [mix]
  apply Prod.ext <;> simp [response, div_eq_mul_inv] <;> ring

/-- c=BF and pi=A p. The force in the pi equation is the
derivative of A c w minus B A ∇V. It coincides with the first
variation of the outer energy, even when B varies across the body. -/
theorem common_generator {F : ℝ} (hf : F ≠ 0) (A B r D : ℝ)
    (h w Zw : Dial) :
    (A*(B*F)) • (Zw + (2/r+D) • w - F⁻¹ • gradCost h) =
      (A*(B*F)) • Zw + ((2/r*A)*(B*F) + A*(D*(B*F))) • w
        - (B*A) • gradCost h := by
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> field_simp

/-- Conservation of signed turn and the exact energy flux, on
an arbitrary spatial cut. The variables labelled r are radius
derivatives. p and w are the actual derivatives, not a separate
oscillator. -/
theorem common_currents (r F A B D : ℝ) (h p w pr wr pt wt : Dial)
    (force : pt = (B*F) • wr + ((B*F)*(2/r+D)) • w - B • gradCost h)
    (comm : wt = (B*F) • pr + (D*(B*F)) • p) :
    A*(spin ((B*F) • p) p + spin h pt) =
      (2/r+D)*A*(B*F)*spin h w +
      A*(B*F)*(spin w w + spin h wr) ∧
    B*A*(F*(pairing p pt + pairing w wt) + pairing (gradCost h) ((B*F) • p)) =
      (B*F)^2*A*((2/r+2*D)*pairing p w + pairing pr w + pairing p wr) := by
  rw [force,comm]
  constructor
  · simp [spin, gradCost]
    ring
  · simp [pairing]
    ring

end ExchangePhysics.ClockGravity
