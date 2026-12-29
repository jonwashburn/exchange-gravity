import ExchangePhysics.ClockGravity.Body

/-!
The matter whose turn is paid for by the generator must also
source the exterior gravitational field. Two useful comparisons:
a first integral for a localized rotor, and an exact finite
difference for arbitrary neighboring data. All derivatives with
respect to r are expressed at a point.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

/-- z' and j' from cz = ω f and (Acj)' = A(B f/s - ω z).
A is the sphere area, L = ω/c, U = f/s. -/
theorem pressure_contraction (r F D A z j L U jr zr : ℝ)
    (zfield : zr = L*j-D*z)
    (jfield : F*jr = U-F*(L*z+(2/r+D)*j)) :
    F*A*(z*zr+j*jr)-A*U*j =
      -2*F*D*(A*(z^2+j^2)/2) - 2/r*F*A*j^2 := by
  rw [zfield]
  linear_combination A*j*jfield

/-- The active mass inferred from the derivative of the proper
clock factor is B(m+rP), P=F K-W. The next equality computes
its radial derivative without assuming a further field equation.
The two appearances of z are the SAME time row. -/
theorem active_source {r : ℝ} (hr : r ≠ 0) (g A m F B D K W ω f z j Br mr Fr Kr Wr : ℝ)
    (turn : B*F*z = ω*f)
    (kin : K = A*(z^2+j^2)/2)
    (mass : mr = F*K+W)
    (clock : Br = g/r*K*B)
    (area : F*D = g*m/r^2-g*W/r)
    (opening : Fr = F*D-g/r*F*K)
    (profile : F*(Kr-2/r*K) - (Wr-2/r*W) = -2*F*D*K - 2/r*F*A*j^2) :
    2*r^2 * (F*Br + B*Fr/2) = g*B*(m+r*(F*K-W)) ∧
    Br*(m+r*(F*K-W)) + B*(mr+ (F*K-W)+r*(Fr*K+F*Kr-Wr)) =
      2*ω*(A*f*z) - 2*B*W := by
  rw [mass,clock,opening]
  have d : r^2*(F*D) = g*m-g*r*W := by
    rw [area]
    field_simp
  have k : r*(F*Kr-Wr) = 2*(F*K-W)-2*r*F*D*K - 2*F*A*j^2 := by
    linear_combination (norm := (field_simp; ring)) r*profile
  constructor
  · linear_combination (norm := (field_simp; ring)) B*d
  · linear_combination (norm := (field_simp; ring)) B*k - B*K/r*d + 4*B*F*kin + 2*A*z*turn

def storeExcess (h u : Dial) :=
  (pairing u u - (scaleOf (h+u) - scaleOf h)^2) / (2 * scaleOf h)

/-- Exact, without a smallness or convexity approximation. -/
theorem store_remainder (h u : Dial) :
    stored (h+u) - stored h = pairing (gradCost h) u + storeExcess h u := by
  obtain ⟨hh,a⟩ := positive_scale h
  have b := (positive_scale (h+u)).2
  unfold stored storeExcess gradCost
  simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add] at *
  field_simp
  nlinarith

def extraWork (p w v y : Dial) := pairing p v + pairing w y
def excessAt (A B F G ω : ℝ) (h p w u v y : Dial) :=
  B*A*(G*kinetic v y + storeExcess h u + (G-F)*extraWork p w v y)
    - ω*A*spin u v

/-- Snapshot at phase zero. Let u,v,y be arbitrary increments of
the writing, time row and spatial row. G is the comparison opening.
On integration the last two terms on the left are (Acj u₁)'.
The first expression on the left is exactly outer_difference's
integrand. -/
theorem excess_identity {A B F ω f z j : ℝ} (G : ℝ) (u v y : Dial)
    (turn : B*F*z = ω*f) :
    let h : Dial := (f,0)
    let p : Dial := (0,z)
    let w : Dial := (j,0)
    B*A*(G*(kinetic (p+v) (w+y)-kinetic p w) +
        (stored (h+u)-stored h))
      - ω*A*(spin (h+u) (p+v)-spin h p)
      - A*(B*f/scaleOf h-ω*z)*u.1 - A*(B*F)*j*y.1 =
      excessAt A B F G ω h p w u v y := by
  dsimp only
  rw [store_remainder]
  simp only [excessAt, extraWork, kinetic, bill, pairing, spin, gradCost,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    div_eq_mul_inv]
  linear_combination A*v.2*turn

/-- For a differentiable change of the branch, including changes
of the coupling, derivatives of mass and charge have a single
boundary term. Z = δm, T = δ(Afz), d = Acj, U=f/s. -/
theorem body_variation {A B F ω f z j : ℝ}
    (r m K Br J Z Zr T d dr U df dj dz dg : ℝ)
    (turn : B*F*z = ω*f)
    (b : Br = -J*K*B)
    (lin : Zr = J*K*Z + F*(A*(z*dz+j*dj)) + A*U*df - m*K/r*dg)
    (charge : T = A*(df*z+f*dz))
    (mul : d = A*(B*F)*j)
    (eq : dr = A*(B*U-ω*z)) :
    Br*Z+B*Zr - (dr*df + d*dj) =
      ω*T - dg*(B*m*K/r) := by
  rw [b,lin,charge,mul,eq]
  linear_combination A*dz*turn

/-- Only on a regular fixed-charge branch. The denominator is
I+4ω²⟨f,L₊⁻¹f⟩. P and Q are the two known projections obtained
after solving with L₊⁻¹. -/
theorem turn_solve (I ω a P Q t : ℝ) (regular : I+4*ω^2*a ≠ 0) :
    ∃! x : ℝ, 2*ω*(P+2*ω*a*x)+I*x+Q=t := by
  refine ⟨(t-Q-2*ω*P)/(I+4*ω^2*a), ?_, ?_⟩
  · linear_combination (div_mul_cancel₀ (t-Q-2*ω*P) regular)
  · intro y h
    apply (eq_div_iff regular).2
    linarith

end ExchangePhysics.ClockGravity
