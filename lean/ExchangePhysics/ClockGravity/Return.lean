import ExchangePhysics.ClockGravity.Preparation

/-!
Finite error and sign tests for the response to an initially
localized twist. Off the direct pulse, the two characteristic
derivatives receive the same signed integral of the earlier writing.
The tail coefficient is the one from Diamond. The size of the
variation of that coefficient has to be controlled, not set to zero.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

/-- At radius r use θ=arcsin(e ρ χ/rf), ρ=R f(R), with |sin θ|<1.
Hence the initial difference of r h is exactly linear in amplitude,
and the time rows agree if the common turn vanishes on the band. -/
theorem initial_twist {r f e ρ a z : ℝ} (hr : 0 < r) (hf : 0 < f)
    (small : |e*ρ*a/(r*f)| ≤ 1) (off : z = 0 ∨ a = 0) :
    let θ := Real.arcsin (e*ρ*a/(r*f))
    r • (atHand f θ - atHand f (-θ)) = ((0,2*e*ρ*a) : Dial) ∧
    acrossHand z θ = acrossHand z (-θ) := by
  dsimp only
  constructor
  · have h := Real.sin_arcsin (abs_le.mp small).1 (abs_le.mp small).2
    ext <;> simp [atHand,hand,h]
    field_simp
    ring
  · rcases off with c|c <;> simp [acrossHand,c]

/-- Error of the mixed force. ∆y is the actual difference of
the second entries of ψ. L is the freely transported endpoint sum.
No linearization of P₊ ψ₊ − P₋ ψ₋ has been made. -/
theorem tail_remainder (p q x y P L : ℝ) :
    p*x-q*y-P*L = (p-P)*(x-y) + P*(x-y-L) + (p-q)*y := by ring

/-- Difference X=∆ψ_u along v, t=(v−R)/e. Also applicable to
−∆ψ_v along −u. J is a primitive of the prepared twist χ.
The bound can be used in either direction of traversal. -/
theorem controlled_impulse {a b e ρ P C : ℝ} {X t J χ : ℝ → ℝ}
    (le : a ≤ b)
    (flow : ∀ s ∈ Set.Icc a b, HasDerivAt X (-e*t s) s)
    (shape : ∀ s ∈ Set.Icc a b, HasDerivAt J (χ s) s)
    (err : ∀ s ∈ Set.Icc a b, |-e*t s + e^2*P*ρ*χ s| ≤ C) :
    |X b-X a + e^2*P*ρ*(J b-J a)| ≤ C*(b-a) := by
  let Z := fun s => X s + e^2*P*ρ*J s
  have d : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt Z (-e*t s + e^2*P*ρ*χ s) (Set.Icc a b) s :=
    fun s h => ((flow s h).add ((shape s h).const_mul _)).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment' d
    (C := C) (fun s hs => by rw [Real.norm_eq_abs]; exact err s ⟨hs.1, hs.2.le⟩)
    b (Set.right_mem_Icc.mpr le)
  rw [Real.norm_eq_abs, show Z b - Z a = X b-X a + e^2*P*ρ*(J b-J a) by
    unfold Z; ring] at h
  exact h

/-- ∆ψ_u and ∆ψ_v are zero on their respective initial feet.
They have the same sign on the far side of the direct pulse. -/
theorem two_residuals {a b e ρ P C : ℝ} {X Y t u J χ : ℝ → ℝ}
    (le : a ≤ b) (hx : X a = 0) (hy : Y b = 0)
    (fx : ∀ s ∈ Set.Icc a b, HasDerivAt X (-e*t s) s)
    (fy : ∀ s ∈ Set.Icc a b, HasDerivAt Y (e*u s) s)
    (shape : ∀ s ∈ Set.Icc a b, HasDerivAt J (χ s) s)
    (ex : ∀ s ∈ Set.Icc a b, |-e*t s + e^2*P*ρ*χ s| ≤ C)
    (ey : ∀ s ∈ Set.Icc a b, |-e*u s + e^2*P*ρ*χ s| ≤ C)
    (resolved : C*(b-a) < e^2*P*ρ*(J b-J a)) :
    X b < 0 ∧ Y a < 0 := by
  have i := controlled_impulse le fx shape ex
  have j := controlled_impulse (X := -Y) (t := u) le
    (fun s hs => by simpa using (fy s hs).neg) shape ey
  rw [hx,sub_zero] at i
  rw [Pi.neg_apply,Pi.neg_apply,hy,neg_zero,zero_sub,neg_neg] at j
  constructor
  · linarith [(abs_le.mp i).2]
  · linarith [(abs_le.mp j).2]

/-- At leading order on an interval outside the twist,
ψ = R f, X = (−(r f)', z R W)/2 in the initial frame.
The correction from α h in the transverse derivative h_u
is first order during transit and third order after transit. -/
theorem pulse_rows {R f : ℝ} (hr : 0 < R) (hf : 0 < f)
    (P I j z W F k : ℝ) :
    let h : Dial := (f,0)
    let a : Dial := (-j/2,z*W/2)
    let d : Dial := (0,-P*f*I)
    let u : Dial := (0,f/(2*R))
    let A := sphere R
    A*F*pairing ((-2:ℝ) • a) ((-2:ℝ) • d) = -2*A*F*z*W*P*f*I ∧
    -k*R*pairing ((-2:ℝ) • a) ((-2:ℝ) • d) = 2*k*R*z*W*P*f*I ∧
    A*F*pairing ((-2:ℝ) • a) ((-2:ℝ) • u) = A*F*z*W*f/R ∧
    Real.sqrt F * spin h (d+d) / pairing h h = -2*Real.sqrt F*P*I ∧
    A*spin h (d+d) = -2*A*P*f^2*I := by
  simp only [pairing, spin, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [mul_zero,add_zero,zero_add] <;>
    field_simp <;> ring

end ExchangePhysics.ClockGravity
