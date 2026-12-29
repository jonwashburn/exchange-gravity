import ExchangePhysics.ClockGravity.OuterRead

/-!
A cut experiment with two smooth compact preparations. Every enclosed
mass and both instantaneous null mass fluxes agree. Actual local
frequency comparisons on passing fronts separate the preparations.
The proper rate is observable by a comparison of fixed-radius observers.
Here we prove the algebra and the propagation identity for neighboring
fronts. Producing a readable front takes separate work.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

/-- Separation in area-radius of two neighboring fronts obeys
dξ/dt = c_r ξ, dr/dt=c, c_r/c=D. Hence their proper separation
is ξ/√F and their proper repetition rate scales as √F/ξ. -/
def logShift (F D alongF : ℝ) := alongF / (2*F) - D

theorem front_rate {ξ f : ℝ → ℝ} {r F D alongF : ℝ}
    (hf : 0 < f r) (hx : 0 < ξ r)
    (f2 : f r ^ 2 = F)
    (f' : HasDerivAt f (alongF / (2 * f r)) r)
    (x' : HasDerivAt ξ (D * ξ r) r) :
    HasDerivAt (fun t => f t / ξ t) (f r / ξ r * logShift F D alongF) r := by
  have h := f'.div x' hx.ne'
  rw [← f2]
  convert h using 1
  unfold logShift
  field_simp

theorem redshift_formula {F : ℝ} (hf : F ≠ 0) (R N : ℝ) (h Y : Dial) :
    logShift F (curvature F R N h) (changeF F R N h Y) =
      -curvature F R N h / 2 + N * bill Y / 2 := by
  unfold logShift curvature changeF density
  field_simp
  ring

/-- The extra share in the second preparation can be smooth
at a zero of f. This odd expression uses no unsigned square
root of a squared derivative. -/
def displaced (f F : ℝ) : ℝ :=
  f * Real.sqrt (2/((1+scaleOf (f,0))*F))

theorem displaced_cost {F : ℝ} (hf : 0 < F) (f : ℝ) :
    F * displaced f F ^ 2 = 2 * stored (f,0) := by
  obtain ⟨hs,e⟩ := positive_scale (f,0)
  simp [pairing] at e
  unfold displaced stored
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

/-- Data S are h=(f,0), p=0, w=(f',0).
Data P are h=0, p=(f',displaced f F), w=0.
The local fluxes on BOTH sides, not only the mass profile, agree.
The signed turn is zero in each preparation. -/
theorem equal_profiles {F : ℝ} (hf : 0 < F) (f u : ℝ) :
    let w : Dial := (u,0)
    let p : Dial := (u, displaced f F)
    density F (f,0) w = density F 0 p ∧
    density F (f,0) w = density F 0 (-p) ∧
    spin (f,0) 0 = spin 0 p ∧
    kinetic p 0 - kinetic 0 w = stored (f,0)/F := by
  have z : stored 0 = 0 := by simp [stored,scaleOf,pairing]
  have e := displaced_cost hf f
  dsimp only
  simp only [density, kinetic, z, bill, pairing, spin, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_neg, Prod.snd_neg]
  refine ⟨?_,?_,by ring,?_⟩
  · linarith
  · linarith
  · field_simp
    linarith

/-- The rate of frequency change on an outward front differs
at the same radius, even with identical slopes, enclosed masses
and directional mass gradients. N = -g A/r is negative. -/
theorem same_mass_different_shift {F N : ℝ} (hf : 0 < F) (hn : N < 0)
    (R u f : ℝ) (nz : f ≠ 0) :
    let w : Dial := (u,0)
    let p : Dial := (u, displaced f F)
    let δ := logShift F (curvature F R N 0) (changeF F R N 0 p) -
      logShift F (curvature F R N (f,0)) (changeF F R N (f,0) w)
    δ = N * stored (f,0) / F ∧ δ < 0 := by
  have z : stored 0 = 0 := by simp [stored,scaleOf,pairing]
  have ht : 0 < stored (f,0) := by
    obtain ⟨hs,e⟩ := positive_scale (f,0)
    simp [pairing] at e
    unfold stored
    nlinarith [sq_pos_of_ne_zero nz]
  have a := (equal_profiles hf f u).1
  have h : changeF F R N (f,0) (u,0) = changeF F R N 0 (u,displaced f F) := by
    unfold changeF
    rw [a]
  dsimp only
  rw [h]
  have cut : ∀ s, logShift F (curvature F R N 0) s -
      logShift F (curvature F R N (f,0)) s = N * stored (f,0) / F := by
    intro s
    unfold logShift curvature
    rw [z]
    ring
  rw [cut]
  exact ⟨rfl, div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn ht) hf⟩

end ExchangePhysics.ClockGravity
