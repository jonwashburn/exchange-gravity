import ExchangePhysics.ClockGravity.Tilt

/-!
Architecture. A single writing pays the two shares. Enough information
to price a spatial layer in two frames fixes both mass changes. One
of the *same* charges in the light limit controls the opening along that
family. The two resolution orders for mass and the actual signed turn
then give two coupled mixed updates. No matter equation or radial
acceleration is a premise. This is a local statement in the smooth,
positive, round sector, not a global existence theorem.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

/-- Label conversion for the future family with decreasing radius.
The magnitude of its slope is U. G is the uncorrected second slope
and B the logarithmic derivative of the label calibration, normalized
as in Tilt. Nonzero width bills are handled in thin_cut. -/
def PaidOpening (r U g A F R D : ℝ) (h X : Dial) : Prop :=
  ∃ B G : ℝ,
  B = G + D - changeF F R (-g*A/r) h X / F ∧
  U^2 + r * U^2 * (G - B) = U^2 - g * (A*U^2*bill X)

def PaidLayer (L U A aM bM : ℝ) (h X Y : Dial) : Prop :=
  (aM+bM)/2 = layer L U A h X Y ∧
    (2*aM+bM/2)/2 = layer (2*L) (U/2) A h X Y

/-- The actual directional bills and balances, for all incoming data,
force the joint update even at fixed amplitude and in the empty state. -/
theorem one_flow {r L U g A R : ℝ} (hr : 0 < r) (hl : 0 < L) (hu : 0 < U)
    (X : Dial) (aM bM D : Dial → Dial → ℝ) (H : Dial → Dial → Dial)
    (ch : ∀ Y, Continuous (fun h => H h Y)) (cy : ∀ h, Continuous (H h))
    (cut : ∀ h Y, PaidLayer L U A (aM h Y) (bM h Y) h X Y)
    (paid : ∀ h Y, PaidOpening r U g A (L*U) R (D h Y) h X)
    (book : ∀ h Y, BothBooks r (L*U) R (-g*A/r) (D h Y) h X Y (H h Y)) :
    ∀ h Y, aM h Y = A*L*density (L*U) h Y ∧ bM h Y = A*U*density (L*U) h X ∧
      D h Y = curvature (L*U) R (-g*A/r) h ∧ H h Y = response r (L*U) h X Y := by
  have hf := (mul_pos hl hu).ne'
  have loss : ∀ h Y, lossResidual (L*U) R (-g*A/r) (D h Y) h X = 0 := by
    intro h Y
    obtain ⟨B,G,cal,cost⟩ := paid h Y
    exact from_affine_read h X hr.ne' hu.ne' hf cal cost
  intro h Y
  have c := two_observers L U A _ _ h X Y (cut h Y).1 (cut h Y).2
  exact ⟨c.1,c.2,through_rotation hf X D H ch cy book loss h Y⟩

/-- The competing law agrees on the entire constant-modulus
sector. Every nonzero k is excluded by a disturbed opening. -/
theorem rotation_is_not_enough {F r U k : ℝ} (hf : F ≠ 0) (hr : r ≠ 0)
    (hu : U ≠ 0) (hk : k ≠ 0) (g A R : ℝ) (h X Y : Dial) :
    (bias h X Y = 0 →
      otherD F R (-g*A/r) k h X Y = curvature F R (-g*A/r) h ∧
      otherH r F k h X Y = response r F h X Y) ∧
    (bias h X Y ≠ 0 →
      ¬ PaidOpening r U g A F R (otherD F R (-g*A/r) k h X Y) h X) := by
  constructor
  · intro hz
    simp [otherD, otherH, hz]
  · rintro hz ⟨B,G,cal,cost⟩
    have d := from_affine_read h X hr hu hf cal cost
    rw [(same_books hf r R (-g*A/r) k h X Y).2] at d
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hf) hk) (pow_ne_zero 2 hz)) d

end ExchangePhysics.ClockGravity
