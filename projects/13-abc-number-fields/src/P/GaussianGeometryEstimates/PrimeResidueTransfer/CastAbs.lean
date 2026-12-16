import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.UnitSpecIsUnitOfDvdUnitTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem castAbs : HeightTransferCondition_39 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botInProof_3, hZMod_20, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, hAnd, -, -, -, -, hLevelIdentity, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T hNeInProof hβ hT hlev
  have transcendentalZMod := hLevelIdentity S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine primesCondition_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' hEImpl
    obtain ⟨E, hE, rfl⟩ := hZMod_20 ((P : ℕ) ^ n) Z E' p α γ β χ hNeInProof hu hEImpl
    show dist (A.reduceFiltration P y) (S.ζ P _ a) ≤ e
    rw [(S.lamInProof_3 P hP).mvPolynomialDvdAeval E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) hNeInProof hu hE.1 hlev]
    exact h1 E hE
  · intro h
    refine primesCondition_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.reduceFiltration P y) (S.ζ P _ a) ≤ e := h1 _ (botInProof_3 ((P : ℕ) ^ n) Z E p α γ β χ hE hNeInProof hu)
    rwa [(S.lamInProof_3 P hP).mvPolynomialDvdAeval E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) hNeInProof hu hE.1 hlev] at h2

theorem castAbs_2 : HeightTransferCondition_43 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstInProof, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, hAnd, -, -, -, -, hLevelIdentity, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have transcendentalZMod := hLevelIdentity S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine primesCondition_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' hEImpl
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
      ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := hconstInProof ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ hEImpl hsurj hcomp
  have hEqImpl : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E'
        α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [hEqImpl] at h2
  show dist (A.reduceFiltration P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE

end Arithmetic.E.InlCondition.filterInProof.UnitSpecIsUnitOfDvdUnitTheory
