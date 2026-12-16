import P.LocalDegreesAtPrimes.ImageDefectSums.PrimesStepCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

variable {A₀ : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F)

private theorem relNeTop (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelAddEdistTheory.relBound _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem addBound_429 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' hGt_10 : B.M.Sub Unit) :
    B.relToReal_2 ℓ a U hGt_10 ≤ B.relToReal_2 ℓ a U U' + B.relToReal_2 ℓ a U' hGt_10 := by
  unfold NumberFieldPrimesPlaceDegData.relToReal_2
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.grpOver ℓ U' ⊔ o) (B.grpOver ℓ hGt_10 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) := by
    have h := RelAddEdistTheory.relLeENNReal (B.pl ℓ).T.toMeasuredSubmoduleSystem (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ hGt_10 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) :=
    (RelAddEdistTheory.relBound_2 _ _ (B.grpOver ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (relNeTop B ℓ ha U U')
      (relNeTop B ℓ ha U' hGt_10)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨relNeTop B ℓ ha U U', relNeTop B ℓ ha U' hGt_10⟩) hle

theorem unfoldSumAddDistrib : PrimesSubCondition_12 := by
  intro A q a U U' hGt_10 ha
  unfold NumberFieldPrimesPlaceDegData.indepConditionNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (addBound_429 A.B ℓ ha U U' hGt_10) (Real.log_natCast_nonneg _)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
