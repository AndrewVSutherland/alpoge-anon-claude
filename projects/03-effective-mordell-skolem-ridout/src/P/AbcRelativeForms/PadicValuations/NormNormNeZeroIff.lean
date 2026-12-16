module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition
public import P.AbcRelativeForms.PadicValuations.ValuationIdentityCastPos
public import P.AbcRelativeForms.PadicValuations.ClsSupport

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem prodEqSum_7 {w : PrImpl L} {q : ℕ} (hw : Over w q) {ι : Type} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) : pMemIdeal w q (∏ i ∈ s, f i) = ∑ i ∈ s, pMemIdeal w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (BlowupSubstitution.valuationIdentityCastPos L w q hw).1 1 one_ne_zero
    simpa using h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (BlowupSubstitution.valuationIdentityCastPos L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

variable [IsGalois ℚ L]

theorem sumEqPadicValRat {w : PrImpl L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, pMemIdeal w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  rw [← prodEqSum_7 hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (BlowupSubstitution.valuationIdentityCastPos L w q hw).1 _ hN]
  simp

theorem logIdentity_112 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp

theorem normNormNeZeroIff_2 : NumberFieldIsGaloisCondition_13 := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  have hfin : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, id (pMemIdeal (w q) q (g y)) * Real.log q) =
        (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
    simp only [id]
    rw [sumEqPadicValRat (hw q) hy]
  have hinf : (∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖)) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype]
    simp only [id]
    rw [Finset.sum_neg_distrib, logIdentity_112 τ hy]
  have hsum := (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.hasSumGtPadicValRat hN).tsum_eq
  rw [tsum_eq_finsum (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.primesDistinct hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  unfold primesLog_2
  rw [finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]

end Arithmetic.WittVectorMethod.NumberFieldSide
