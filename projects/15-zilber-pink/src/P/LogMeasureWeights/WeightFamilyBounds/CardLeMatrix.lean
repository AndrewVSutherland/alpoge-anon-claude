module
public import P.LogMeasureWeights.WeightFamilyBounds.DistLeMul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {m : ℕ}

theorem cardLeMatrix_7 (hW : IooCondition) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ windowRange p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    radius ((N.card : ℝ≥0) • coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam U) E₁ E₂ s) ^ 2 ≤
      conePairing (fibZMod p N (coneInProof_17 S n m (gam U) E₁ E₂) s) ((N.card : ℝ≥0) • coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have hSubMemPow : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr hk0Impl
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have measurableSetInProof_34 : MeasurableSet U := hU.measurableSet
  have hPU : MeasurableCondition_3 p (gam U) := measurableConditionGam_3 hW measurableSetInProof_34 hUI
  set ξ := fibZMod p N (coneInProof_17 S n m (gam U) E₁ E₂) s with hξ
  set A : ℝ := 12 * radius ξ + 8 with hA
  apply IncludeFinTwoArrowEquivTheory.powLeMatrix_9 (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t ht0Impl ht1Impl
  obtain ⟨η, Λ, hη, coeffReverse, hsub, hBasePowPos⟩ := gamStrictBound S.seven_le hU hUI (pow_pos ht0Impl 2)
  have hI : ∀ l ∈ Λ, window η l ⊆ windowRange p := fun l hl => (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, MeasurableCondition_3 p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) := fun l hl => measurableConditionToNNReal_5 (hI l hl)
  have hAevalIdentity_9 : MeasurableCondition_3 p (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) := MeasurableCondition_3.mprInProof (t := Λ) hPl
  have hGamIdentity_6 : hasSumGtSum p (gam U) (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) < t ^ 2 := hBasePowPos
  have hP0 : ∀ l, 0 ≤ weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) := fun l =>
    integral_nonneg fun μ => by positivity
  have hSubmoduleLeH : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) -
      A * t * weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) ≤
      conePairing ξ (k • coneInProof_18 S n m ε (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s) := by
    intro l hl
    have hparImpl := coeffReverse.par l hl
    have hle : IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l ≤ gam U := IncludeFinTwoArrowEquivTheory.gamBound (hsub l hl)
    have primeInProof_32 : MeasurableCondition_3 p (gam U - IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) := MeasurableCondition_3.intermediateFieldGt hPU (hPl l hl).1
    have hsplit : coneInProof_17 S n m (gam U) E₁ E₂ = fun v =>
        coneInProof_17 S n m (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ v ⊞₂ coneInProof_17 S n m (gam U - IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ v := by
      funext v
      rw [← addIdentity_264 S (hPl l hl) primeInProof_32 hm hE v, add_tsub_cancel_of_le hle]
    have hAevalNeZero_3 := matrixBound_53 N (coneInProof_17 S n m (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂)
      (coneInProof_17 S n m (gam U - IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at hAevalNeZero_3
    have hRangeEqSumNonneg : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        conePairing (coneInProof_17 S n m (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ w) (coneInProof_17 S n m (gam U - IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => matrixNonneg_20 S (hPl l hl) primeInProof_32 hm hE w v
    have valuationAlgebraMap_5 : dist (fibZMod p N (coneInProof_17 S n m (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂) s)
        (k • coneInProof_18 S n m ε (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * windowMass η)) :=
      distLeMul_42 S hparImpl (hI l hl) hm hk hE s
    have key := IncludeFinTwoArrowEquivTheory.powLeMatrix_6 (u := ξ) (by linarith) valuationAlgebraMap_5
    have hErrBound := IncludeFinTwoArrowEquivTheory.powBoundInProof_115 hparImpl ht0Impl ht1Impl hη.le
    have hWLeD : 0 ≤ windowMass η := by
      rw [← hparImpl.indicatorBaseIdentity.1]
      exact integral_nonneg fun μ => by positivity
    have hLoNonneg_2 : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [hparImpl.expLeY]) (by linarith [hparImpl.eta_lt])
    have hLoLeLam : lo η l ≤ l := by
      unfold lo
      nlinarith [hparImpl.expLeY, hparImpl.eta_pos]
    have hValueNonneg : 0 ≤ lo η l * (η * √(2 * windowMass η)) :=
      mul_nonneg hLoNonneg_2 (mul_nonneg hparImpl.eta_pos.le (Real.sqrt_nonneg _))
    have hLogEqBy_2 : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hLoNonneg_2 hLoLeLam 2
    have hPowEqBy_289 : (lo η l * (η * √(2 * windowMass η))) ^ 2 ≤ 2 * (η * l) ^ 2 * windowMass η := by
      calc (lo η l * (η * √(2 * windowMass η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * windowMass η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * windowMass η)) :=
            mul_le_mul_of_nonneg_right hLogEqBy_2 (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * windowMass η := by ring
    have hδ : lo η l * (η * √(2 * windowMass η)) ≤ 4 * t * weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt hPowEqBy_289)).trans hErrBound.1
    have hδ2 := hPowEqBy_289.trans hErrBound.2
    have h1 := mul_le_mul_of_nonneg_left hδ (valueNonneg ξ)
    have sqrtLog_7 : radius (k • coneInProof_18 S n m ε (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) := by
      rw [valuationIdentity_3, mul_pow, ← matrixEqPow, matrixEqMeasurePrime S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have hSumMemUniv : ∑ l ∈ Λ, conePairing ξ (k • coneInProof_18 S n m ε (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s) ≤
      conePairing ξ (k • coneInProof_18 S n m ε (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s) := by
    simp_rw [matrixIdentity_2]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (matrixBound_78 S Λ (γ := fun l => IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) hPl hm hSubMemPow hE ξ s) (NNReal.coe_nonneg k)
  have hSumIdentity_13 : radius (k • coneInProof_18 S n m ε (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) := by
    rw [valuationIdentity_3, mul_pow, ← matrixEqPow, matrixEqMeasurePrime S hAevalIdentity_9 hAevalIdentity_9 hm hε hE s, IncludeFinTwoArrowEquivTheory.sumIdentity_51 coeffReverse hI]
    ring
  have hlowImpl : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) ≤
      conePairing ξ (k • coneInProof_18 S n m ε (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum hSubmoduleLeH).trans hSumMemUniv)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, weightInner p (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) :=
    Finset.sum_nonneg fun l _ => hP0 l
  refine ⟨k • coneInProof_18 S n m ε (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [RadialMetricAction.distIdentity]
    have hd2Impl := distEqPow_4 S hPU hAevalIdentity_9 hm hSubMemPow hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (coneInProof_18 S n m ε (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s)
        (coneInProof_18 S n m ε (gam U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 ht0Impl.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * hasSumGtSum p (gam U) (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left hGamIdentity_6 hc
      nlinarith
    calc (k : ℝ) * dist (coneInProof_18 S n m ε (∑ l ∈ Λ, IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) E₁ E₂ s)
          (coneInProof_18 S n m ε (gam U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0Impl.le
  ·
    rw [hSumIdentity_13]
    refine le_trans ?_ hlowImpl
    have realInProof_40 : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ realInProof_40] at hC
    have hCt := mul_le_mul_of_nonneg_right hC ht0Impl.le
    have hCS := mul_le_mul_of_nonneg_right hCt hS0
    nlinarith

end ZeroFreeHalfPlane.Cone
