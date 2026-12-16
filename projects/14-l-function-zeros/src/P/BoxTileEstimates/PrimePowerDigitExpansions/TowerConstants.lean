module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
public import P.GaloisPrimeEstimates.ScaleParameters.TruncIdentity
public import P.GaloisPrimeEstimates.TruncatedTowers.DNotMemAdjoin
public import P.GaloisPrimeEstimates.ArithmeticDegree.Quantitative2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.TruncSumEqSingleOfMemTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem iEqJ_24 {g : TendstoFinsetSumCondition} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) : i = j := by
  by_contra hNeInProof
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendstoGtElimDistinct a → μ ∈ g.tendstoGtElimDistinct b → False := by
    intro a b hab ha hb
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.hValuePos_2.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.hValuePos.le
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases Nat.lt_or_gt_of_ne hNeInProof with h | h
  · exact key h hi hj
  · exact key h hj hi

def towerConstants_16 (g : TendstoFinsetSumCondition) (l L m : ℕ) (hK : l + L ≤ g.K) : TowerConstantsImpl g L where
  finiteTypeEqSpec := fun i => if i < l + L then m else 0
  anti := by
    intro i j hij
    show (if j < l + L then m else 0) ≤ (if i < l + L then m else 0)
    by_cases h1 : i < l + L
    · rw [if_pos h1]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (by omega)]
  flat := by
    intro i hi
    show (if i < l + L then m else 0) = (if 0 < l + L then m else 0)
    rw [if_pos (by omega), if_pos (by omega)]
  zero := by
    intro i hi
    show (if i < l + L then m else 0) = 0
    rw [if_neg (by omega)]

theorem towerConstantsLeM (g : TendstoFinsetSumCondition) (l L m : ℕ) (hK : l + L ≤ g.K) : (towerConstants_16 g l L m hK).n ≤ m := by
  show (if 0 < l + L then m else 0) ≤ m
  split_ifs <;> omega

theorem towerConstantsEqIco (g : TendstoFinsetSumCondition) (l L m : ℕ) (hK : l + L ≤ g.K) (i : ℕ) :
    (towerConstants_16 g l L m hK).cardBound_2 i = if i ∈ Finset.Ico l (l + L) then m else 0 := by
  show (if i < l + L then m else 0) - (if i + L < l + L then m else 0) = _
  by_cases h1 : i < l + L
  · by_cases h2 : l ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩), Nat.sub_zero]
    · rw [if_pos h1, if_pos (by omega), Nat.sub_self,
        if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]

theorem cardBoundIdentity_12 {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.tendstoGtElimDistinct i₀)
    (hi : i₀ < n) : t.rangeCardBound n d μ = if d < t.cardBound_2 i₀ then 1 else 0 := by
  unfold TowerConstantsImpl.rangeCardBound
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (iEqJ_24 h' hmem)) _
    · rfl

theorem valueEqZero_1329 {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {n d : ℕ} {μ : ℝ}
    (h' : ∀ i < n, μ ∉ g.tendstoGtElimDistinct i) : t.rangeCardBound n d μ = 0 := by
  unfold TowerConstantsImpl.rangeCardBound
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem existsNeZeroPrime_2 (hS : NeZeroMeasurableConditionCondition) : ∃ cF : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData cF sc g →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → MeasurableCondition m a → (∀ j μ, a j μ ≤ 1) → g.LamCondition a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
    ∀ k : ℕ, m ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ (q₀ : ℝ) ^ k →
      (q₀ : ℝ) ^ k ≤ Real.exp sc.T →
    (∀ η : ℕ → ℝ → ℝ≥0, MeasurableCondition sc.n η → g.LamCondition η → (∀ j μ, η j μ ≤ 1) →
      Nonempty (w.AtTopMeasureCondition sc (q₀ ^ k) η)) →
    ∃ (η : ℕ → ℝ → ℝ≥0) (J' : w.AtTopMeasureCondition sc (q₀ ^ k) η), (∀ j μ, a j μ ≤ η j μ) ∧
      ∀ X : MixedSampleSpace → ZMod (q₀ ^ k), IsUniformLocal X →
        conePairing (J'.Y X) (entropyFiltration w.A.toGaussianGeometry fun o => (X o).val / q₀ ^ m) ≤ 1 / sc.T := by
  obtain ⟨c, hc⟩ := ZeroFreeHalfPlane.inlMemCone hS (quantitativeInProof_9 hS)
  refine ⟨c, ?_⟩
  intro w sc g hAddLeFoldl q₀ _ hq hLogLePow_13 l L hAlgebraMapEqLL hIcoInclusion a m hm ha ha1Impl _ haw k hmkImpl hlowImpl hupImpl sinInProof_4
  have subIff_4 : (towerConstants_16 g l L m hAlgebraMapEqLL).n ≤ m := towerConstantsLeM g l L m hAlgebraMapEqLL
  have hAevalIdentity_40 : ((towerConstants_16 g l L m hAlgebraMapEqLL).trunc (towerConstants_16 g l L m hAlgebraMapEqLL).n).of_applyInProof =
      (towerConstants_16 g l L m hAlgebraMapEqLL).rangeCardBound g.K := TowerConstantsImpl.truncIdentity_5 _
  have hIs : MeasurableCondition sc.n ((towerConstants_16 g l L m hAlgebraMapEqLL).trunc (towerConstants_16 g l L m hAlgebraMapEqLL).n).of_applyInProof :=
    TowerConstantsImpl.measurableConditionTrunc _ (subIff_4.trans hm)
  have hdiscInProof_2 : g.LamCondition ((towerConstants_16 g l L m hAlgebraMapEqLL).trunc (towerConstants_16 g l L m hAlgebraMapEqLL).n).of_applyInProof := by
    rw [hAevalIdentity_40]
    refine ⟨fun d i hi μ hμ μ' hμ' => ?_, fun d μ hμ => valueEqZero_1329 _ hμ⟩
    rw [cardBoundIdentity_12 _ hμ hi, cardBoundIdentity_12 _ hμ' hi]
  have hle : ∀ j μ, ((towerConstants_16 g l L m hAlgebraMapEqLL).trunc (towerConstants_16 g l L m hAlgebraMapEqLL).n).of_applyInProof j μ ≤ 1 := by
    intro j μ
    rw [hAevalIdentity_40]
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      rw [cardBoundIdentity_12 _ hValuePos_29 hi]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    · push_neg at hμ
      rw [valueEqZero_1329 _ hμ]
      exact zero_le_one
  have hgeImpl : ∀ j μ, a j μ ≤ ((towerConstants_16 g l L m hAlgebraMapEqLL).trunc (towerConstants_16 g l L m hAlgebraMapEqLL).n).of_applyInProof j μ := by
    intro j μ
    by_cases h0 : a j μ = 0
    · rw [h0]; exact zero_le
    · obtain ⟨i, hIndepIdentity_6, hValuePos_29⟩ := haw j μ h0
      have hjm : j < m := by
        by_contra hj
        exact h0 (by rw [ha.2.2.2 j (not_lt.mp hj)]; rfl)
      have hILeK : i < g.K := by
        have := (Finset.mem_Ico.mp hIndepIdentity_6).2
        omega
      rw [hAevalIdentity_40, cardBoundIdentity_12 _ hValuePos_29 hILeK, towerConstantsEqIco, if_pos hIndepIdentity_6, if_pos hjm]
      exact ha1Impl j μ
  obtain ⟨J⟩ := sinInProof_4 _ hIs hdiscInProof_2 hle
  refine ⟨_, J, hgeImpl, fun X hX => ?_⟩
  exact hc w sc g hAddLeFoldl ⟨q₀, hq⟩ hLogLePow_13 L (towerConstants_16 g l L m hAlgebraMapEqLL) (subIff_4.trans hm) hIcoInclusion k m subIff_4 hmkImpl hlowImpl hupImpl J X hX

end ArtinLSeries.MatrixDimDimData.TruncSumEqSingleOfMemTheory
