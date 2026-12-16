module

public import P.RationalPointApproximation.PlaceApproximation.IntermediateFieldGt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open scoped NNReal

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]

namespace MetricSpaceStepConditionConcaveOn

variable (S : MetricSpaceStepConditionConcaveOn 𝔏 X) {IntegralIdentityLogCondition : Set (L2Filtration 𝔏)} {Y : Finset (L2Filtration 𝔏)} {P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem DerivationIntermediateFieldCondition.drop (hΛ : Λ ∈ S.BsImpl) (hst : S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) (hL : ComputableMultisetCondition Y P r)
    (gam_3 : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {A : ℝ≥0} {u z w : L2Filtration 𝔏} (hYMembership : A • u ∈ Y) (hu : CardFilterCondition u)
    (hz : z ∈ IntegralIdentityLogCondition) (hw : CardFilterCondition w) (hMem_22 : A • w ∈ IntegralIdentityLogCondition) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.mvPolynomialInProof_4 Λ z (S.R Λ (A • (u ⊞₂ w))) - S.mvPolynomialInProof_4 Λ z (S.R Λ (A • w))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) := by
  have hcb : ∀ p q : L2Filtration 𝔏, CardFilterCondition p → CardFilterCondition q → CardFilterCondition (p ⊞₂ q) := by
    intro p q hp hq
    have h1 := RadialMetricAction.matrixBound (L2Filtration.const (1 : ℝ) : L2Filtration 𝔏) p q
    have h2 := RadialMetricAction.matrixBound (L2Filtration.const (-1 : ℝ) : L2Filtration 𝔏) p q
    simp only [L2Filtration.matrixEqMul] at h1 h2
    unfold CardFilterCondition at hp hq ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨hLocGt, -⟩ := hL
  obtain ⟨hNegAbsLe, -⟩ := hLocGt _ hYMembership
  obtain ⟨hzcImpl, -, hzr, hMap_293⟩ := gam_3 z hz
  obtain ⟨hGam_3, hGam, -, hGam_4⟩ := gam_3 _ hMem_22
  have hr' : 0 ≤ r' := (RadialMetricAction.valueNonneg z).trans hzr
  have hn1 : S.R Λ (A • w) ∈ S.relationGt IntegralIdentityLogCondition Λ 1 := Or.inr ⟨Λ, Set.mem_singleton _, A • w, hMem_22, rfl⟩
  have hn2 : S.R Λ (A • w) ∈ S.relationGt IntegralIdentityLogCondition Λ 2 := Or.inl hn1
  have hPowEqBy_192 : S.R (S.R Λ (A • w)) z ∈ S.relationGt IntegralIdentityLogCondition Λ 2 :=
    Or.inr ⟨S.R Λ (A • w), hn1, z, hz, rfl⟩
  obtain ⟨a, ha⟩ := hGam
  have hnB : S.R Λ (A • w) ∈ S.BsImpl := S.stepCondition_10 Λ hΛ _ hGam_3 a ha
  have hAbsLeIdentity_18 := (abs_le.mp (hGam_4 _ hYMembership)).1
  have hMatrixIdentity_176 : |conePairing (A • u) z| ≤ κ := hMap_293 _ hYMembership
  have hg1 : S.mvPolynomialInProof_4 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) z) ≤ e + κ := by
    have h1 := hst.subBound_2 _ hPowEqBy_192 _ hYMembership
    have h2 := S.hMatrixBound_7 Λ hΛ (A • u) (A • w) hNegAbsLe hGam_3
    unfold mvPolynomialInProof_4 at h1 ⊢
    linarith
  have hswap := S.mvPolynomialLeAdd_5 hnB hNegAbsLe hzcImpl hMatrixIdentity_176 hg1 (by linarith)
    (by linarith : radius z ≤ r' + 1) (by linarith : (1 : ℝ) ≤ r' + 1)
  have mvPolynomialOptionEquivPolynomial : e + κ + κ = e + 2 * κ := by ring
  rw [mvPolynomialOptionEquivPolynomial] at hswap
  have hlowImpl := S.hMatrixBound_7 _ hnB z (A • u) hzcImpl hNegAbsLe
  have hMatrixEqBy_56 : -κ ≤ conePairing z (A • u) := by
    rw [RadialMetricAction.matrixIdentity]
    exact (abs_le.mp hMatrixIdentity_176).1
  have prodMulDistribHprod : A • (u ⊞₂ w) = A • u ⊞₂ A • w := RadialMetricAction.boxIdentity A u w
  have hdefImpl : S.polynomialMvPolynomial_2 Λ (A • u) (A • w) ≤ e + κ := by
    have h1 := hst.subBound_2 _ hn2 _ hYMembership
    unfold polynomialMvPolynomial_2
    linarith
  have hd2Impl := S.distLeMul_43 hΛ hNegAbsLe hGam_3 ⟨a, ha⟩
  rw [← prodMulDistribHprod] at hd2Impl
  have hd : dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
    calc _ = √(dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(2 * (e + κ)) := Real.sqrt_le_sqrt (by linarith)
  have hm1 : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := by
    apply S.hZMembership Λ hΛ
    rw [prodMulDistribHprod]
    exact hcb _ _ hNegAbsLe hGam_3
  have hm2Impl : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.hZMembership _ hnB _ hNegAbsLe
  have hlip := S.subLeDist_3 _ hm1 _ hm2Impl z 0 hzcImpl L2Filtration.valueEqZero_6
  rw [S.boundedDegreeMvPolynomial_7 _ hm1, S.boundedDegreeMvPolynomial_7 _ hm2Impl, sub_zero, sub_zero] at hlip
  have hl2Impl : |S.b z (S.R Λ (A • (u ⊞₂ w))) - S.b z (S.R (S.R Λ (A • w)) (A • u))| ≤
      r' * √(2 * (e + κ)) :=
    hlip.trans (mul_le_mul hzr hd dist_nonneg hr')
  have hpos : 0 ≤ 2 * (r' + 1) * √(e + 2 * κ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ r' * √(2 * (e + κ)) := mul_nonneg hr' (Real.sqrt_nonneg _)
  unfold mvPolynomialInProof_4 at hswap ⊢
  rw [abs_le] at hl2Impl ⊢
  constructor <;> linarith [hl2Impl.1, hl2Impl.2]

end MetricSpaceStepConditionConcaveOn

end ArtinLSeries.PlaceApproximation
