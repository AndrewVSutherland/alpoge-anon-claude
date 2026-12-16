module

public import P.BoxTileEstimates.ShearedBoxEstimates.Exact
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.SqrtOneNegLeNegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxTileEstimates

theorem topUniqueAnti {L : Type*} [CompleteRankLattice L] {y : L2Filtration L} {r R : ℝ} (hy : StepCondition y r) (t : ℝ≥0)
    (hR : (t : ℝ) * r ≤ R) : (t • y).LowStepFtopData R := by
  have hw : y.LowStepFtopData r := by
    refine ⟨fun a ha => ?_, hy.2⟩
    exact top_unique (hy.1 ▸ y.anti ha)
  have hs := hw.smul t
  refine ⟨fun a ha => hs.low a (le_trans ha (neg_le_neg hR)), fun a ha => hs.high a (lt_of_le_of_lt hR ha)⟩

theorem distLeAdd_60 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (hM : totalRank (M.Sub Unit) = 1)
    {x v : M.F} {R : ℕ} (hvImpl : v.LowStepFtopData (R : ℝ)) {ε : ℝ} (hxv : dist x v ≤ ε) :
    dist (BinaryForms.roundedTruncation R x) x ≤ 1 + 2 * ε := by
  have hc : L2Filtration.truncate (R : ℝ≥0) v = v := L2Filtration.LowStepFtopData.lamIdentity_2 (R := (R : ℝ≥0)) (by simpa using hvImpl)
  have hlip : dist (L2Filtration.truncate (R : ℝ≥0) x) v ≤ dist x v := by
    have := (L2Filtration.lipschitzWithGtLam (L := M.Sub Unit) (R : ℝ≥0)).dist_le_mul x v
    rw [hc, NNReal.coe_one, one_mul] at this
    exact this
  have weierstrassCurve_31 : dist (L2Filtration.truncate (R : ℝ≥0) x) (BinaryForms.roundedTruncation R x) ≤ 1 := by
    have := L2Filtration.distLeMul (L := M.Sub Unit) (θ := 0) one_pos (L2Filtration.truncate (R : ℝ≥0) x)
    rw [hM, Real.sqrt_one, mul_one] at this
    simpa [BinaryForms.roundedTruncation] using this
  calc dist (BinaryForms.roundedTruncation R x) x ≤ dist (BinaryForms.roundedTruncation R x) (L2Filtration.truncate (R : ℝ≥0) x) + dist (L2Filtration.truncate (R : ℝ≥0) x) x :=
        dist_triangle _ _ _
    _ ≤ 1 + (dist (L2Filtration.truncate (R : ℝ≥0) x) v + dist v x) := by
        rw [dist_comm]; exact add_le_add weierstrassCurve_31 (dist_triangle _ _ _)
    _ ≤ 1 + 2 * ε := by rw [dist_comm v x]; linarith

theorem powBoundInProof_1845 {T s : ℝ} (hT : 100 ≤ T) (hs : 0 ≤ s) : 2 * (s * (T ^ 3)⁻¹) ≤ s / T ^ 2 := by
  have hT0Impl : 0 < T := by linarith
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2 s, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, ← mul_assoc]
  have h2 : 0 < (T ^ 2)⁻¹ := by positivity
  have h1 : 2 * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hT0Impl]; linarith
  nlinarith

theorem scBound_3 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z →
      ∃ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤
          1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c₀, hc₀⟩ := boxGt_2 hS c₁
  refine ⟨c₀, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J k ν hν hH σ' _ R hR₁ _ Z hZImpl => ?_⟩
  have hz : ∀ u, dist (BinaryForms.roundedTruncation R (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z))
      (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ 1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
    intro u
    obtain ⟨y, hy, hdy⟩ := (hc₀ c hc w sc g hR hG e st m l L q₀ N Q H hsetImpl J (ν u) (hH u)).2.2.2.1 Z hZImpl
    refine distLeAdd_60 w.A.mass (v := σ' • y) (topUniqueAnti hy.range σ' ?_) ?_
    · have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [RadialMetricAction.distIdentity, dist_comm]
      exact mul_le_mul_of_nonneg_left hdy σ'.coe_nonneg
  refine ⟨{ g := fun u => zMod_9 (ν u)
            det := fun u => by simp [zMod_9, Matrix.det_fin_two]
            pairwise_point_ne := fun u v huv => by
              have : (ν u : ℚ) ≠ ν v := by exact_mod_cast hν.ne huv
              simpa [zMod_9, eq_comm] using this
            z := fun u => BinaryForms.roundedTruncation R (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z)
            R := fun _ => R
            int := fun u => BinaryForms.rangeStepIdentity R _ }, fun _ => rfl, fun _ => rfl, hz⟩

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.SqrtOneNegLeNegTheory

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxTileEstimates

theorem scBound (hS : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z →
      ∃ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ 2 + σ' / sc.T ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := SqrtOneNegLeNegTheory.scBound_3 hS 3
  refine ⟨c₀, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J k ν hν hH σ' h1 R hR₁ hR₂ Z hZImpl
    => ?_⟩
  obtain ⟨D, hg, hRD, hd⟩ := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H hsetImpl J ν hν hH σ' h1 R hR₁ hR₂ Z hZImpl
  have hkeyImpl := SqrtOneNegLeNegTheory.powBoundInProof_1845 sc.tEqLeSelfPowLe σ'.coe_nonneg
  exact ⟨D, hg, hRD, fun u => (hd u).trans (by linarith)⟩

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
