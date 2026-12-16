module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MatrixLeSum
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataIdealInclusion2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubring2
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem detEqOne_13 (μ : Type) [Fintype μ] [DecidableEq μ] : (matrixInProof_183 μ).det = 1 := by
  let e : Option μ ≃ μ ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit μ
  rw [← Matrix.det_reindex_self e]
  have h : Matrix.reindex e e (matrixInProof_183 μ) = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, e, matrixInProof_183, Matrix.one_apply, Matrix.fromBlocks,
        Matrix.of_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem localResolutionDataMatrix_5 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) (hYIdentity_2 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : MvPolynomialSubringCondition L) (q : ι → ℕ) [∀ i, NeZero (q i)]
        (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
        (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.LogCondition_4 f f' →
        ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, IntegralIdentityLogCondition E.w E.sc m (q i)) →
        (∀ i, E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') (q i)) → E.LocalResolutionDataCondition X →
        conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f') q X)) ≤
          (E.Z ^ k)⁻¹) :
    ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : MvPolynomialSubringCondition L) (a c : Option μ → MeasurableBddAboveCarrier L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), G = 1 ∨ G = matrixInProof_183 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.LogCondition_4 f f' →
      ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.idealInclusion f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.idealInclusion f' τ j μ') →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') (q' i)) →
      E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W →
      (∀ i, eventProbability (fun ω => E.finrankBound (E.disjointUnionImpl f + E.disjointUnionImpl f') (W i) ω ≠
        E.submoduleExpIdentity_6 G (E.disjointUnionImpl f + E.disjointUnionImpl f') X i ω) ≤ E.sc.τ / 16) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤ (E.Z ^ k)⁻¹  := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := localResolutionDataMatrix (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := existsSubgroupMvPolynomial (L := L) κ (k + κ + 2)
  obtain ⟨k₃, c₃, h₃⟩ := localResolutionDataSubring_3 (L := L) k₁
  obtain ⟨c₄, h₄⟩ := hYIdentity_2 κ (k + 1)
  obtain ⟨diagonalInProof_6, h₅⟩ := localResolutionDataIdealInclusion hH (max (max k₁ k₂) k₃)
  obtain ⟨c₆, h₆⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆, ?_⟩
  intro E hE μ _ _ m f f' a c G q q' _ _ X W hG hcard hm1 realInProof_34 hmn hf hf' sumCondition_5 coeffInProof_52 hFa hFc hac hcc hSqImpl hcardHf hX hW
    hres
  have epInProof_3 : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆ → E.SubringLamCondition c' := fun c' h => hE.mono h
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hinv : ∀ i j : ℕ, i ≤ j → (E.Z ^ j)⁻¹ ≤ (E.Z ^ i)⁻¹ := fun i j h =>
    inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 h)
  have hk1Impl : k₁ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2Impl : k₂ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk3 : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
  have hIdealInclusionIdentity_14 : ∀ g : MvPolynomialSubringCondition L, (∀ τ j, g τ j ≤ m) → ∀ q₀ : ℕ, IntegralIdentityLogCondition E.w E.sc m q₀ → E.MatrixPosCardBitsData m (E.idealInclusion g) q₀ :=
    fun g hg q₀ hq => ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E hg, hq⟩
  have hDisjointUnionBound : ∀ g : MvPolynomialSubringCondition L, (∀ τ j, g τ j ≤ m) → E.disjointUnionImpl g ≤ E.disjointUnionImpl f + E.disjointUnionImpl f' →
      E.NeZeroSubmoduleCondition m (E.disjointUnionImpl f + E.disjointUnionImpl f') (E.Z ^ max (max k₁ k₂) k₃)⁻¹ (E.idealInclusion g) := by
    intro g hg hgt
    obtain ⟨F, hHf_13, hFeqImpl⟩ := evalEqTotalDegree E m g hg
    have hgtImpl : (E.disjointUnionImpl g : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by exact_mod_cast hgt : (E.disjointUnionImpl g : ℝ) ≤ ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ)) coeffInProof_52
    have hR := h₅ E (epInProof_3 diagonalInProof_6 (by omega)) m (E.disjointUnionImpl g) (F (E.disjointUnionImpl g)) hm1 realInProof_34 hmn hgtImpl ⟨F, hHf_13, rfl⟩
    rw [clsIdentity E hFeqImpl] at hR
    exact NeZeroSubmoduleCondition.mono le_rfl hgt le_rfl hR
  have hSubalgebraEndMembership := hDisjointUnionBound f hf (Nat.le_add_right _ _)
  have hHfIdentity := hDisjointUnionBound f' hf' (Nat.le_add_left _ _)
  have hRLeA : ∀ i, E.NeZeroSubmoduleCondition m (E.disjointUnionImpl f + E.disjointUnionImpl f') (E.Z ^ k₁)⁻¹ (a i) := fun i =>
    h₃ E (epInProof_3 c₃ (by omega)) m _ (a i) (E.idealInclusion f) hm1 realInProof_34 hmn (hFa i).2.2.2.1 (IsGaloisNeZeroTheory_2.subringIdealInclusion E hf) coeffInProof_52 (hac i)
      (NeZeroSubmoduleCondition.mono le_rfl le_rfl (hinv _ _ hk3) hSubalgebraEndMembership)
  have houseCoeff : ∀ i, E.NeZeroSubmoduleCondition m (E.disjointUnionImpl f + E.disjointUnionImpl f') (E.Z ^ k₁)⁻¹ (c i) := fun i =>
    h₃ E (epInProof_3 c₃ (by omega)) m _ (c i) (E.idealInclusion f') hm1 realInProof_34 hmn (hFc i).2.2.2.1 (IsGaloisNeZeroTheory_2.subringIdealInclusion E hf') coeffInProof_52
      (hcc i) (NeZeroSubmoduleCondition.mono le_rfl le_rfl (hinv _ _ hk3) hHfIdentity)
  have hOneLeSubalgebraEnd := NeZeroSubmoduleCondition.mono le_rfl le_rfl (hinv _ _ hk1Impl) hSubalgebraEndMembership
  have hMonoIdentity_46 := NeZeroSubmoduleCondition.mono le_rfl le_rfl (hinv _ _ hk1Impl) hHfIdentity
  have hHf_4 : ∀ i j, G i j = 0 ∨ G i j = 1 := by
    rcases hG with rfl | rfl <;> intro i j
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · unfold matrixInProof_183; split_ifs <;> simp
  have hDetEqMatrix : G.det = 1 := by
    rcases hG with rfl | rfl
    · exact Matrix.det_one
    · exact detEqOne_13 μ
  have hMatrixIdentity_235 : ∀ i j, (1 : Matrix (Option μ) (Option μ) ℤ) i j = 0 ∨ (1 : Matrix (Option μ) (Option μ) ℤ) i j = 1 :=
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hMetricIdentity : ∀ i, eventProbability (fun ω => E.finrankBound (E.disjointUnionImpl f + E.disjointUnionImpl f') (W i) ω ≠
      E.submoduleExpIdentity_6 1 (E.disjointUnionImpl f + E.disjointUnionImpl f') W i ω) ≤ E.sc.τ / 16 := by
    intro i
    have h1 : ∀ ω, E.submoduleExpIdentity_6 1 (E.disjointUnionImpl f + E.disjointUnionImpl f') W i ω = E.finrankBound (E.disjointUnionImpl f + E.disjointUnionImpl f') (W i) ω := by
      intro ω
      simp [submoduleExpIdentity_6, Matrix.one_apply]
    simp only [h1, ne_eq, not_true_eq_false]
    simp only [eventProbability, Set.setOf_false, measureReal_empty]
    exact div_nonneg E.sc.valuePos_2.le (by norm_num)
  have s1 := h₁ E (epInProof_3 c₁ (by omega)) m (E.disjointUnionImpl f + E.disjointUnionImpl f') a c (E.idealInclusion f) G q q' q' X W W hcard coeffInProof_52 hHf_4
    hDetEqMatrix hFa (fun i => hIdealInclusionIdentity_14 f hf (q i) (hFa i).2.2.2.2) hFc hFc hac hRLeA hOneLeSubalgebraEnd houseCoeff hSqImpl hcardHf hcardHf hX hW hW hres hres
  have s2 := h₂ E (epInProof_3 c₂ (by omega)) m (E.disjointUnionImpl f + E.disjointUnionImpl f') (E.idealInclusion f) G q q' X W hG hcard coeffInProof_52
    (fun i => hIdealInclusionIdentity_14 f hf (q i) (hFa i).2.2.2.2) (fun i => hIdealInclusionIdentity_14 f hf (q' i) (hFc i).2.2.2.2)
    (NeZeroSubmoduleCondition.mono le_rfl le_rfl (hinv _ _ hk2Impl) hSubalgebraEndMembership) hSqImpl hcardHf hX hW hres
  have hPowEqLeSelfPow_6 := h₆ E (epInProof_3 c₆ (by omega)) m c q' W hcard hFc
    (fun i => (iffCardSubmoduleIndep.mp (show IsUniformLocal (fun o i => W i o) from hW)).1 i)
  have hnCImpl : radius (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S)]
    exact hPowEqLeSelfPow_6
  have e2 : E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (k + 1) + (κ + 1) by omega, pow_add E.Z (k + 1) (κ + 1), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hZ0.ne'), mul_one]
  have hmid : radius (E.S.polynomialIdentity (E.spanUniv c q' W)) *
      dist (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q' W)) ≤
        (E.Z ^ (k + 1))⁻¹ := by
    rw [← e2]
    exact mul_le_mul hnCImpl (by rw [dist_comm]; exact s2) dist_nonneg (by positivity)
  have s2' := ArithmeticProofFramework.RadialMetricAction.matrixLeDist (E.S.polynomialIdentity (E.spanUniv c q' W)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q X))
    (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q' W))
  have s3Impl := h₁ E (epInProof_3 c₁ (by omega)) m (E.disjointUnionImpl f + E.disjointUnionImpl f') c (fun _ => E.idealInclusion f) (E.idealInclusion f') 1 q' q' q' W W W
    hcard coeffInProof_52 hMatrixIdentity_235 Matrix.det_one hFc (fun i => hIdealInclusionIdentity_14 f' hf' (q' i) (hFc i).2.2.2.2)
    (fun i => hIdealInclusionIdentity_14 f hf (q' i) (hFc i).2.2.2.2) (fun i => hIdealInclusionIdentity_14 f hf (q' i) (hFc i).2.2.2.2) hcc houseCoeff hMonoIdentity_46
    (fun _ => hOneLeSubalgebraEnd) hcardHf hcardHf hcardHf hW hW hW hMetricIdentity hMetricIdentity
  have s4Impl := h₄ E (epInProof_3 c₄ (by omega)) m f f' q' W hcard hm1 realInProof_34 hmn hf hf' sumCondition_5 coeffInProof_52 (fun i => (hFc i).2.2.2.2)
    hcardHf hW
  have c1 := matrixIdentity (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q X)) (E.S.polynomialIdentity (E.spanUniv c q' W))
  have c2 := matrixIdentity (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f') q' W)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q' W))
  have hε : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hAlgebraicIndependentGt : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZ0]
      linarith [E.hZBound]
    calc 4 * (E.Z ^ (k + 1))⁻¹ = (4 * E.Z⁻¹) * (E.Z ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right hAlgebraicIndependentGt (by positivity)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
