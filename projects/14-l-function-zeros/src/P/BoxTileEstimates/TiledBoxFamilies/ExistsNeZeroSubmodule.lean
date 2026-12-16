module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.LogBound2
public import P.BoxTileEstimates.TiledBoxFamilies.CardSubmodule
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem existsNeZeroSubmodule_4 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : MixedSampleSpace → Box N, IsUniformLocal Z →
        |radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ^ 2 - rangeIoi_4 sc.n st| ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cbImpl, hb⟩ := logBound_67 hS (c₁ + 2)
  refine ⟨max cbImpl (c₁ + 4), ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z hZImpl
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.valuePos
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have ht0Impl : 0 < t := by positivity
  have hee : sc.e * sc.T ^ 4 ≤ t := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ (c₁ + 4) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ (c₁ + 4))⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 = t := by rw [ht, pow_add]; field_simp
    calc sc.e * sc.T ^ 4 ≤ (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = t := h5
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hcardTImpl : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hBZ⟩ := isRatLeSqrt (Box Q) hZImpl.1
  have hP : IsUniformLocal (pairVariables B' Z) := indepIff.2 ⟨hB', hZImpl, hBZ⟩
  have hd := hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP
  set h := (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) with hh
  set cc := (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z with hcc
  set F := entropyFiltration w.A.toGaussianGeometry B' with hF
  have hV : IsUniformLocal (fun o => zMod_2 (B' o) (Z o)) :=
    FamilyOperations.comapGt boxGtZMod (pairVariables B' Z) hP
  have submoduleZMod_124 := BoxAbsSumLeSumAbsTheory.cardSubmodule_8 e J u _ hV
  have hcF : conePairing cc F = 0 := (matrixIdentity_19 hBZ.symm ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).fix Z hZImpl)).2
  have hc2Impl : radius (cc ⊞₂ F) ^ 2 = radius cc ^ 2 + radius F ^ 2 := by rw [powEqMatrix, hcF]; ring
  have hh2Impl : radius (h ⊞₂ F) ^ 2 = radius h ^ 2 + radius F ^ 2 + 2 * conePairing h F := powEqMatrix h F
  have hEvalIdentityEqIsLt : conePairing F (cc ⊞₂ F) = radius F ^ 2 := by
    have h1 := integrableOnEqIoi F (cc ⊞₂ F)
    have h2 : dist F (cc ⊞₂ F) = radius cc := by rw [boxMidIdentityEq]; exact distIdentity_4 F cc
    rw [h2, hc2Impl] at h1; linarith
  have hMatrixIdentity_188 : conePairing F (h ⊞₂ F) = radius F ^ 2 + conePairing h F := by
    have h1 := integrableOnEqIoi F (h ⊞₂ F)
    have h2 : dist F (h ⊞₂ F) = radius h := by rw [boxMidIdentityEq]; exact distIdentity_4 F h
    rw [h2, hh2Impl] at h1; linarith
  have hMap_2 : radius F ^ 2 ≤ sc.T ^ 2 := by
    rw [hF, radius_sq_entropyFiltration_eq_entropy hB'.1, IsUniformLocal.H hB', Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := by gcongr
      _ ≤ sc.T ^ 2 := by nlinarith
  have rEqZero : 0 ≤ radius F := valueNonneg F
  have hAlgebraMapEqAeval_2 : radius F ≤ sc.T := by nlinarith
  have transvectionInProof_6 : ∀ α, rangeIoi sc.n (st α) (st α) ≤ 5 * sc.T := by
    intro α
    obtain ⟨E, hE, -⟩ := isRatLeSqrt (ZMod (Q α)) hZImpl.1
    have h1 := (J α).rangeIoiLeMul w hE
    have h2 := (J α).filterLeB w hE
    have h3 : radius ((J α).Y E) ^ 2 ≤ 4 * sc.T := by
      have h5 := pow_le_pow_left₀ (valueNonneg _) h2 2
      rw [mul_pow, Real.sq_sqrt hT0Impl.le] at h5
      linarith
    have h4 : 100 * sc.e * sc.T ≤ sc.T := by
      have : sc.e * sc.T ^ 4 ≤ 1 := hee.trans (by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof))
      have hcoordEach_2 : 100 ≤ sc.T ^ 4 := le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num))
      have hmarkedImpl : 100 * sc.e ≤ 1 := by nlinarith
      nlinarith
    have := (abs_le.1 h1).1
    linarith
  have hS : rangeIoi_4 sc.n st ≤ 5 * sc.T ^ 2 := by
    unfold rangeIoi_4
    calc ∑ α, rangeIoi sc.n (st α) (st α) ≤ ∑ _α : σ, 5 * sc.T := Finset.sum_le_sum fun α _ => transvectionInProof_6 α
      _ = Fintype.card σ * (5 * sc.T) := by simp
      _ ≤ sc.T * (5 * sc.T) := by gcongr
      _ = 5 * sc.T ^ 2 := by ring
  have hE1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ t / 100 := by
    have h1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ sc.T * (100 * sc.e * sc.T) := by gcongr
    have h2 : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 ≤ 100 * t := by
      have : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
      rw [this]; linarith
    have h3 : 100 * 100 ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hT hT (by norm_num) (by linarith)
    have h0 : 0 ≤ sc.T * (100 * sc.e * sc.T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with ho
  have hOLePow : o * sc.T ^ 2 = t := by
    rw [ho, ht, pow_add]; field_simp
  have hONonneg_2 : 0 ≤ o := by positivity
  have hip : |conePairing h F| ≤ radius F * o := by
    have h1 := matrixLeDist_2 F (h ⊞₂ F) (cc ⊞₂ F)
    rw [hMatrixIdentity_188, hEvalIdentityEqIsLt] at h1
    have h2 : radius F * dist (h ⊞₂ F) (cc ⊞₂ F) ≤ radius F * o := mul_le_mul_of_nonneg_left hd rEqZero
    simp only [add_sub_cancel_left] at h1
    exact h1.trans h2
  have hab : |radius (h ⊞₂ F) - radius (cc ⊞₂ F)| ≤ o :=
    (abs_dist_sub_le (h ⊞₂ F) (cc ⊞₂ F) 0).trans hd
  have hy := abs_le.1 submoduleZMod_124
  have hAbsLeIdentity_7 := abs_le.1 hip
  have hb0Impl : 0 ≤ radius (h ⊞₂ F) := valueNonneg _
  have ha0 : 0 ≤ radius (cc ⊞₂ F) := valueNonneg _
  have hPrimrecSuccIdentity : o ≤ 1 := by rw [ho]; exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have coeffInProof_53 : radius (h ⊞₂ F) ≤ 3 * sc.T := by
    have ht1Impl : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    have hpo : radius F * o ≤ sc.T := by
      have := mul_le_mul hAlgebraMapEqAeval_2 hPrimrecSuccIdentity hONonneg_2 (by linarith)
      linarith
    have hTT : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have : radius (h ⊞₂ F) ^ 2 ≤ (3 * sc.T) ^ 2 := by
      rw [hh2Impl]
      have : (3 * sc.T) ^ 2 = 9 * sc.T ^ 2 := by ring
      rw [this]
      linarith [hy.2, hAbsLeIdentity_7.2]
    exact (sq_le_sq₀ hb0Impl (by positivity)).1 this
  have hAbsLeIdentity_6 := abs_le.1 hab
  have hsq : |radius (cc ⊞₂ F) ^ 2 - radius (h ⊞₂ F) ^ 2| ≤ o * (7 * sc.T) := by
    rw [show radius (cc ⊞₂ F) ^ 2 - radius (h ⊞₂ F) ^ 2 =
      (radius (cc ⊞₂ F) - radius (h ⊞₂ F)) * (radius (cc ⊞₂ F) + radius (h ⊞₂ F)) by ring, abs_mul]
    have h1 : |radius (cc ⊞₂ F) - radius (h ⊞₂ F)| ≤ o := by rw [abs_sub_comm]; exact hab
    have h2 : |radius (cc ⊞₂ F) + radius (h ⊞₂ F)| ≤ 7 * sc.T := by
      rw [abs_of_nonneg (by positivity)]; linarith [hAbsLeIdentity_6.2, coeffInProof_53, hPrimrecSuccIdentity]
    exact mul_le_mul h1 h2 (abs_nonneg _) hONonneg_2
  have hAbsLeIdentity_22 := abs_le.1 hsq
  have hkeyImpl : radius cc ^ 2 - rangeIoi_4 sc.n st =
      (radius (cc ⊞₂ F) ^ 2 - radius (h ⊞₂ F) ^ 2) + 2 * conePairing h F + (radius h ^ 2 - rangeIoi_4 sc.n st) := by
    rw [hc2Impl, hh2Impl]; ring
  have hLeDivIffIdentity : o * (9 * sc.T) ≤ t * 9 / 100 := by
    have h1 : o * sc.T * 100 ≤ o * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : o * sc.T * sc.T = t := by rw [← hOLePow]; ring
    have h3 : o * (9 * sc.T) = 9 * (o * sc.T) := by ring
    linarith
  have hpo : radius F * o ≤ sc.T * o := mul_le_mul_of_nonneg_right hAlgebraMapEqAeval_2 hONonneg_2
  rw [abs_le, hkeyImpl]
  constructor <;> linarith [hAbsLeIdentity_22.1, hAbsLeIdentity_22.2, hAbsLeIdentity_7.1, hAbsLeIdentity_7.2, hy.1, hy.2]

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory
