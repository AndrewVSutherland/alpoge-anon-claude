module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExistsLocalResolutionDataArtin
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.MLeNRLeTheory.NegLeTEqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem divPosMulPosLt {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hq : 0 < (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.fderivIdentityLtPow; omega) hm
  show F.i < F.i + (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem localResolutionDataLeMatrix (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, ∀ j : Fin F.M,
      radius (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) ^ 2 - (E.Z ^ k)⁻¹ ≤
        conePairing (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) := by
  intro k
  obtain ⟨c₁, hc₁⟩ := IsGaloisMeasureTheoryTheory.existsLocalResolutionDataArtin (L := L)
  refine ⟨c₁ + k + 6, ?_⟩
  intro E hE F j
  classical
  have hcR : c₁ + k + 6 ≤ E.matrixInProof_11 := hE.1
  have hZc : E.Z ^ (c₁ + k + 6) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.hOneLeM
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ArtinLSeries.IntegralIdentityLogCondition E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXs : IsUniformLocal (fun ω k' => F.elimInProof_4 k' ω) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := F.X) (E' := fun ω k' => F.elimInProof_4 k' ω) F.valuationIdentity_2
  have hEvalAddMonoidHomIdentity : IsUniformLocal (F.elimInProof_4 j) := ((iffCardSubmoduleIndep (E := F.elimInProof_4)).mp hXs).1 j
  have powDvdIdeal : ∀ a : MeasurableBddAboveCarrier L, MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a → ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, h⟩
  set a' : MeasurableBddAboveCarrier L := E.idealInclusion (artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r) with ha'
  have hBoxConditionGtAlgebraMap : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a' := IsGaloisNeZeroTheory_2.subringIdealInclusion E fun τ' j' => by
    simp only [artinLSeriesLocalResolutionData]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  have hsum : F.s = F.y + a' := by
    have hV := divPosMulPosLt F
    funext τ' k' μ
    simp only [NeZeroSubmoduleExpIdentityMLeNData.s, NeZeroSubmoduleExpIdentityMLeNData.y, ha', LocalResolutionData.idealInclusion, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [artinLSeriesLocalResolutionData]
    split_ifs <;> simp_all <;> omega
  have submoduleMatrix_214 := powDvdIdeal _ (IsGaloisMeasureTheoryTheory.subringInProof_81 F)
  have hEqInProof_37 := powDvdIdeal _ hBoxConditionGtAlgebraMap
  have hTs : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (F.y + a') := hsum ▸ powDvdIdeal _ (IsGaloisMeasureTheoryTheory.subringInProof_113 F)
  set u := E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j) with hu
  set v := E.ℛ.fractionRingAlgebraMap a' F.q₁ (F.elimInProof_4 j) with hvImpl
  set s' := E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j) with hs'
  have hd : dist (u ⊞₂ v) s' ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm, hs', hsum]
    exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_4 E.ℛ (by omega) submoduleMatrix_214 hEqInProof_37 hTs hq₁ hEvalAddMonoidHomIdentity
  have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ conePairing u v :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ (by omega) submoduleMatrix_214 hEqInProof_37 hq₁ hq₁ hEvalAddMonoidHomIdentity hEvalAddMonoidHomIdentity
  have prodMulDistribHprod := matrixBound u u v
  have hself := matrixEqPow u
  have hlip := matrixLeDist u (u ⊞₂ v) s'
  have hContDiffEqContDiffId : radius u ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeCard E.ℛ (by omega) (by omega) submoduleMatrix_214 hq₁ hEvalAddMonoidHomIdentity
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega : c₁ + k + 6 ≠ 0)).trans hZc
  have cardinalInProof_2 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.mBound
    have h1 : (Fintype.card E.w.D : ℝ) ≤ 5 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 5)).le
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le)
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
  have hn0Impl : 0 ≤ radius u := valueNonneg u
  have hnuImpl : radius u ≤ 1 + 2 * E.sc.T ^ 2 := by
    have h1 : radius u ^ 2 ≤ 2 * E.sc.T ^ 2 := hContDiffEqContDiffId.trans (by nlinarith [cardinalInProof_2, hZT])
    nlinarith
  have hA0Impl : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0 (sq_nonneg _)
  have hcoordEach_2 : E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have hPowEqPowAdd : 0 < E.Z ^ k := pow_pos (by linarith) k
    rw [inv_eq_one_div, le_div_iff₀ hPowEqPowAdd]
    have h1 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT k
    have h2 : 2 + 2 * E.sc.T ^ 2 ≤ 4 * E.sc.T ^ 2 := by nlinarith
    have h3 : 4 * E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.matrixInProof_11 := by
      calc 4 * E.sc.T ^ (k + 4) ≤ E.sc.T * E.sc.T ^ (k + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = E.sc.T ^ (k + 5) := by ring
        _ ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : E.sc.e * E.sc.T ^ E.matrixInProof_11 ≤ 1 := by
      rw [← le_div_iff₀ (pow_pos (by linarith) _), one_div]
      exact he
    calc E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) * E.Z ^ k
        ≤ E.sc.e * E.sc.T ^ 2 * (4 * E.sc.T ^ 2) * E.sc.T ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hA0Impl) h1 hPowEqPowAdd.le (mul_nonneg hA0Impl (by positivity))
      _ = E.sc.e * (4 * E.sc.T ^ (k + 4)) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixInProof_11 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := h4
  have hprodImpl : radius u * dist (u ⊞₂ v) s' ≤ (1 + 2 * E.sc.T ^ 2) * (E.sc.e * E.sc.T ^ 2) :=
    mul_le_mul hnuImpl hd dist_nonneg (by positivity)
  linarith

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.MLeNRLeTheory.NegLeTEqTheory

end
