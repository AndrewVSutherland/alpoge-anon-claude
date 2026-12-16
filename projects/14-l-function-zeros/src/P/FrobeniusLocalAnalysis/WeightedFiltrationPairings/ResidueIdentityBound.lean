module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ElimGt
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residueIdentityBound (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap F.y F.q (supportEqAlgebraMap F j)) (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q (supportEqAlgebraMap F j))) := by
  intro κ k
  refine ⟨0, ?_⟩
  intro E _ F _ j
  obtain ⟨g, hg⟩ := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.conj F.valuationIdentity_2 (elimGt_17 F j)
  have hSubmoduleSubfieldIdentity_2 : moveVar g F.X = supportEqAlgebraMap F j := congrArg (fun Z : MixedSampleSpace → _ => fun ω => (Z ω).1) hg
  have hX : IsUniformLocal F.X := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω k => F.elimInProof_4 k ω) F.valuationIdentity_2
  have hy : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.y :=
    ⟨F.hOneLeM, F.m_le_n, E.g, E.logBound, E.hMulLeB, IsGaloisNeZeroTheory_2.subringIdealInclusion (E := E) fun τ j' => by
      unfold artinLSeriesLocalResolutionData
      split_ifs
      exacts [F.valuationLeOne_2.trans F.r_le, Nat.zero_le _]⟩
  have hz : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.residueIdentity :=
    ⟨F.hOneLeM, F.m_le_n, E.g, E.logBound, E.hMulLeB,
      AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E
        (fun τ j' k' => AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E F.r (fun _ _ k'' => F.hMulBound k'') τ j' k')
        (fun τ j' k' => AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.addBound_53 E F.r (fun _ _ => F.antitoneInProof) τ j' k')
        (fun τ j' k' hk => AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.valueEqZero_107 E _ (le_trans F.r_le hk) τ j')⟩
  have eyImpl : E.ℛ.fractionRingAlgebraMap F.y F.q (supportEqAlgebraMap F j) = g • F.mLeN := by
    rw [← hSubmoduleSubfieldIdentity_2]
    exact ((E.ℛ.eqv hy F.adm) g F.X hX).symm
  have ez : E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q (supportEqAlgebraMap F j) = g • E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X := by
    rw [← hSubmoduleSubfieldIdentity_2]
    exact ((E.ℛ.eqv hz F.adm) g F.X hX).symm
  have hptImpl : ∀ u : E.w.W.M.F, E.mLeN_2 (g • u) = g • E.mLeN_2 u := by
    intro u
    unfold LocalResolutionData.mLeN_2
    rw [← smul_comm g E.A u]
    exact LamDenseIsDenseLamData.artinLSeriesEq (S := E.S) g _
  rw [eyImpl, ez, hptImpl, LamDenseIsDenseLamData.sumCongrEq (S := E.S)]
  have hZImpl : (0 : ℝ) ≤ E.Z ^ k := pow_nonneg (le_trans (by norm_num) E.hZBound) k
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.hValuePos.le (inv_nonneg.mpr hZImpl)
  linarith

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

end
