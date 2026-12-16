module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisMLeNTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem toNNRealCoeToNNRealLt (E : LocalResolutionData L) : (0 : ℝ) < E.A := by
  have hβ := E.g.hValuePos
  have hZImpl : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ hZImpl).le]
  exact mul_pos hβ hZImpl

theorem rLeMLeN (E : LocalResolutionData L) (F : E.NeZeroSubmoduleExpIdentityMLeNData) : E.MatrixPosCardBitsData F.m F.c F.q := by
  have hr := F.r_le
  refine ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold LocalResolutionData.logToNNReal
    split_ifs
    · exact zero_le_one
    · exact Real.toNNReal_le_one.2 ((div_le_one (toNNRealCoeToNNRealLt E)).2 (F.hMulBound k))
    · exact zero_le_one
  · intro τ j k
    unfold LocalResolutionData.logToNNReal
    split_ifs
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.antitoneInProof (Nat.le_succ k)) (toNNRealCoeToNNRealLt E).le)
      | (rename_i ha hb; exact absurd ⟨ha.1, ha.2.1, by omega⟩ hb)
  · intro τ j k hk
    unfold LocalResolutionData.logToNNReal
    split_ifs with h0 h1
    · rfl
    · exact absurd h1.2.2 (by omega)
    · rfl

theorem submoduleMatrixGtElim (E : LocalResolutionData L) (F : E.NeZeroSubmoduleExpIdentityMLeNData) (w : Fin F.M → ℝ≥0) (j : Fin F.M) (hw : w j = 0) :
    IsFixedByStabilizer (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω)) (F.CastCharZeroIntegerData w) := by
  obtain ⟨-, -, hBoundedDegreeIdentity, -⟩ := elimCoeffIdentity F
  have hc := rLeMLeN E F
  have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.c := ⟨hc.1, hc.2.1, E.g, E.logBound, E.hMulLeB, hc.2.2.2.1⟩
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.submoduleMatrixGtSpan E.w Finset.univ fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw, RadialMetricAction.valueEqZero_3]
    exact MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _
  · refine ShareDistSmulTheory.submoduleMatrix_7 ?_ (w i)
    refine (E.ℛ.fix (E.coeffIdentity F.X (F.elimInProof_4 i)) hT F.adm (hBoundedDegreeIdentity i)).mono ?_
    intro ω ω' h
    have h1 : F.X ω = F.X ω' := congrArg Prod.fst h
    have h3 : F.elimInProof_4 i ω = F.elimInProof_4 i ω' := congrFun (congrArg Prod.snd h) ⟨i, hij⟩
    exact congrArg₂ (fun (a : expIdentity E.w.D F.q) (b : expIdentity E.w.D F.q₁) j => a j + (((b j).val : ℕ) : ZMod F.q)) h1 h3

end ArtinLSeries.LocalResolutionData.IsGaloisMLeNTheory

end
