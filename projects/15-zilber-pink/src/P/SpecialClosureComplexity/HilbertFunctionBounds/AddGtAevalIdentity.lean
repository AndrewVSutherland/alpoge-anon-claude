import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.SpecialClosureComplexity.HilbertFunctionBounds.CoeNnnormLeToNNRealIffCoeLe
import P.SpecialClosureComplexity.HilbertFunctionBounds.ConstantZeroNumberField
import P.SpecialClosureComplexity.HilbertFunctionBounds.NNeBall
import P.SpecialClosureComplexity.HilbertFunctionBounds.Nonnegative
import P.SpecialClosureComplexity.HilbertFunctionBounds.NaEvalMapAlgebraMap
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open SpecialClosureComplexity.expAevalIdentity

theorem oneLtCast : NontriviallyNormedFieldComplete := IciInfiniteApproximatesDerivOnNhdsTheory.nNeBall

theorem powGtAddGt : MatrixConditionSubringCondition := fun d J => CNeZeroMemConsTheory.existsMvPowerSeriesMvPolynomial (fun _ _ _ subfieldInProof_4 z h => ⟨_, Polynomial.leadingCoeff_ne_zero.2 subfieldInProof_4,
  cardLeSup subfieldInProof_4 z h _ (.inl rfl), cardLeSup subfieldInProof_4 z h _ (.inr rfl)⟩) d J fun _ => cardBound_8 le_rfl

theorem addGtAevalIdentity : FiniteDimensionalNumberField_2 := fun n => by
  obtain ⟨c, h⟩ := constantZeroNumberField n
  refine ⟨n * n + n + 4 + (2 * c + 3), fun k X b fd hX hb => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := h k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, existsNumberFieldFinrank, tendstoGtAtTop, r1, r2, addBound⟩ := LieSubtypeCondition.subStrictBound (fun L _ _ => existsCountableFinBasis) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, existsNumberFieldFinrank, tendstoGtAtTop, r1, r2, fun p v => addBound p v.ν v.σ v.sumLeMul v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩
end PureShimura.PowerSeriesExpansions
