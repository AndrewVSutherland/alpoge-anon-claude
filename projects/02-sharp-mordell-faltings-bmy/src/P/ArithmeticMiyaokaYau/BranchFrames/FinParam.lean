import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem addIdentityFiniteIUnion (cl : CardInjectiveSupportMonomialPrimes) (or : FiniteDimensionalSubalgebraCondition) {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]
    {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : AnalyticOnNhdSubfieldCondition X b) (L : ℕ) : (normLePow X b L).Finite := by
  obtain ⟨-, -, -, h, -⟩ := or k K X s b hb
  refine (Set.finite_iUnion fun t : Fin s × Fin s × Fin (L + 1) => h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).subset ?_
  rintro y ⟨h1, -, i, j, l, hl, h2⟩
  exact Set.mem_iUnion.mpr ⟨(i, j, ⟨l, by omega⟩), h2 ▸ cl.ratFunc_2 k K y _ h1⟩

theorem finParam : PointsRegularCondition := by
  intro cl or k K _ _ _ _ X s b hb L
  obtain ⟨M, Q, -, hQ⟩ := (addIdentityFiniteIUnion cl or hb L).fin_param
  exact ⟨M, Q, hQ⟩

end Arithmetic.Parshin.DataImpl
