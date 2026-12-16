import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem arithmeticInProof_12 : AbcStatementRelativeInequalityAt_2 := by
  intro tendstoGtCoeff sp en addBound_2 inrLeValuation K _ _ _ X s g L b hb hL
  refine ⟨fun hg h2 => (submoduleEqLinearMap sp X hg h2).1, fun f hf => ?_⟩
  obtain ⟨M, Q, hQ⟩ := en AlgebraicClosureCarrier K X s b hb L
  obtain ⟨S, T, -, -, hS, hT, h⟩ := (tendstoGtCoeff.trop AlgebraicClosureCarrier ⊤).neg _ ((tendstoGtCoeff.trop AlgebraicClosureCarrier ⊤).log _
    (tendstoGtCoeff.mat AlgebraicClosureCarrier (Fin M) ⊤ _ (fun τ => (valuationBound_9 Q f).map τ.φ) _ (fun i j => (tendstoGtCoeff.alg AlgebraicClosureCarrier ⊤).atom _ trivial)
      ((addBound_2 AlgebraicClosureCarrier ⊤).1 s M 1 b (fun j => (Q j).val X.x) (fun _ => trivial) fun _ => trivial)).1)
  obtain ⟨_, h1⟩ := (tendstoGtCoeff.totals Unit (pure ()) AlgebraicClosureCarrier (fun _ => RingHom.id AlgebraicClosureCarrier) Empty Empty.elim
    (FilterNatCastData.ofForallMapAddGt _ (B := fun _ => AlgebraicClosureCarrier) fun _ => RingHom.id AlgebraicClosureCarrier)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) S T hS hT _ h).exists
  refine ⟨S ∪ T, mvPowerSeriesDvdDiagonal (RingHom.id AlgebraicClosureCarrier) S - mvPowerSeriesDvdDiagonal (RingHom.id AlgebraicClosureCarrier) T, hf, fun E _ _ _ T' hZImpl => ?_⟩
  simp only [inrLeValuation AlgebraicClosureCarrier K X s b hb L 1 M Q g f one_pos hL hQ (BijectiveOfRealCondition.zModIff hf)]
  exact h1 E T' hZImpl

end Arithmetic.Parshin.DataImpl
