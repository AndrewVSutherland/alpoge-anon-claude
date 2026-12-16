import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.EraseInductionSumDisjSum
import P.TranscendenceValuations.TrdegIntermediateFields.Shift

set_option autoImplicit false
noncomputable section
namespace UniformBounds.InjectiveOfLinearIndependentIsTheory
open IntermediateField GT Set

lemma residualByPow (hS : GeneralTypeIsAlgebraicCondition) {F F' W W' : Type} [Field F] [CharZero F] [Field F'] [Field W] [Field W'] [Algebra F W] [Algebra F' W']
    (s : F →+* F') (β : W →+* W') (h : ∀ c, β (algebraMap F W c) = algebraMap F' W' (s c)) (hW : GeneralType F W)
    (hg : adjoin F' (range β) = ⊤) : GeneralType F' W' := by
  let _ := s.toAlgebra
  let _ : Algebra F W' := ((algebraMap F' W').comp s).toAlgebra
  have : IsScalarTower F F' W' := .of_algebraMap_eq fun _ => rfl
  let j : W →ₐ[F] W' := ⟨β, h⟩
  exact hS F F' W' W j hW (intermediateFieldInProof_20 j hg hW.1) (isAlgebraicAdjoin_5 _ hg)

theorem overSpec (hT : UniformBounds.MatrixLogAddSubgroupCondition) (hC : UniformBounds.IntermediateFieldGeneralType) (hS : UniformBounds.GeneralTypeIsAlgebraicCondition) (hD : UniformBounds.SubringContainsSpecialLinear_2) : UniformBounds.FiniteDimensionalFinrankCondition := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ hfg hG hF W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨-, hl, he⟩ := hT.1 k F L K j hfg hG hF
  have hf : ∀ C : IntermediateField k K, C.FG := fun C => GT.PolynomialAevalOfTranscendentalTheory.essFiniteTypeIffIntermediateField le_top hfg
  obtain ⟨C, ι, _, α, hα, h1, h2⟩ := sMemEval j hF.1 (fun s => he F L j s hF) hf W
  have h3 : GeneralType F (⨆ i, adjoin F (α i '' W) :) := hC F L ι (fun i => adjoin F (α i '' W)) fun i => by
    obtain ⟨s, hs⟩ := hα i
    obtain ⟨β, h4, h5⟩ := adjoinEqTop_13 (α i) W
    exact residualByPow hS s β (fun c => Subtype.ext ((h4 _).trans (hs c))) hW h5
  rw [h1] at h3
  obtain ⟨j', h4⟩ := adjoinEqTrdeg j hl C
  exact ⟨C, hD k F _ C j' (intermediateFieldInProof_34 C (hf C)) h4 h3, h2⟩

end UniformBounds.InjectiveOfLinearIndependentIsTheory
