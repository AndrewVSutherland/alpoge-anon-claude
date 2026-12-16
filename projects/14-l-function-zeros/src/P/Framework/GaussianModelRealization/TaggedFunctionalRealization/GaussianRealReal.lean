module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ZMemRange
public import P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MeasureIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def expMax (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussianRealReal_2 (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace TagMatrixIccData
variable {r : CardMonoCondition E E} (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r)
include h

theorem relEqENNReal_18 (e : E) (b : ℝ) :
    ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianRealReal_2 ‖e‖ b) := by
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.leSupRightInProof h ρ
  rw [← IciInnerProductSpaceTheory.eNNRealEqRel h ρ, ← IciInnerProductSpaceTheory.realIdentity_3 h W,
    IciInnerProductSpaceTheory.gaussianRealIdentity_4 h W, gaussianRealReal_2, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem relEqENNReal_21 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.zMemRange ξ a ⟨0, 0⟩ ⊓ ρ.zMemRange η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTail p q s a b) := by
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.leSupRightInProof h ρ
  have hξ := IciInnerProductSpaceTheory.leSupRightLe ρ ξ a ⟨0, 0⟩
  have hη := IciInnerProductSpaceTheory.leSupRightLe ρ η b ⟨0, 0⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨IciInnerProductSpaceTheory.relDistinct_5 h ρ ξ a 0,
    IciInnerProductSpaceTheory.relDistinct_5 h ρ η b 0⟩) (IciInnerProductSpaceTheory.relIdentity_5 hξ hη ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hfin, ← IciInnerProductSpaceTheory.readEqRel W (le_inf hξ hη)
    (inf_le_left.trans (IciInnerProductSpaceTheory.leRflLe ρ ξ a 0)),
    ← IciInnerProductSpaceTheory.stepEqRead_2 h W, ← L2Filtration.jointRankMeasure_Ici_prod_Ici,
    IciInnerProductSpaceTheory.measureIdentity_22 h W ξ η hp hq hs,
    measureInProof_5, bivariateGaussianTail, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem matrixEqMul_13 (ξ : E) (β β' : ℝ) :
    r.matrixInProof_112 (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) =
      expMax ‖ξ‖ β β' := by
  obtain ⟨ρ'⟩ := PreorderMatrixColTagData.hcolsMatrix r
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.leSupRightInProof h ρ'
  have key := ρ'.relEqENNReal_7 (fun o : Bool => if o then (⟨ξ, β⟩ : Tag E) else ⟨0, β'⟩)
    (fun _ : Unit => (⟨0, 0⟩ : Tag E))
  simp only [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, Fintype.univ_bool, univ_unique, sup_insert, sup_singleton,
    inf_singleton, Function.comp_apply, ite_true, Bool.false_eq_true, ite_false,
    IciInnerProductSpaceTheory.relEqENNReal_19 h W, IciInnerProductSpaceTheory.gaussianRealIdentity_4 h W] at key
  rw [lintegral_map (by fun_prop) (by fun_prop)] at key
  rw [expMax, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), key, ENNReal.toReal_ofReal (by unfold PreorderMatrixColTagData.matrixInProof_112; positivity)]

theorem matrixEqMul_16 (ζ : E) (β β' : ℝ) :
    r.matrixInProof_112 (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) =
      expMax ‖ζ‖ β β' := by
  rw [← h.matrixGeneralLinearGroup.matrixEqMul_13 ζ β β', PreorderMatrixColTagData.matrixInProof_112, PreorderMatrixColTagData.matrixInProof_112]
  erw [PreorderMatrixColTagData.tagIdentity]
  congr 2 <;> funext o <;> first | rfl | (cases o <;> simp [Tag.existsCharZeroIsAlgClosed])

end TagMatrixIccData
end ArithmeticProofFramework.FlatRealization
