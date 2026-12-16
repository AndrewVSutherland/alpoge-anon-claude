import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear2
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulFinTwoEtaFinTwoTheory
open Matrix PureShimura.L

theorem mvPolynomialIffMatrix (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (matrixInProof_26 : CoreConditionSpanInsertCondition) (S : EvenAevalIdentityValuationData) : TopPrimeCondition_2 S := by
  intro D σ y u U m a
  obtain ⟨u', w, -⟩ := (AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym (S.C D)) σ y y u m).1
  have o := submoduleSpanInduction a
  obtain ⟨V, l, t, e⟩ := (dimInProof_2 D U y).1 o
  have q : submoduleInProof_2 V ⊓ D.pp y = submoduleInProof_2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 l)) (by
    rw [finrankEqMinpolyIdentity o, finrankEqMinpolyIdentity t.1]; exact Nat.mul_le_mul_left 2 ((dimInProof_3 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : CoeffConstantZeroCondition D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ isAdicCompleteIdeal z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, b1Impl, b2Impl⟩ := subEqZero_6 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (wEqZero_2 t.1 _ (submoduleMembership a) (valueEqZero_60 k)) j)) z
    have c := sub_mem k (l b1Impl)
    exact Submodule.mem_sup.2 ⟨b, b1Impl, z - b, ⟨c, (h _).2 (wEqZero_2 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [vecMulTransposeDotProductMulVecEq, valueEqZero_60 b2Impl _ (wMembership t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (SupportMonomialCondition u) s s).mpr ((AdelicGaloisAction.k D u u' w _ _ (submoduleInProof_36 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => matrixInProof_26 D _ σ y u m a ((h _).1 k.2) N i p⟩).2

end PureShimura.MulFinTwoEtaFinTwoTheory
