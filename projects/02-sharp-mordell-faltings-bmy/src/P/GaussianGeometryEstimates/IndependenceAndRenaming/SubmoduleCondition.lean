import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticCondition
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterCondition.filterInProof.FilterPrimesPrimesCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.UnivFilterCondition

theorem existsDisjointRenaming_2 (hV : SubmoduleConditionZSubmodule) : NeZeroSubmoduleCondition_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithmeticVar, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointInProof_23 distInProof_12
  obtain ⟨⟨J, hJImpl⟩, -⟩ := distInProof_12.1
  obtain ⟨g, K, hK, hex⟩ := ResidueGeometry.existsDisjoint (J \ I') (I ∪ I')
  have hAevalIdentity_4 := (ResidueGeometry.EquivPermCondition.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : submoduleInProof_21 g V = V := funext fun α => ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithmeticVar q V E₀ p distInProof_12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  refine ⟨fun α => moveVar g (E₀ α), submoduleZMod_124, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJImpl
  have hJdImpl : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hMemInterIdentity := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hMemInterIdentity
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hMemInterIdentity))
  have hDepPos_3 : DependsOn (fun ω α => moveVar g (E₀ α) ω) (((J ∩ I' ∪ K : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) :=
    ResidueGeometry.EquivPermCondition.dependsOnInProof_4 hex hJdImpl hJ'
  refine ResidueGeometry.indepInProof hDepPos_3 (ResidueGeometry.ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize I) ?_
  rw [Finset.disjoint_left] at hK disjointInProof_23 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact disjointInProof_23 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem leRflZMod_2 (hW : MaxConditionCardConditionCondition) : SubmoduleSubgroupEquivCondition_7 := by
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine primesCondition_5 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => moveVar g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : moveVar (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc moveVar (g * h * g⁻¹) (fun ω α => E α ω) = moveVar g (moveVar h (moveVar g⁻¹ (fun ω α => E α ω))) := rfl
        _ = moveVar g (moveVar g⁻¹ (fun ω α => E α ω)) := congrArg (moveVar g) hh
        _ = moveVar (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y := ArithmeticGaussianGeometry.resIdentity_5 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem submoduleCondition_9 (hW : MaxConditionCardConditionCondition) : SubmoduleCondition_24 := by
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesCondition_5 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem submoduleCondition_23 : SubmoduleConditionCondition_23 := fun hV _ => existsDisjointRenaming_2 hV
theorem submoduleCondition_21 : SubmoduleConditionCondition_21 := fun _ hW => leRflZMod_2 hW
theorem submoduleCondition_19 : SubmoduleConditionCondition_27 := fun _ hW => submoduleCondition_9 hW

end Arithmetic.E.UnivFilterCondition.filterInProof.FilterPrimesPrimesCondition
