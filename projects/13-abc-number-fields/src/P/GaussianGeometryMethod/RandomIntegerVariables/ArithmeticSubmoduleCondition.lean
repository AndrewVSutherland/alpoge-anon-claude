import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule

open MeasureTheory
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

theorem submoduleCondition_36 : SubmoduleCondition_55 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem keyMemComplSingletonIff_2 (haddImpl : SubmoduleDependsOnCondition_2) : SubmoduleExpCondition_3 := by
  intro σ _ _ Z z π h α γ hNeInProof χ
  have key := haddImpl Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNeInProof.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hvImpl => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvImpl γ) (abs_nonneg _))
  have e1 : submoduleInProof_42 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [submoduleInProof_42]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem arithmeticInProof_260 : SubgroupEquivSubmoduleCondition_2 := by
  intro σ g g' Z
  rfl

theorem arithmeticSubmoduleCondition (h1 : SubmoduleCondition_46) (h2 : SubmoduleSizedCondition_3) (h3 : SubmoduleSubgroupEquivCondition_9) (h4 : SubmoduleLocCondition_6) (h5 : SubmoduleCondition_30)
    (h6Impl : SubmoduleSizedCondition_2)
    (h7 : SubmoduleDependsOnCondition_2) (h8Impl : SubmoduleDisjointCondition) (h9Impl : SubmoduleDisjointCondition_2) (h10Impl : SubmoduleSubgroupEquivCondition_8) (h11Impl : SubmoduleDependsOnCondition_4)
    (h12 : SubmoduleLocCondition_5)
    (h13 : SubmoduleSizedCondition) (depCondition_6 : SubmoduleExpCondition) (depInProof_131 : NeZeroSubmoduleCondition_6) (expInProof_148 : NeZeroSubmoduleCondition_12) (depInProof_132 : NeZeroSubmoduleCondition_4)
    (memComplSingletonIff_4 : NeZeroSubmoduleCondition_7)
    (memComplSingletonIff_6 : NeZeroSubmoduleCondition_8) (memComplSingletonIff : NeZeroSubmoduleCondition_5) (h21 : NeZeroSubmoduleCondition_10) (memComplSingletonIff_2 : NeZeroSubmoduleCondition_9) (h23 : SubmoduleCondition_29) (zModCastHom_3 : ZSubmoduleCondition)
    (memComplSingletonIff_5 : NeZeroSubmoduleCondition_2)
    (memComplSingletonIff_7 : NeZeroSubmoduleCondition_11) (memComplSingletonIff_3 : SubmoduleSubgroupEquivCondition_5) : SubmoduleConditionZSubmodule :=
  ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, arithmeticInProof_260, h11Impl, h12, h13, depCondition_6, depInProof_131, expInProof_148, depInProof_132, memComplSingletonIff_4,
      memComplSingletonIff_6, memComplSingletonIff, h21, memComplSingletonIff_2, h23, zModCastHom_3,
    memComplSingletonIff_5, memComplSingletonIff_7, submoduleCondition_36, keyMemComplSingletonIff_2 h7, memComplSingletonIff_3⟩

end Arithmetic.E
