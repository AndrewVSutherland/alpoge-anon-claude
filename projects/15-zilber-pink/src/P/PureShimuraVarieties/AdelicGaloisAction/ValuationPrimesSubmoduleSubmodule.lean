import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem valuationPrimesSubmoduleSubmodule (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) : F.LieValuationPrimesCondition := by
  intro D
  have A : ∀ U y, D.SubSubmoduleCondition U y → ∃ U₀ ≤ U, D.valuationPrimes U₀ y ∧ D.submoduleSubmodule U₀ y = D.submoduleSubmodule U y := fun U y h => by
    obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 V ∧ ∀ U', D.Sub U' → submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 U' → V ≤ U' :=
      ⟨sInf {U' | D.Sub U' ∧ submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 U'}, subSInf fun _ => And.left, fun x a => submoduleIff_9.2 fun _ b => b.2 a,
        fun U' a b => sInf_le ⟨a, b⟩⟩
    have h4 := h3 U h.2.1 inf_le_left
    have h5 : D.SubSubmoduleCondition V y := ⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩
    refine ⟨V, h4, ⟨h5, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩,
      Set.Subset.antisymm (fun x a => ⟨a.1, submoduleIff_2.2 h4 a.2⟩) fun x a => ⟨a.1, ?_⟩⟩
    obtain ⟨b, b1Impl, b2Impl⟩ := coordImpl hc co h.1 a.1
    exact (b2Impl _ (lieSub_2 h1) (wMembership h5.2.2)).2 (h2 ⟨(b2Impl _ (lieSub_2 h.2.1) (wMembership h.2.2)).1 a.2, b1Impl⟩)
  refine fun U y => ⟨A U y, fun t => ?_⟩
  have C : ∀ U' y', D.SubSubmoduleCondition U' y' → D.submoduleSubmodule U y ⊆ D.submoduleSubmodule U' y' → U ≤ U' := fun U' y' h s => by
    have m := s ⟨t.1.1, (sub_self y).symm ▸ zero_mem _⟩
    have N := submoduleIdentityMulVecLinApply t.1 ((dimInProof_3 D U' y' h).1 y m).1
    have k := ((dimInProof_3 D U y t.1).2.1 _ N fun x a => ⟨a.1, submoduleIdentity_4.ge ⟨a.2, sub_sub_sub_cancel_right x y y' ▸
      sub_mem (s a).2 m.2⟩⟩).1
    exact t.2 U' h.2.1 ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 inf_le_left)) (by
      rw [finrankEqMinpolyIdentity t.1, finrankEqMinpolyIdentity N]; omega)).ge.trans (inf_le_left.trans (submoduleIff_2.2 inf_le_right)))
  have d : D.aevalEqPolynomial U ≤ U := Submodule.span_le.2 fun z ⟨x, a, x', b, e⟩ => e ▸ t.1.2.1 x a x' b
  refine ⟨fun x a => ?_, d.antisymm (t.2 _ (fun x a z b => Submodule.subset_span ⟨x, d a, z, d b, rfl⟩) fun w a => ?_), C⟩
  · obtain ⟨V, h1, h2, h3⟩ := A U x ((dimInProof_3 D U y t.1).1 x a).1
    exact h1.antisymm (C V x h2.1 fun z b => h3.ge ⟨b.1, sub_sub_sub_cancel_right z x y ▸ sub_mem b.2 a.2⟩) ▸ h2
  · obtain ⟨c, c1, c2⟩ := (addBound_3 D U y t.1).2.2.1
    have v := wMembership t.1.2.2 w a.1
    have e := submoduleIff_4.1 c2 _ v
    rw [mulVec_sub, sub_eq_zero, mulVecDotProductEq, mulVecLinApplyMulVecMulVecEq t.1.1 a.2, neg_neg] at e
    exact (congrArg (· ∈ submoduleInProof_2 (D.aevalEqPolynomial U)) e).mpr
      (submoduleMembership_3 (fun x a z b => by exact submoduleMembership (Submodule.subset_span ⟨x, a, z, b, rfl⟩)) _ v c c1)

end PureShimura.L
