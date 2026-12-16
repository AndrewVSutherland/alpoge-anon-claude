import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem lieIff_4 {n : ℕ} (L : LieLattice n) {R : Type} [Field R] (U : Submodule R (MatrixMvPolynomialCondition n R)) :
    ∃ N : Submodule R (MatrixMvPolynomialCondition n R), Lie.Sub L N ∧ ∀ z, z ∈ N ↔ ∀ x ∈ U, ad L R z *ᵥ x ∈ U :=
  ⟨⟨⟨⟨{z | ∀ x ∈ U, ad L R z *ᵥ x ∈ U}, fun a b x c => by
      rw [addIdentity_2, add_mulVec]; exact add_mem (a x c) (b x c)⟩, fun x c => by
      rw [valueEqZero, zero_mulVec]; exact zero_mem _⟩, fun t z a x c => by
      rw [matrixMapSmulEq, smul_mulVec]; exact U.smul_mem t (a x c)⟩, fun z a w b x c =>
    (congrArg (· ∈ U) (eq_sub_of_add_eq (arithmeticEqMvPolynomial z w x).symm)).mpr (sub_mem (a _ (b x c)) (b _ (a x c))), fun _ => Iff.rfl⟩

theorem subAddCancelAddMem (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (addBound_3 : F.LieSubmoduleCondition) : F.LieSubmoduleSubmoduleCondition_3 := by
  refine fun D U y => ⟨fun h => ⟨fun x a => ⟨a.1, h.2.1, sub_add_cancel x y ▸ add_mem a.2 h.2.2⟩, Nat.div_le_div_right
    (Submodule.finrank_mono (inf_le_inf_right _ (submoduleIff_2.2 (sInf_le h.2)))), fun x a _ => ⟨a.1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, b1Impl, b2Impl⟩ := coordImpl hc co h.1 a.1
    obtain ⟨N, submoduleMatrix, N2⟩ := lieIff_4 D.L (submoduleInProof_2 U)
    have s := lieSub_2 h.2.1 y h.2.2
    have k := s _ ((N2 b).1 ((b2Impl N submoduleMatrix (submoduleMatrix y ((N2 y).2 s))).1 (sub_mem ((N2 x).2 (wMembership a.2.2)) ((N2 y).2 s))) y h.2.2)
    rw [Lie.colIdentity, mulVecDotProductEq b, mulVec_neg, mulVecLinApplyMulVecMulVecEq h.1 b1Impl, neg_neg] at k
    exact (b2Impl _ (lieSub_2 h.2.1) s).2 k
  obtain ⟨N, submoduleMatrix, N2⟩ := lieIff_4 D.L U
  have M := subDep_2 h.1
  have m : D.subDep y ≤ N := sInf_le ⟨submoduleMatrix, toRMemSubmodule.2 fun φ => (N2 _).2 fun x a => matrixIdentityMapNegEq φ y x ▸ toRMemSubmodule.1 (h.2.2 x a) φ⟩
  have A : D.IntegralIdentityLogCondition (U ⊔ D.subDep y) y := ⟨h.1, fun x a z b => by
    obtain ⟨x, x1, x', x2Impl, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨z, z1Impl, z', z2Impl, rfl⟩ := Submodule.mem_sup.1 b
    rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, ← add_assoc, mulVecDotProductEq x z']
    exact Submodule.add_mem_sup (add_mem (add_mem (h.2.1 x x1 z z1Impl) (neg_mem ((N2 _).1 (m z2Impl) x x1)))
      ((N2 _).1 (m x2Impl) z z1Impl)) (M.2.1 x' x2Impl z' z2Impl), submoduleIff_2.2 le_sup_right M.2.2⟩
  have I := submoduleIdentityMulVecLinApply h (submoduleSpanInduction M)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (submoduleInProof_2 U ⊓ D.pp y) (submoduleInProof_2 (D.subDep y) ⊓ D.pp y)
  rw [← inf_inf_distrib_right, ← submoduleIdentity_4, le_antisymm (sup_le (inf_le_inf_right (D.pp y) (submoduleIff_2.2 (le_sup_left (b := D.subDep y))))
    (inf_le_inf_right _ (submoduleIff_2.2 le_sup_right))) fun w a => ?_, finrankEqMinpolyIdentity (submoduleSpanInduction A), finrankEqMinpolyIdentity I,
    finrankEqMinpolyIdentity h, finrankEqMinpolyIdentity (submoduleSpanInduction M), ← (addBound_3 D _ y I).2.2.2.2.2.2.1, Dt.slice, integralBoundIdentity, inf_inf_distrib_right] at e
  · exact ⟨A, by unfold Dt.sd Dt.slice; omega⟩
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (submoduleIdentity_9.le a.1)
  rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq h.1 a.2, mulVec_add, mulVec_add]
  exact Submodule.add_mem_sup ⟨wMembership h.2.2 _ (wMembership h.2.2 u u1), _, rfl⟩
    ⟨wMembership (submoduleSpanInduction M).2.2 _ (wMembership (submoduleSpanInduction M).2.2 v v1), _, rfl⟩

end PureShimura.L
