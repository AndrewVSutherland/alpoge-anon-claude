module

public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SpanSingletonEqRangeMapComapEqSelfTheory
open ArithmeticProofFramework.ResidueGeometry

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A')
  (B : α)
include c

theorem supAssocSupEqRightEq : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem supCommSupInfAssocOfLeEq : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, inf_comm A', c.inf_eq_bot,
    inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : subringInProof_5 p m} {a : ℕ}

theorem iEqSpan {n : ℕ} (I : Ideal (ZMod (p ^ n))) :
    ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  let f := Int.castRingHom (ZMod (p ^ n))
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (I.comap f)
  have h0 : f ((p : ℤ) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hmem : (p : ℤ) ^ n ∈ I.comap f := Ideal.mem_comap.2 (by rw [h0]; exact I.zero_mem)
  rw [hd, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hmem)
  refine ⟨i, hi, ?_⟩
  rw [← Ideal.map_comap_of_surjective f ZMod.intCast_surjective I, hd, Ideal.submodule_span_eq,
    Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs d), e, Ideal.map_span,
    Set.image_singleton]
  simp [f]

theorem nIdentity_15 {v : VectorModPow p m} (h : N ≤ aevalIdentity_2 v) : ∃ j ≤ m + 1, N = isHomogeneousMemAlgebraMap v j := by
  let f := LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) (VectorModPow p m) v
  obtain ⟨i, hi, e⟩ := iEqSpan (N.comap f)
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (f := f)
    (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, ← Ideal.submodule_span_eq, isHomogeneousMemAlgebraMap,
    Nat.sub_sub_self hi, Submodule.map_span, Set.image_singleton]
  simp [f]

theorem aevalIdentityBound_2 (v : VectorModPow p m) (j : ℕ) : isHomogeneousMemAlgebraMap v j ≤ aevalIdentity_2 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem disjointInProof_6 {g : stableGLModPow p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) :
    Disjoint N (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j) :=
  (isComplSpan g l).symm.disjoint.mono h (aevalIdentityBound_2 _ j)

theorem aevalIdentityBound (g : stableGLModPow p m) {l l' : ℕ} (h : l' ≠ l) : aevalIdentity_2 (ResidueGeometry.column g l') ≤ hyp g l :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨l', h, rfl⟩)

theorem isComplAevalIdentity (a : ℕ) : IsCompl (aevalIdentity_2 (basisVec a) : subringInProof_5 p m) (hyp 1 a) := isComplSpan 1 a

theorem aevalIdentityIdentity_46 (B : subringInProof_5 p m) (a : ℕ) : B.map (continuousLinearMapProj a) = (B ⊔ aevalIdentity_2 (basisVec a)) ⊓ hyp 1 a := by
  have hp (v : VectorModPow p m) : continuousLinearMapProj a v = v - v a • basisVec a := by simp [continuousLinearMapProj]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_sup,
    Submodule.mem_span_singleton, subgroupZModIff, hp]
  refine ⟨?_, fun ⟨⟨b, hb, _, ⟨c, e⟩, hw⟩, h0⟩ => ⟨b, hb, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb, _, ⟨-b a, rfl⟩, by simp [sub_eq_add_neg]⟩, by simp⟩
  · subst e hw
    simp at h0
    simp [eq_neg_of_add_eq_zero_right h0, sub_eq_add_neg]

theorem finsuppSingle_8 (h : N ≤ hyp 1 a) (h' : N' ≤ aevalIdentity_2 (basisVec a)) (c : ℤ) :
    ConstantHAbcStatementCondition (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le (fun v hvImpl => ?_) fun v hvImpl => ?_) (iSup_le fun _ => inf_le_left)
  · exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_sup_left hvImpl, (Finsupp.mem_supported' _ _).2
      fun x hx => (Finsupp.single_apply_ne_zero.1 hx).1 ▸ subgroupZModIff.1 (h hvImpl)⟩
  · exact Submodule.mem_iSup_of_mem c ⟨Submodule.mem_sup_right hvImpl,
      (Submodule.span_singleton_le_iff_mem _ _).2
        (Finsupp.single_mem_supported _ _ (by simp)) (h' hvImpl)⟩

theorem aevalIdentitySubmoduleSubfield {l : ℕ} (h : l ≠ a) :
    FinrankIdentityCondition 1 a (aevalIdentity_2 (basisVec l) : subringInProof_5 p m) ∧ FinrankIdentityCondition 1 a (hyp 1 l : subringInProof_5 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, aevalIdentityBound 1 h⟩,
    .inr ⟨filterUpwardsEventuallyNeAtTop 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end ArithmeticProofFramework.PrimePowerModules.SpanSingletonEqRangeMapComapEqSelfTheory
