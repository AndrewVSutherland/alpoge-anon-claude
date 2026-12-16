module
public import P.ThetaNullHeights.PDerivationLifts.PrimeCharPCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

private theorem directSumIdentity_2 {k T : Type} [Field k] [CommRing T] [Algebra k T]
    (𝒜 : ℕ → Submodule k T) [GradedAlgebra 𝒜] (t : k) (σ : T →ₐ[k] T)
    (hσ : ∀ i, ∀ a ∈ 𝒜 i, σ a = t ^ i • a) (x : T) (d : ℕ) :
    (DirectSum.decompose 𝒜 (σ x) d : T) = t ^ d • (DirectSum.decompose 𝒜 x d : T) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    rw [hσ i m m.2, DirectSum.decompose_smul]
    obtain rfl | hidImpl := eq_or_ne i d
    · simp [DirectSum.smul_apply]
    · simp [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ hidImpl.symm]
  | add x y hx hy => simp [DirectSum.decompose_add, hx, hy, smul_add]

private theorem powIdentity_627 {k : Type} [Field k] {n : ℤ} (hn : n ≠ 0) :
    {t : kˣ | t ^ n = 1}.Finite := by
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  have hfin : Finite (rootsOfUnity n.natAbs k) := inferInstance
  refine (Set.finite_coe_iff.mp hfin).subset fun t ht => ?_
  simpa [mem_rootsOfUnity, pow_natAbs_eq_one] using ht

private theorem directSumEqZero {k T : Type} [Field k] [CommRing T] [Algebra k T]
    (𝒜 : ℕ → Submodule k T) [GradedAlgebra 𝒜] {U : Set kˣ} {c : T} {e : ℤ} (hU : U.Infinite)
    (h : ∀ t ∈ U, ∃ σ : T →ₐ[k] T,
      (∀ d, ∀ a ∈ 𝒜 d, σ a = (t : k) ^ d • a) ∧ σ c = (t : k) ^ e • c)
    {d : ℕ} (hd : (d : ℤ) ≠ e) : (DirectSum.decompose 𝒜 c d : T) = 0 := by
  by_contra hc
  refine hU ((powIdentity_627 (sub_ne_zero.mpr hd)).subset fun t ht => ?_)
  obtain ⟨σ, hσ, cardInProof_127⟩ := h t ht
  have key := directSumIdentity_2 𝒜 (t : k) σ hσ c d
  rw [cardInProof_127, DirectSum.decompose_smul] at key
  have hzeroImpl : ((t : k) ^ e - (t : k) ^ d) • (DirectSum.decompose 𝒜 c d : T) = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa [DirectSum.smul_apply] using key
  have htd : (t : k) ^ (d : ℤ) = (t : k) ^ e := by
    rw [zpow_natCast]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hzeroImpl).resolve_right hc)).symm
  change t ^ ((d : ℤ) - e) = 1
  rw [zpow_sub, mul_inv_eq_one]
  exact Units.ext (by simpa [Units.val_zpow_eq_zpow_val] using htd)

theorem directSumSumSupportDecompose : SubmoduleGradedAlgebraCondition := by
  intro k T _ _ _ 𝒜 _ U c e hU h
  classical
  have hc := DirectSum.sum_support_decompose 𝒜 c
  by_cases he : ∃ d : ℕ, (d : ℤ) = e
  · obtain ⟨d, rfl⟩ := he
    refine .inr ⟨d, rfl, ?_⟩
    rw [← hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain rfl | hidImpl := eq_or_ne i d
    · exact SetLike.coe_mem _
    · rw [directSumEqZero 𝒜 hU h (by exact_mod_cast hidImpl)]
      exact zero_mem _
  · left
    rw [← hc]
    exact Finset.sum_eq_zero fun i _ => directSumEqZero 𝒜 hU h fun hi => he ⟨i, hi⟩

end Arithmetic.AbelianHeights.PDerivationLifts
