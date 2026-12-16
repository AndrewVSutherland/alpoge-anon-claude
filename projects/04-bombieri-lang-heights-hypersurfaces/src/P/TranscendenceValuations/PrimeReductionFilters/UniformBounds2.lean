import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.PrimeReductionFilters.ValRevRev

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CeilDivEqAddPredDivValRevTheory
open Submodule
open UniformBoundedness.ReductionModP (GenLinMonPerfectFieldData submoduleInProof_22 charPOfInjectiveAlgebraMapAlgebra normLeBoundedContinuousFunction)
open UniformBoundedness.ReductionModP.IsPurelyInseparableIffPowMemTheory (logLeCard prodMembership_7 aevalIdentityEqSpan_2)
section
variable {Ω R L σ τ I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] [Fintype I] [DecidableEq I] {p : ℕ} {t : σ → Ω} {C₀ : Ω →+ Ω} {C : L →+ L}
theorem prodEqSum_22 (h₀ : GenLinMonPerfectFieldData p t C₀) {y : τ → R} {C' : R →+ R} {ι : I → R →ₐ[Ω] L} (hR : GenLinMonPerfectFieldData p (Sum.elim (algebraMap Ω R ∘ t) y) C')
    (hL : GenLinMonPerfectFieldData p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × τ => ι i.1 (y i.2)) C) :
    ∃ (w : Ω → (I → σ ⊕ τ → Fin p) → Ω) (u : (σ ⊕ τ → Fin p) → Ω), ∀ c (g : I → R),
      C (c • ∏ i, ι i (g i)) = ∑ Γ, w c Γ • ∏ i, ι i (C' (u (Γ i) • g i)) := by
  refine ⟨fun c Γ => if ∀ i : I × τ, (Γ i.1 (.inr i.2)).1 + 1 = p then C₀ (c * ∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) else 0,
    fun γ => ∏ l, t l ^ (γ (.inl l)).rev.1, fun c g => ?_⟩
  choose h e using fun i => hR.gen (g i)
  have : ∏ i, ι i (g i) = ∑ Γ : I → σ ⊕ τ → Fin p, (∏ i, ι i (h i (Γ i))) ^ p * ((∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) •
      ∏ i : I × τ, ι i.1 (y i.2) ^ (Γ i.1 (.inr i.2)).1) := by
    simp only [e, map_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    simp [Fintype.prod_sum_type, Fintype.prod_prod_type, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [this, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [← mul_smul_comm, smul_smul, hL.lin, normLeBoundedContinuousFunction h₀ hL _ fun i => Γ i.1 (.inr i.2)]
  beta_reduce
  split_ifs with q
  · rw [mul_comm, Algebra.smul_def]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ ?_)
    have : ∀ l, (Γ i (.inr l)).rev.1 = 0 := fun l => by have := q (i, l); simp only [Fin.val_rev] at *; omega
    rw [← hR.aevalEqZero_4 (h i) (Γ i), ← e i, Algebra.smul_def]
    simp [Fintype.prod_sum_type, this, -Fin.val_rev]
  · simp
end
theorem prodMemCard_3 {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] {T : Submodule k L} (o : 1 ∈ T) {t : ι → L} (h : ∀ i, t i ∈ T)
    {p : ℕ} (γ : ι → Fin p) : ∏ i, t i ^ (γ i).1 ∈ T ^ (Fintype.card ι * (p - 1)) := by
  rw [pow_mul', ← Finset.card_univ, ← Finset.prod_const]
  refine prodMembership_7 fun i => ?_
  have := mul_mem_mul (pow_mem_pow T (h i) (γ i).1) (pow_mem_pow T o (p - 1 - (γ i).1))
  rwa [one_pow, mul_one, ← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (γ i).2)] at this
theorem uniformBounds_22 : UniformBounds.SubmoduleToLinearMapCondition := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ f hR Θ F r1 L I _ _ _ _ _ _ ι C' hZImpl
  have hC : GenLinMonPerfectFieldData p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × κ => ι i.1 (y i.2)) C' := hZImpl
  obtain ⟨C₀, h₀⟩ := charPOfInjectiveAlgebraMapAlgebra p k Ω _ _ _ hp f₀
  obtain ⟨w, u, st⟩ := prodEqSum_22 h₀ hR hC
  have one : ∏ i, Θ.map (ι i).toLinearMap ≤ submoduleInProof_22 C' (∏ i, F.map (ι i).toLinearMap) := logLeCard fun g hg c => by
    choose g' m' e' using hg
    obtain rfl := funext e'
    change C' (c • ∏ i, ι i (g' i)) ∈ _
    rw [st]
    exact sum_mem fun Γ _ => smul_mem _ _ (prodMembership_7 fun i => mem_map_of_mem (r1 _ (smul_mem _ _ (m' i))))
  have one' : ∀ x ∈ ∏ i, Θ.map (ι i).toLinearMap, C' x ∈ ∏ i, F.map (ι i).toLinearMap := fun x hx => by
    have : C' ((1 : Ω) • x) ∈ _ := one hx 1
    rwa [one_smul] at this
  refine ⟨one', fun G r2 monoMvPolynomial => ?_⟩
  obtain ⟨T, eT⟩ : ∃ T, T = span k (insert 1 (Set.range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← eT]
  have sBImpl : UniformBoundedness.ReductionModP.IsPurelyInseparableIffPowMemTheory.aevalIdentity_2 Ω G = ∏ i, Θ.map (ι i).toLinearMap := monoMvPolynomial
  have hTMembership : UniformBoundedness.ReductionModP.IsPurelyInseparableIffPowMemTheory.aevalIdentity_2 Ω T = 1 := by
    rw [eT, aevalIdentityEqSpan_2]
    refine le_antisymm (span_le.2 ?_) (one_le.2 (subset_span (.inl rfl)))
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [one_le.1 le_rfl, mem_one.2 ⟨_, rfl⟩]
  refine le_antisymm (span_le.2 ?_) (logLeCard fun g hg => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have : x ∈ UniformBoundedness.ReductionModP.IsPurelyInseparableIffPowMemTheory.aevalIdentity_2 Ω (T ^ (Fintype.card τ * (p - 1)) * G) := subset_span hx
    rw [map_mul, map_pow, hTMembership, one_pow, one_mul, sBImpl] at this
    exact one' x this
  choose h heightLeExp submoduleGt_4 using hg
  obtain rfl := funext submoduleGt_4
  choose g lamBinEntropy eg using fun i => r2 _ (heightLeExp i)
  have lo : UniformBoundedness.ReductionModP.IsPurelyInseparableIffPowMemTheory.aevalIdentity_2 Ω G ≤ submoduleInProof_22 C' (span Ω (C' '' (T ^ (Fintype.card τ * (p - 1)) * G :))) := span_le.2 fun x hx c => by
    obtain ⟨v, rfl⟩ := h₀.gen c
    simp only [Algebra.smul_def, map_sum, Finset.sum_mul, map_mul, map_pow, map_prod, mul_assoc, hC.lin]
    refine sum_mem fun γ _ => Algebra.smul_def (v γ) (C' _) ▸ smul_mem _ _ (subset_span ⟨_, mul_mem_mul ?_ hx, rfl⟩)
    exact prodMemCard_3 (T := T) (t := fun i => algebraMap Ω L (t i)) (eT ▸ subset_span (.inl rfl)) (fun i => eT ▸ subset_span (.inr ⟨i, rfl⟩)) γ
  have p0 := hp.pos
  have k1Impl := lo (sBImpl ▸ prodMembership_7 fun i => mem_map_of_mem (lamBinEntropy i)) (∏ i, t i ^ (p - 1))
  have k2Impl := st (∏ i, t i ^ (p - 1)) fun i => h i ^ p * ∏ l, y l ^ (p - 1)
  have k3 := normLeBoundedContinuousFunction h₀ hC (∏ i, t i ^ (p - 1)) fun _ => ⟨p - 1, by omega⟩
  rw [if_pos fun _ => Nat.sub_add_cancel p0, (h₀.mon fun _ => ⟨p - 1, by omega⟩).trans (if_pos fun _ => Nat.sub_add_cancel p0), map_one,
    Fintype.prod_prod_type] at k3
  simp only [← mul_smul_comm, hR.lin, mul_comm (h _), ← eg, ← st] at k2Impl
  simp only [map_mul, map_pow, map_prod, Finset.prod_mul_distrib] at k2Impl
  rw [Finset.prod_pow _ p, ← mul_smul_comm, hC.lin, k3, mul_one] at k2Impl
  exact k2Impl ▸ k1Impl
end UniformBounds.CeilDivEqAddPredDivValRevTheory
