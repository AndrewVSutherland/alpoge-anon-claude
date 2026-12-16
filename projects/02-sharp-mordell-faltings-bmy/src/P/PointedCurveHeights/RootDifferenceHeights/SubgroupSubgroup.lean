module
public import P.PointedCurveHeights.RootDifferenceHeights.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma algebraMapIdentity_351 (σ : L ≃ₐ[F] L) (a : 𝓞 F) :
    σ • algebraMap (𝓞 F) (𝓞 L) a = algebraMap (𝓞 F) (𝓞 L) a := by
  apply RingOfIntegers.ext
  change σ (algebraMap F L (a : F)) = algebraMap F L (a : F)
  exact σ.commutes _

private def idealInProof_58 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) : Ideal (𝓞 L) :=
  P.comap (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) σ)

private lemma idealIsPrime_2 (P : Ideal (𝓞 L)) [P.IsPrime] (σ : L ≃ₐ[F] L) :
    (idealInProof_58 P σ).IsPrime := by
  unfold idealInProof_58
  infer_instance

private lemma idealEqUnder_3 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) :
    (idealInProof_58 P σ).under (𝓞 F) = P.under (𝓞 F) := by
  ext a
  change σ • algebraMap (𝓞 F) (𝓞 L) a ∈ P ↔ algebraMap (𝓞 F) (𝓞 L) a ∈ P
  rw [algebraMapIdentity_351]

private lemma powMembership_82 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L)
    (N : ℕ) {x : 𝓞 L} (hx : x ∈ idealInProof_58 P σ ^ N) : σ • x ∈ P ^ N :=
  Ideal.le_comap_pow _ N hx

private def subgroupInProof_99 (P : Ideal (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ x : 𝓞 L, σ • x ∈ P ↔ x ∈ P}
  mul_mem' {σ τ} hσ hτ x := by
    simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [mul_smul, hσ, hτ]
  one_mem' x := by rw [one_smul]
  inv_mem' {σ} hσ x := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rw [← hσ (σ⁻¹ • x), smul_inv_smul]

private lemma subgroupIffIdeal (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) :
    σ ∈ subgroupInProof_99 P ↔ idealInProof_58 P σ = P := by
  rw [Ideal.ext_iff]
  rfl

theorem subgroupSubgroup : NumberFieldIsGaloisCondition_33 := by
  intro F L _ _ _ _ _ _ P _ N s h1 h0
  classical
  let H : Subgroup (L ≃ₐ[F] L) := subgroupInProof_99 P
  let t : 𝓞 F := ⟨Algebra.trace F L (s : L),
    Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe s)⟩
  have hT : algebraMap (𝓞 F) (𝓞 L) t = ∑ σ : L ≃ₐ[F] L, σ • s := by
    apply RingOfIntegers.ext
    change algebraMap F L (Algebra.trace F L (s : L)) = _
    rw [trace_eq_sum_automorphisms, RingOfIntegers.coe_eq_algebraMap (∑ σ : L ≃ₐ[F] L, σ • s),
      map_sum]
    rfl
  refine ⟨(Finset.univ.filter (· ∈ H)).card, t, ?_, rfl, ?_⟩
  · have hc : (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hc, ← IsGalois.card_aut_eq_finrank]
    exact Subgroup.card_subgroup_dvd_card H
  · rw [hT, Finset.cast_card, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)]
    have hsplit : ∑ σ ∈ Finset.univ.filter (· ∈ H), σ • s +
        ∑ σ ∈ Finset.univ.filter (· ∉ H), σ • s - ∑ σ ∈ Finset.univ.filter (· ∈ H), (1 : 𝓞 L) =
        ∑ σ ∈ Finset.univ.filter (· ∈ H), σ • (s - 1) +
          ∑ σ ∈ Finset.univ.filter (· ∉ H), σ • s := by
      simp only [smul_sub, smul_one, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun σ hσ ↦ ?_) (Ideal.sum_mem _ fun σ hσ ↦ ?_)
    · have subringInProof_502 := (subgroupIffIdeal P σ).1 (Finset.mem_filter.1 hσ).2
      apply powMembership_82
      rwa [subringInProof_502]
    · have subringInProof_502 : idealInProof_58 P σ ≠ P :=
        fun h ↦ (Finset.mem_filter.1 hσ).2 ((subgroupIffIdeal P σ).2 h)
      exact powMembership_82 P σ N
        (h0 _ (idealIsPrime_2 P σ) (idealEqUnder_3 P σ) subringInProof_502)

end Arithmetic.AbelianHeights
