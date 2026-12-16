import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff
import P.ClassFieldTheory.ArtinReciprocity.EmbeddingOfIsRealPos3

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem subgroupIffMul_2 (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ subgroupInProof_20 F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [powIff]
  simp

private theorem galRestrictIdentity (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y

private theorem comapEqUnder (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]

theorem unitsGalRestrictMem (σ : Gal(M/K)) : ∀ x ∈ subgroupInProof_41 M, unitsInProof K M σ x ∈ subgroupInProof_41 M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [unitsInProof, galRestrictIdentity]

theorem subgroupMemIInfMem (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ subgroupInProof_45 K M S, unitsInProof K M σ x ∈ subgroupInProof_45 K M S := by
  intro x hx
  simp only [subgroupInProof_45, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨isMaximalInProof_12, hAddLeS⟩
  obtain ⟨h1, h2⟩ := comapEqUnder σ Q isMaximalInProof_12
  have hx' := hx _ ⟨h1, h2 ▸ hAddLeS⟩
  have := isMaximalInProof_12.isPrime
  have := h1.isPrime
  rw [subgroupIffMul_2] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [galRestrictIdentity, galRestrictIdentity, ← hab]
  simp [unitsInProof]

theorem subgroupMemIInfLe (S : Finset (Ideal (𝓞 K))) : subgroupInProof_41 M ≤ subgroupInProof_45 K M S := by
  rintro x ⟨u, rfl⟩
  simp only [subgroupInProof_45, Subgroup.mem_iInf]
  rintro Q ⟨isMaximalInProof_12, -⟩
  have := isMaximalInProof_12.isPrime
  rw [subgroupIffMul_2]
  refine ⟨u, 1, fun h => isMaximalInProof_12.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => isMaximalInProof_12.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp

private theorem ringOfIntegersNotMemQ (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (inrInProof_38 : Q₀.IsMaximal)
    (underInProof : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := inrInProof_38.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← underInProof] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (galRestrictIdentity σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ

theorem unitsMemSubgroup_2 (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ subgroupInProof_45 K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ subgroupInProof_31 K S := by
  simp only [subgroupInProof_45, Subgroup.mem_iInf] at hx
  simp only [subgroupInProof_31, Subgroup.mem_iInf]
  rintro q ⟨hqm, hqS⟩
  have := hqm.isPrime
  rw [subgroupIffMul_2]
  have hkerImpl : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, hIdealExistsMaximalIdealLiesOverOf, underInProof⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q hkerImpl
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (comapEqUnder σ Q₀ hIdealExistsMaximalIdealLiesOverOf).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(comapEqUnder σ Q₀ hIdealExistsMaximalIdealLiesOverOf).2, underInProof]; exact hqS⟩
    rwa [subgroupIffMul_2] at h
  let I : Ideal (𝓞 M) :=
    { carrier := {b | ∃ c : 𝓞 M, (b : M) * (x : M) = (c : M)}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by push_cast; rw [add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨c₁, h₁⟩
        exact ⟨c * c₁, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h₁]⟩ }
  have hnot : ¬ ((I : Set (𝓞 M)) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset Gal(M/K)) : Set Gal(M/K)), f σ) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => (hfm σ).isPrime)]
    rintro ⟨σ, -, hσ⟩
    obtain ⟨u, v, -, hvImpl, huv⟩ := hxf σ
    exact hvImpl (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ hIndexEqResolveLeft
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, hvImpl, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ hIndexEqResolveLeft
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, ringOfIntegersNotMemQ q Q₀ hIdealExistsMaximalIdealLiesOverOf underInProof a ha,
    ringOfIntegersNotMemQ q Q₀ hIdealExistsMaximalIdealLiesOverOf underInProof b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]

theorem unitsMemSubgroup (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ subgroupInProof_39 K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v hvImpl => ?_, ?_⟩
  · simpa using embeddingOfIsRealPos_4 (x : M) x.ne_zero v hvImpl
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
