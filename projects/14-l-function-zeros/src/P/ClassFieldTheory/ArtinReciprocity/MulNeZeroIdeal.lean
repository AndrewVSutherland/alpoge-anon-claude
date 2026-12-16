import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.NormEqOne
import P.ClassFieldTheory.ArtinReciprocity.IsCoprimeIffTop
import P.ClassFieldTheory.ArtinReciprocity.EmbeddingOfIsRealIdentity

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

private lemma prodMemSub {R ι : Type} [CommRing R] (I : Ideal R) (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, f i - 1 ∈ I) : (∏ i ∈ s, f i) - 1 ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have h1 : f x - 1 ∈ I := h x (Finset.mem_insert_self x s)
    have h2 : (∏ i ∈ s, f i) - 1 ∈ I := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have : f x * ∏ i ∈ s, f i - 1 = f x * ((∏ i ∈ s, f i) - 1) + (f x - 1) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ h2) h1

private lemma idealIdentity_107 (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ) {ι : Type} (s : Finset ι)
    (a : 𝓞 K) (b : ι → 𝓞 K) (ha : a ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0) :
    uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {a * ∏ i ∈ s, b i}) =
      uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {a}) * ∏ i ∈ s, uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {b i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hb' : ∀ i ∈ s, b i ≠ 0 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hbx : b x ≠ 0 := hb x (Finset.mem_insert_self x s)
    have hP : a * ∏ i ∈ s, b i ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr hb')
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a * (b x * ∏ i ∈ s, b i) = (a * ∏ i ∈ s, b i) * b x := by ring
    rw [e, ← Ideal.span_singleton_mul_span_singleton,
      mulIdentity_87 (K := K) (M := M) ψ (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
        (by rwa [ne_eq, Ideal.span_singleton_eq_bot]), ih hb']
    ring

theorem mulNeZeroIdeal_2 (hH : NumberFieldDifferentiableCondition) (h₁ : NumberFieldIsGaloisCondition_5) (h₂ : NumberFieldIsGaloisCondition_10) (K M : Type) [Field K]
    [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ)
    (hψ : Function.Injective ψ) : IdealIsMaximalCondition_4 K M ψ := by
  classical
  obtain ⟨m₁, hm₁, hs₁, hk⟩ := isCoprimeIffTop hH h₁ h₂ ψ hψ
  obtain ⟨m₂, hm₂, hs₂, hn⟩ := embeddingOfIsRealIdentity hH h₁ h₂ ψ hψ
  have hm : m₁ * m₂ ≠ ⊥ := mul_ne_zero hm₁ hm₂
  have hle₁ : m₁ * m₂ ≤ m₁ := Ideal.mul_le_left
  have hle₂ : m₁ * m₂ ≤ m₂ := Ideal.mul_le_right
  refine ⟨m₁ * m₂, hm, ?_, ?_⟩
  · intro p hp
    rw [Ideal.IsPrime.mul_le hp.isPrime, hs₁ p hp, hs₂ p hp, or_self]
  intro a ha0 ha1Impl
  set m := m₁ * m₂ with hMEqAdd
  let E : {v : InfinitePlace K // v.IsReal} → 𝓞 K → ℝ := fun v x => embedding_of_isReal v.2 (x : K)
  have hMulIdentity_135 : ∀ v x y, E v (x * y) = E v x * E v y := fun v x y => by
    simp only [E]
    push_cast
    exact map_mul _ _ _
  have hInfinitePlaceIsReal : ∀ v (s : Finset {v : InfinitePlace K // v.IsReal}) (f : _ → 𝓞 K),
      E v (∏ i ∈ s, f i) = ∏ i ∈ s, E v (f i) := fun v s f => by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, hMulIdentity_135, ih]
  have Ene : ∀ v x, x ≠ 0 → E v x ≠ 0 := fun v x hx => by
    simp only [E, ne_eq, map_eq_zero, RingOfIntegers.coe_eq_zero_iff]
    exact hx
  let bbImpl : {v : InfinitePlace K // v.IsReal} → 𝓞 K := fun v =>
    if hvImpl : v ∈ infinitePlaceIsReal_2 K M then (hn m hm hle₂ v hvImpl).choose else 1
  have hb : ∀ v ∈ infinitePlaceIsReal_2 K M, bbImpl v ≠ 0 ∧ bbImpl v - 1 ∈ m ∧ E v (bbImpl v) < 0 ∧
      (∀ w ∈ infinitePlaceIsReal_2 K M, w ≠ v → 0 < E w (bbImpl v)) ∧
      uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {bbImpl v}) = -1 := fun v hvImpl => by
    simp only [bbImpl, dite_eq_left, hvImpl]
    exact (hn m hm hle₂ v hvImpl).choose_spec
  let N := (infinitePlaceIsReal_2 K M).filter fun v => ¬ 0 < E v a
  have hNsub : ∀ v ∈ N, v ∈ infinitePlaceIsReal_2 K M := fun v hvImpl => (Finset.mem_filter.mp hvImpl).1
  let c := a * ∏ v ∈ N, bbImpl v
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun v hvImpl => (hb v (hNsub v hvImpl)).1)
  have hc1 : c - 1 ∈ m := by
    have hP := prodMemSub m N bbImpl fun v hvImpl => (hb v (hNsub v hvImpl)).2.1
    have : c - 1 = a * ((∏ v ∈ N, bbImpl v) - 1) + (a - 1) := by simp only [c]; ring
    rw [this]
    exact m.add_mem (m.mul_mem_left _ hP) ha1Impl
  have hcpos : ∀ w ∈ infinitePlaceIsReal_2 K M, 0 < E w c := by
    intro w hw
    simp only [c, hMulIdentity_135, hInfinitePlaceIsReal]
    by_cases hNBound_6 : w ∈ N
    · have haw : E w a < 0 := by
        have h1 : ¬ 0 < E w a := (Finset.mem_filter.mp hNBound_6).2
        exact lt_of_le_of_ne (not_lt.mp h1) (Ene w a ha0)
      rw [← Finset.mul_prod_erase N _ hNBound_6, ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg haw (hb w hw).2.2.1) (Finset.prod_pos fun v hvImpl => ?_)
      have hvw : v ≠ w := Finset.ne_of_mem_erase hvImpl
      exact (hb v (hNsub v (Finset.mem_of_mem_erase hvImpl))).2.2.2.1 w hw (Ne.symm hvw)
    · have haw : 0 < E w a := by
        by_contra h
        exact hNBound_6 (Finset.mem_filter.mpr ⟨hw, h⟩)
      refine mul_pos haw (Finset.prod_pos fun v hvImpl => ?_)
      have hvw : w ≠ v := fun h => hNBound_6 (h ▸ hvImpl)
      exact (hb v (hNsub v hvImpl)).2.2.2.1 w hw hvw
  have hOneNeZeroIdentity_6 : EmbeddingOfIsRealCondition K M m 1 := ⟨one_ne_zero, by simp, fun v _ => by simp⟩
  have hHcposIdentity : EmbeddingOfIsRealCondition K M m c := ⟨hc0, hc1, fun v hvImpl => hcpos v hvImpl⟩
  have htop : (⊤ : Ideal (𝓞 M)) ≠ ⊥ := top_ne_bot
  have hIsCoprimeEqBy_8 : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hrel : IdealIsCoprimeCondition K M m (Ideal.span {c}) ⊤ := by
    refine ⟨1, c, ⊤, ⊤, hOneNeZeroIdentity_6, hHcposIdentity, htop, htop, hIsCoprimeEqBy_8, hIsCoprimeEqBy_8, ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul, mul_one, mul_comm]
  have hIdealEqBot : Ideal.span {c} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hcop : IsCoprime (Ideal.span {c}) m := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have : (1 : 𝓞 K) = c - (c - 1) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
      (Ideal.mem_sup_right hc1)
  have honeImpl : uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {c}) = 1 := (hk m hm hle₁ _ hIdealEqBot hcop).mpr hrel
  have hsplit : uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {c}) =
      uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {a}) * (-1) ^ N.card := by
    rw [idealIdentity_107 K M ψ N a bbImpl ha0 fun v hvImpl => (hb v (hNsub v hvImpl)).1,
      Finset.prod_congr rfl fun v hvImpl => (hb v (hNsub v hvImpl)).2.2.2.2, Finset.prod_const]
  have hrhs : ∏ v ∈ infinitePlaceIsReal_2 K M, modulusInProof (embedding_of_isReal v.2 (a : K)) = (-1) ^ N.card := by
    simp only [modulusInProof]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hss : ((-1 : ℂ) ^ N.card) * (-1) ^ N.card = 1 := by
    rw [← mul_pow]; norm_num
  rw [hrhs]
  calc uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {a})
      = uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {a}) * ((-1) ^ N.card * (-1) ^ N.card) := by rw [hss, mul_one]
    _ = (uniqueFactorizationMonoidInProof_2 K M ψ (Ideal.span {a}) * (-1) ^ N.card) * (-1) ^ N.card := by ring
    _ = (-1) ^ N.card := by rw [← hsplit, honeImpl, one_mul]

end ArtinReciprocity

end DeductionImpl
