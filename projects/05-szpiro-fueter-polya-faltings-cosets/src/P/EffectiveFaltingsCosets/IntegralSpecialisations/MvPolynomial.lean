module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ValuationSubringAlgebraMapCondition_12

variable {E : Type} [Field E]

lemma aevalIdentity_333 {α : Type} (S : Finset α) (q : MvPolynomial (α ⊕ α) E) :
    ∃ (n : ℕ) (q' : MvPolynomial α E), ∀ (L : Type) [Field L] [Algebra E L] (v : α → L),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun L _ _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun L _ _ v hvImpl => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' L v hvImpl, ← hq' L v hvImpl]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun L _ _ v hvImpl => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' L v hvImpl]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun L _ _ v hvImpl => ?_⟩
        have h0 : v i ≠ 0 := (hvImpl i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' L v hvImpl, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun L _ _ v hvImpl => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((hvImpl i).2 h)
        simp [h0]

section CharZeroAlgebraicClosureCondition
variable {α K L : Type} [Field K] [Field L] [Algebra E K] [Algebra E L] {ξ : α → K} {x : α → L}

lemma iffSome (h : MvPolynomialAevalCondition_3 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0) (i : α) : ξ i ≠ 0 ↔ x i ≠ 0 :=
  ⟨hx i, fun hxi hξ => hxi (by simpa using h (X i) (by simpa using hξ))⟩

lemma elimGt_47 [Finite α] (h : MvPolynomialAevalCondition_3 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0) :
    MvPolynomialAevalCondition_3 E (Sum.elim ξ fun i => (ξ i)⁻¹) (Sum.elim x fun i => (x i)⁻¹) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := aevalIdentity_333 (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iffSome h hx i
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hx i hi

lemma aevalEqZero_108 [Finite α] {β : Type} (h : MvPolynomialAevalCondition_3 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0)
    (a b : β → α) (p : MvPolynomial β E) (hp : aeval (fun c => ξ (a c) / ξ (b c)) p = 0) :
    aeval (fun c => x (a c) / x (b c)) p = 0 := by
  have key : ∀ (M : Type) [Field M] [Algebra E M] (v : α → M), aeval (fun c => v (a c) / v (b c)) p =
      aeval (Sum.elim v fun i => (v i)⁻¹) (bind₁ (fun c => X (Sum.inl (a c)) * X (Sum.inr (b c))) p) := by
    intro M _ _ v
    simp only [aeval_bind₁, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv]
  rw [key] at hp ⊢
  exact elimGt_47 h hx _ hp

end CharZeroAlgebraicClosureCondition

lemma aevalMemAdjoin {β : Type} (O : ValuationSubring E) (p : MvPolynomial β E) (hp : ∀ c ∈ p.coeffs, c ∈ O)
    (v : β → E) (hvImpl : ∀ b, v b ∈ O) : aeval v p ∈ O := by
  have := eval₂_mem (s := O.toSubring) (f := algebraMap E E) (p := p) (v := v)
    (fun i hi => hp _ (coeff_mem_coeffs _ (mem_support_iff.mp hi))) hvImpl
  exact this


variable {r N : ℕ}

def aEqEmpty {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def inlInr_137 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) :
    Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → Option (Fin N) × Fin (r + 1)
  | .inl l => (none, l)
  | .inr k => if k ∈ S then (some k.1, k.2) else (none, o)

open Classical in
def inlInr_139 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) :
    Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → Option (Fin N) × Fin (r + 1)
  | .inl _ => (none, o)
  | .inr k => if k ∈ S then (some k.1, ch k) else (none, o)

open Classical in
def mvPolynomialInProof_31 (S : Set (Fin N × Fin (r + 1))) (k : Fin N × Fin (r + 1)) :
    MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E :=
  if k ∈ S then X (.inr k) else 0

lemma mvPolynomialEqMonomial_7 {K : Type} [Field K] [Algebra E K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : Option (Fin N) × Fin (r + 1) → K)
    (H : ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → IntegralAtImpl Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAtImpl Λ O fun l => ξ (some j, l))
    (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (ho : Λ o = ∅) (applyNonneg_2 : ξ (none, o) ≠ 0)
    (hch : ∀ k ∈ aEqEmpty Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    ∃ c : Fin N × Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E,
      aeval (fun b => ξ (inlInr_137 (aEqEmpty Λ ξ) o b) / ξ (inlInr_139 (aEqEmpty Λ ξ) o ch b))
        (1 - ∑ k, c k * mvPolynomialInProof_31 (aEqEmpty Λ ξ) k) = 0 := by
  classical
  set S := aEqEmpty Λ ξ
  set z : Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → K := fun b => ξ (inlInr_137 S o b) / ξ (inlInr_139 S o ch b)
  set A := (Algebra.adjoin E (Set.range z)).toSubring
  have hzAImpl : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  let f : Fin N × Fin (r + 1) → A := fun k => if k ∈ S then ⟨z (.inr k), hzAImpl _⟩ else 0
  have hf : ∀ k, (f k : K) = aeval z (mvPolynomialInProof_31 (E := E) S k) := by
    intro k
    simp only [f, mvPolynomialInProof_31]
    split_ifs <;> simp
  by_cases hI : Ideal.span (Set.range f) = ⊤
  · have h1 : (1 : A) ∈ Ideal.span (Set.range f) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    have hc' : ∀ k, ∃ p : MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E, aeval z p = (c k : K) := by
      intro k
      have : (c k : K) ∈ Algebra.adjoin E (Set.range z) := (c k).2
      rw [Algebra.adjoin_range_eq_range_aeval] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨p, hp⟩
    choose p hp using hc'
    refine ⟨p, ?_⟩
    have h2 := congrArg Subtype.val hc
    simp only [map_sub, map_one, map_sum, map_mul, hp, ← hf]
    rw [sub_eq_zero, eq_comm]
    simpa using h2
  · obtain ⟨V, hstrictImpl, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hE : ∀ c, algebraMap E K c ∈ V := fun c => hstrictImpl (Subalgebra.algebraMap_mem _ c)
    have hint : IntegralAtImpl Λ V (fun l => ξ (none, l)) := by
      refine ⟨o, ho, applyNonneg_2, fun l => ?_⟩
      have := hstrictImpl (hzAImpl (.inl l))
      simpa [z, inlInr_137, inlInr_139] using this
    obtain ⟨j, o', ho', hNeInProof, hallImpl⟩ := H V hE hint
    have hk : (j, o') ∈ S := ⟨ho', hNeInProof⟩
    have hmem : f (j, o') ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
    have hlt : V.valuation (A.subtype (f (j, o'))) < 1 :=
      (V.mem_nonunits_iff).1 (hV ⟨_, hmem, rfl⟩)
    have hle := (V.valuation_le_one_iff _).mpr (hallImpl (ch (j, o')))
    have hu : (A.subtype (f (j, o')) : K) = ξ (some j, o') / ξ (some j, ch (j, o')) := by
      simp [f, hk, z, inlInr_137, inlInr_139]
    rw [hu] at hlt
    have hne' : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
    have h1 : ξ (some j, o') / ξ (some j, ch (j, o')) * (ξ (some j, ch (j, o')) / ξ (some j, o')) = 1 := by
      field_simp
    have h2 := congrArg V.valuation h1
    rw [map_mul, map_one] at h2
    exact (lt_irrefl _ (h2 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)).elim

lemma valuationDistinct_4 {K : Type} [Field K] [Algebra E K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : Option (Fin N) × Fin (r + 1) → K)
    (H : ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → IntegralAtImpl Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAtImpl Λ O fun l => ξ (some j, l))
    (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) :
    ∃ T : Finset E, ∀ x : Option (Fin N) × Fin (r + 1) → E, MvPolynomialAevalCondition_3 E ξ x → (∀ i, ξ i ≠ 0 → x i ≠ 0) →
      ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) → Λ o = ∅ → x (none, o) ≠ 0 →
        (∀ l, x (none, l) / x (none, o) ∈ O) →
        ¬ ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
          x (some k.1, ch k) ≠ 0 ∧ O.valuation (x (some k.1, k.2) / x (some k.1, ch k)) < 1 := by
  classical
  by_cases hvImpl : Λ o = ∅ ∧ ξ (none, o) ≠ 0 ∧ ∀ k ∈ aEqEmpty Λ ξ, ξ (some k.1, ch k) ≠ 0
  · obtain ⟨ho, applyNonneg_2, hch⟩ := hvImpl
    obtain ⟨c, hc⟩ := mvPolynomialEqMonomial_7 Λ ξ H o ch ho applyNonneg_2 hch
    refine ⟨Finset.univ.biUnion fun k => (c k).coeffs, fun x hs hx O hO _ hxo hl hallImpl => ?_⟩
    have hrel := aevalEqZero_108 hs hx _ _ _ hc
    set S := aEqEmpty Λ ξ
    set inlEqPow : Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → E := fun b => x (inlInr_137 S o b) / x (inlInr_139 S o ch b)
    have hS : ∀ k, k ∈ S → Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 :=
      fun k hk => ⟨hk.1, (iffSome hs hx _).1 hk.2⟩
    have hzO : ∀ b, inlEqPow b ∈ O := by
      rintro (l | k)
      · simpa [inlEqPow, inlInr_137, inlInr_139] using hl l
      · by_cases hk : k ∈ S
        · have := (hallImpl k (hS k hk).1 (hS k hk).2).2.le
          rw [O.valuation_le_one_iff] at this
          simpa [inlEqPow, inlInr_137, inlInr_139, hk] using this
        · simp [inlEqPow, inlInr_137, inlInr_139, hk, div_self hxo]
    simp only [map_sub, map_one, map_sum, map_mul, sub_eq_zero] at hrel
    have hlt : O.valuation (∑ k, aeval inlEqPow (c k) * aeval inlEqPow (mvPolynomialInProof_31 (E := E) S k)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
      rw [map_mul]
      by_cases hk : k ∈ S
      · have h1 : aeval inlEqPow (mvPolynomialInProof_31 (E := E) S k) = x (some k.1, k.2) / x (some k.1, ch k) := by
          simp [mvPolynomialInProof_31, hk, inlEqPow, inlInr_137, inlInr_139]
        rw [h1]
        refine (mul_le_of_le_one_left' ?_).trans_lt (hallImpl k (hS k hk).1 (hS k hk).2).2
        exact (O.valuation_le_one_iff _).mpr (aevalMemAdjoin O _
          (fun t ht => hO t (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, ht⟩)) _ hzO)
      · simp [mvPolynomialInProof_31, hk]
    rw [← hrel, map_one] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨∅, fun x hs hx O _ ho hxo _ hallImpl => ?_⟩
    have applyNonneg_2 : ξ (none, o) ≠ 0 := (iffSome hs hx _).2 hxo
    obtain ⟨k, hk, hk0Impl⟩ : ∃ k ∈ aEqEmpty Λ ξ, ξ (some k.1, ch k) = 0 := by
      by_contra h
      push_neg at h
      exact hvImpl ⟨ho, applyNonneg_2, h⟩
    refine (hallImpl k hk.1 ((iffSome hs hx _).1 hk.2)).1 ?_
    by_contra h0
    exact (iffSome hs hx _).2 h0 hk0Impl

end ValuationSubringAlgebraMapCondition_12

theorem valuationDistinctUniv : ValuationSubringAlgebraMapCondition_12 := by
  classical
  intro r N Λ E K _ _ _ ξ H
  choose T hT using fun p : Fin (r + 1) × (Fin N × Fin (r + 1) → Fin (r + 1)) =>
    ValuationSubringAlgebraMapCondition_12.valuationDistinct_4 Λ ξ H p.1 p.2
  refine ⟨Finset.univ.biUnion T, fun x hs hx O hO hint => ?_⟩
  by_contra hno
  push_neg at hno
  obtain ⟨o, ho, hxo, hl⟩ := hint
  have hApplyNonneg : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
      ∃ l, x (some k.1, l) / x (some k.1, k.2) ∉ O := by
    intro k hk hNeInProof
    by_contra h
    push_neg at h
    exact hno k.1 ⟨k.2, hk, hNeInProof, h⟩
  choose! ch hch using hApplyNonneg
  refine hT (o, ch) x hs hx O (fun t ht => hO t (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ht⟩)) ho hxo hl ?_
  intro k hk hNeInProof
  have h1 := hch k hk hNeInProof
  have h0 : x (some k.1, ch k) ≠ 0 := by
    intro h
    apply h1
    rw [h, zero_div]
    exact O.zero_mem
  refine ⟨h0, ?_⟩
  rw [← O.valuation_le_one_iff, not_le] at h1
  rw [← inv_div]
  exact (O.valuation.one_lt_val_iff (div_ne_zero h0 hNeInProof)).1 h1

end Corollaries.LogCotangent
