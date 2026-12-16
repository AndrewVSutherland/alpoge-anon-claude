module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppIdentityRefin

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace matrixInProof_18
variable {Ω Ω' α β β' γ : Type}

private lemma suppIdentity_2 (μ : matrixInProof_18 Ω) (X : Ω → α) :
    μ.existsNeZeroInjective X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.arithmeticOrder fun ω' => X ω' = X ω)) := by
  unfold existsNeZeroInjective
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.arithmeticOrder fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.arithmeticOrder fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

private lemma suppIdentitySumCongrEq (μ : matrixInProof_18 Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.SuppCondition_2 X Y)
    (h₂ : μ.SuppCondition_2 Y X) : μ.existsNeZeroInjective X = μ.existsNeZeroInjective Y := by
  rw [suppIdentity_2, suppIdentity_2]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.arithmeticOrder fun ω' => X ω' = X ω) = μ.arithmeticOrder fun ω' => Y ω' = Y ω := by
    unfold arithmeticOrder
    rw [filter_congr fun ω' hScIdentity_4 => ⟨h₁ ω' hScIdentity_4 ω hω, h₂ ω' hScIdentity_4 ω hω⟩]
  rw [this]

private lemma subIdentity_190 (μ : matrixInProof_18 Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.SuppCondition_2 (fun ω => (X ω, W ω)) Z) (h₂ : μ.SuppCondition_2 W' fun ω => (W ω, Z ω))
    (h₃ : μ.SuppCondition_2 (fun ω => (W ω, Z ω)) W') : μ.suppInProof X W - μ.suppInProof X W' = μ.suppInProof Z W := by
  unfold suppInProof
  have e₁ : μ.existsNeZeroInjective (fun ω => (X ω, W ω)) = μ.existsNeZeroInjective fun ω => (X ω, W ω, Z ω) :=
    suppIdentitySumCongrEq _ _ _ (fun ω hω ω' hScIdentity_4 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' hScIdentity_4 (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.existsNeZeroInjective (fun ω => (X ω, W' ω)) = μ.existsNeZeroInjective fun ω => (X ω, W ω, Z ω) :=
    suppIdentitySumCongrEq _ _ _ (fun ω hω ω' hScIdentity_4 h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' hScIdentity_4 h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' hScIdentity_4 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' hScIdentity_4 (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.existsNeZeroInjective W' = μ.existsNeZeroInjective fun ω => (Z ω, W ω) :=
    suppIdentitySumCongrEq _ _ _ (fun ω hω ω' hScIdentity_4 h => by
        have h' := h₂ ω hω ω' hScIdentity_4 h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' hScIdentity_4 h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' hScIdentity_4 (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring

private lemma unfoldFilterCongrEq (μ : matrixInProof_18 Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.arithmeticOrder E = μ.arithmeticOrder F := by
  unfold arithmeticOrder
  rw [filter_congr h]

private lemma sumEqC_2 {s : Finset Ω} {v : Ω → ℝ} (hvImpl : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, hvImpl, one_mul]

private lemma matrixSumFilterGt (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.inlMemInr ν).arithmeticOrder (fun ω => E ω.2) = ν.arithmeticOrder E := by
  simp only [arithmeticOrder, matrixInProof_18.inlMemInr, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact sumEqC_2 hμ _ _ fun x => by ring
  · simp [hy]

private lemma suppIdentityMatrixGt_2 (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.inlMemInr ν).existsNeZeroInjective (fun ω => X ω.1) = μ.existsNeZeroInjective X := by
  rw [suppIdentity_2, suppIdentity_2]
  have hp : ∀ ω : Ω × Ω', ((μ.inlMemInr ν).arithmeticOrder fun ω' => X ω'.1 = X ω.1) = μ.arithmeticOrder fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [arithmeticOrder, matrixInProof_18.inlMemInr, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact sumEqC_2 hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [matrixInProof_18.inlMemInr, sum_product]
  exact sum_congr rfl fun x _ => sumEqC_2 hν _ _ fun y => by ring

private lemma suppIdentityMatrixGt (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.inlMemInr ν).existsNeZeroInjective (fun ω => Y ω.2) = ν.existsNeZeroInjective Y := by
  rw [suppIdentity_2, suppIdentity_2]
  have hp : ∀ ω : Ω × Ω', ((μ.inlMemInr ν).arithmeticOrder fun ω' => Y ω'.2 = Y ω.2) = ν.arithmeticOrder fun ω' => Y ω' = Y ω.2 :=
    fun ω => matrixSumFilterGt μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [matrixInProof_18.inlMemInr, sum_product_right]
  exact sum_congr rfl fun y _ => sumEqC_2 hμ _ _ fun x => by ring

private lemma corollariesSumProductGt_2 (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.inlMemInr ν).suppInProof (fun ω => X ω.1) (fun ω => Y ω.1) = μ.suppInProof X Y :=
  congrArg₂ (· - ·) (suppIdentityMatrixGt_2 μ ν hν fun ω => (X ω, Y ω)) (suppIdentityMatrixGt_2 μ ν hν Y)

private lemma corollariesSumProductGt (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.inlMemInr ν).suppInProof (fun ω => X ω.2) (fun ω => Y ω.2) = ν.suppInProof X Y :=
  congrArg₂ (· - ·) (suppIdentityMatrixGt μ ν hμ fun ω => (X ω, Y ω)) (suppIdentityMatrixGt μ ν hμ Y)

private lemma matrixSumProductRightGt (μ : matrixInProof_18 Ω) (ν : matrixInProof_18 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.inlMemInr ν).suppInProof_3 (fun ω => g ω.2) = ν.suppInProof_3 g := by
  simp only [suppInProof_3, matrixInProof_18.inlMemInr, sum_product_right]
  exact sum_congr rfl fun y _ => sumEqC_2 hμ _ _ fun x => by ring

private lemma valueNonneg_294 {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.suppInProof_3 g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)

private lemma matrixInProof_213 {s : Finset Ω} (hs : s.Nonempty) : (iocLeB s).SuppCondition := by
  refine ⟨fun _ => by simp only [iocLeB]; positivity, ?_⟩
  simp only [iocLeB, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')

private lemma mulNonnegMatrix {μ : matrixInProof_18 Ω} {ν : matrixInProof_18 Ω'} (hμ : μ.SuppCondition) (hν : ν.SuppCondition) : (μ.inlMemInr ν).SuppCondition := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [matrixInProof_18.inlMemInr, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]

private lemma matrixEqFilter (s : Finset Ω) (E : Ω → Prop) : (iocLeB s).arithmeticOrder E = #(s.filter E) / #s := by
  simp only [arithmeticOrder, iocLeB, sum_const, nsmul_eq_mul, mul_one_div]

private lemma suppInProof_4 {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.arithmeticOrder E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold arithmeticOrder at h
  linarith [hμ.2]

end matrixInProof_18

private lemma filterBound_18 {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have hMulLeT := mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := s) fun x => f x ≤ T.min' hT
    simp only [not_le] at h
    omega
  · by_cases hex : ∃ x ∈ s, f x < T.min' hT
    · let U := (s.filter (f · < T.min' hT)).image f
      have hU : U.Nonempty := by
        obtain ⟨x, hx, hlt⟩ := hex
        exact ⟨f x, mem_image_of_mem f (mem_filter.2 ⟨hx, hlt⟩)⟩
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (U.max'_mem hU)
      have htm : U.max' hU < T.min' hT := hxt ▸ (mem_filter.1 hx).2
      have heq : s.filter (f · < T.min' hT) = s.filter (f · ≤ U.max' hU) :=
        filter_congr fun y hy => ⟨fun h => le_max' _ _ (mem_image_of_mem f (mem_filter.2 ⟨hy, h⟩)),
          fun h => lt_of_le_of_lt h htm⟩
      have hnot : ¬ #s ≤ 2 * #(s.filter (f · ≤ U.max' hU)) := fun h =>
        (not_le.2 htm) (T.min'_le _ (mem_filter.2 ⟨hxt ▸ mem_image_of_mem f (mem_filter.1 hx).1, h⟩))
      rw [heq]
      omega
    · push Not at hex
      rw [filter_false_of_mem fun x hx => not_lt.2 (hex x hx)]
      simp

private def filterBound_21 {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (filterBound_18 s f).choose

private lemma filterBoundIdentity {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : filterBound_21 (s.filter (r.r x ·)) f = filterBound_21 (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩

private lemma matrixEqL {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (matrixInProof_18.iocLeB s).arithmeticOrder (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - filterBound_21 (s.filter (r.r x ·)) f)) ≤
      (matrixInProof_18.iocLeB s).arithmeticOrder fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have hAevalIdentity_7 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have hfil : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - filterBound_21 (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - filterBound_21 (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [filterBoundIdentity s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [filterBoundIdentity s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (filterBound_21 (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < filterBound_21 (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (filterBound_18 _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - filterBound_21 (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← hfil, ← hAevalIdentity_7] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [matrixInProof_18.matrixEqFilter, matrixInProof_18.matrixEqFilter, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key

private lemma orderIdentity_2 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : valuationIdentity q (a * c) = valuationIdentity q a + valuationIdentity q c := by
  unfold valuationIdentity
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring

private lemma quotientIff {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))

namespace MvPolynomialSmallAevalIsLeftData
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : MvPolynomialSmallAevalIsLeftData K}

private lemma matrixMemProductMem {ω : K × K × K} (h : ω ∈ (σ.castGtNeSec B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, mem_product] using h

private lemma matrixIdentity_762 : σ.castGtNeSec B C = (matrixInProof_18.iocLeB σ.A').inlMemInr ((matrixInProof_18.iocLeB B).inlMemInr (matrixInProof_18.iocLeB C)) := by
  simp only [MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, matrixInProof_18.inlMemInr, card_product, Nat.cast_mul, one_div, mul_inv]

private lemma matrixProduct (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.castGtNeSec B C).SuppCondition :=
  matrixInProof_18.matrixInProof_213 (hA.product (hB.product hC))

private lemma addEqRange (τ : MvPolynomialSmallAevalIsLeftData K) (f : MvPolynomialSmallAevalIsLeftData K → ℝ) (h : τ.A' = σ.A') (hNeInProof : σ.A'.Nonempty) :
    MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ {σ with A' := ∅} f = f τ := by
  simp only [MvPolynomialSmallAevalIsLeftData.eNNRealLeBall, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast hNeInProof.card_pos.ne'), one_mul]

private lemma bitIdentity (hL : MatrixLogCondition) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.IsAdmissibleCondition P A B C ε κ R₀)
    (muInProof : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.1) σ.wxImpl := by
  obtain ⟨hvImpl, -, -, hnc⟩ := hst
  have hIsProbabilityMeasureEqUnfold := matrixProduct hvImpl.2.1 hB hC
  have hG := (hL (σ.castGtNeSec B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) hIsProbabilityMeasureEqUnfold).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hG0Impl, hle⟩ := hcon
  have hPowLeJ_5 : σ.logInProof P B C - MvPolynomialSmallAevalIsLeftData.logInProof P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.1) σ.wxImpl := by
    have h := matrixInProof_18.subIdentity_190 (σ.castGtNeSec B C) (fun ω => ω.2.2) σ.wxImpl
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => muInProof (by rw [← h0]; exact (matrixMemProductMem hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotientIff] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotientIff]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) σ.wxImpl -
      ((σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have hLamIdentity_8 : σ.contDiffAtIdentity P B C - MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := matrixInProof_18.subIdentity_190 (σ.castGtNeSec B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotientIff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotientIff]; exact h)
    rw [← h]
    show (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨hvImpl, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [addEqRange (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hvImpl.2.1,
      addEqRange (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hvImpl.2.1, hPowLeJ_5, hLamIdentity_8]
    exact hle
  · rw [addEqRange (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hvImpl.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hG0Impl)]

private lemma bitIdentity_2 (hL : MatrixLogCondition) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.2.2) σ.wxImpl := by
  obtain ⟨hvImpl, -, -, hnc⟩ := hst
  have hIsProbabilityMeasureEqUnfold := matrixProduct hvImpl.2.1 hB hC
  have hG := (hL (σ.castGtNeSec B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    hIsProbabilityMeasureEqUnfold).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hG0Impl, hle⟩ := hcon
  have hAddSubCancelRightIdentity : MvPolynomialSmallAevalIsLeftData.IsAdmissibleImpl P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨hvImpl.1, hvImpl.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨hvImpl.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨hvImpl.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨hvImpl.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have hPowLeJ_5 : σ.logInProof P B C - MvPolynomialSmallAevalIsLeftData.logInProof P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.2.2) σ.wxImpl := by
    have h := matrixInProof_18.subIdentity_190 (σ.castGtNeSec B C) (fun ω => ω.2.2) σ.wxImpl
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotientIff] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotientIff]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) σ.wxImpl -
      ((σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have hLamIdentity_8 : (σ.castGtNeSec B C).suppInProof (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.contDiffAtIdentity P B C - MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := matrixInProof_18.subIdentity_190 (σ.castGtNeSec B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotientIff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotientIff]; exact h)
    have hF := (hL (σ.castGtNeSec B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) hIsProbabilityMeasureEqUnfold).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.castGtNeSec B C).suppInProof (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : MvPolynomialSmallAevalIsLeftData K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨hAddSubCancelRightIdentity, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [addEqRange (σ := σ) τ _ rfl hvImpl.2.1, addEqRange (σ := σ) τ _ rfl hvImpl.2.1, hPowLeJ_5]
    exact hle.trans (mul_le_mul_of_nonneg_left hLamIdentity_8 hε.le)
  · rw [addEqRange (σ := σ) τ _ rfl hvImpl.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hG0Impl)]

end MvPolynomialSmallAevalIsLeftData

end Corollaries.SumProduct

namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain
open scoped Classical

theorem matrixInProof_636 : NumberFieldHeightOneSpectrum_84 := by
  intro ε κ κ₁ K₁ hε hSubMemPow hκ₁ hK₁ hB R₀ K _ _ P A B C σ hBDistinct hCne dirInProof_15 muInProof hst q hq
  have hL : MatrixLogCondition := suppIdentityRefin
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (matrixInProof_18.iocLeB σ.A').w a = 1 := (matrixInProof_18.matrixInProof_213 hA).2
  have hsB : ∑ b ∈ B, (matrixInProof_18.iocLeB B).w b = 1 := (matrixInProof_18.matrixInProof_213 hBDistinct).2
  have hPowEqMatrix := MvPolynomialSmallAevalIsLeftData.matrixIdentity_762 (σ := σ) (B := B) (C := C)
  set μ₂ := (matrixInProof_18.iocLeB B).inlMemInr (matrixInProof_18.iocLeB C) with hμ₂
  have hMatrixIdentity_227 : μ₂.SuppCondition := matrixInProof_18.mulNonnegMatrix (matrixInProof_18.matrixInProof_213 hBDistinct) (matrixInProof_18.matrixInProof_213 hCne)
  set filterBoundFilter_4 : K → ℤ := fun a => filterBound_21 (σ.A'.filter (σ.lam.r a ·)) (valuationIdentity q) with filterBoundFilter
  set filterBoundFilter_3 : K → ℤ := fun c => filterBound_21 (C.filter (σ.mu.r c ·)) (valuationIdentity q) with filterBoundFilter_2
  have hSIdentity_3 : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (matrixInProof_18.iocLeB σ.A').arithmeticOrder (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (valuationIdentity q a - filterBoundFilter_4 a)) ≤
        (matrixInProof_18.iocLeB σ.A').arithmeticOrder fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => matrixEqL σ.A' σ.lam (valuationIdentity q) l s hs
  have hSIdentity_4 : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.arithmeticOrder (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuationIdentity q p.2 - filterBoundFilter_3 p.2)) ≤
        μ₂.arithmeticOrder fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.arithmeticOrder (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuationIdentity q p.2 - filterBoundFilter_3 p.2)) =
        (matrixInProof_18.iocLeB C).arithmeticOrder fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuationIdentity q c - filterBoundFilter_3 c) :=
      matrixInProof_18.matrixSumFilterGt _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuationIdentity q c - filterBoundFilter_3 c)
    have e₂ : μ₂.arithmeticOrder (fun p => Quotient.mk σ.mu p.2 = l) = (matrixInProof_18.iocLeB C).arithmeticOrder fun c => Quotient.mk σ.mu c = l :=
      matrixInProof_18.matrixSumFilterGt _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact matrixEqL C σ.mu (valuationIdentity q) l s hs
  have hNeInProof : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => dirInProof_15 (by rw [← h0]; exact hst.1.1 hx)
  have hDDistinct : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => muInProof (by rw [← h0]; exact hx)
  have hdetImpl : ((matrixInProof_18.iocLeB σ.A').inlMemInr μ₂).SuppCondition_2 σ.wxImpl
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, valuationIdentity q ω.1 - filterBoundFilter_4 ω.1 +
          (valuationIdentity q ω.2.2 - filterBoundFilter_3 ω.2.2))) := by
    rw [← hPowEqMatrix]
    intro ω hω ω' hScIdentity_4 h
    obtain ⟨ha, -, hc⟩ := MvPolynomialSmallAevalIsLeftData.matrixMemProductMem hω
    obtain ⟨ha', -, hc'⟩ := MvPolynomialSmallAevalIsLeftData.matrixMemProductMem hScIdentity_4
    simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have hordImpl : valuationIdentity q ω.1 + valuationIdentity q ω.2.2 = valuationIdentity q ω'.1 + valuationIdentity q ω'.2.2 := by
      rw [← orderIdentity_2 q (hNeInProof _ ha) (hDDistinct _ hc), ← orderIdentity_2 q (hNeInProof _ ha') (hDDistinct _ hc'), hz]
    have charZeroSubEqZero : filterBoundFilter_4 ω.1 = filterBoundFilter_4 ω'.1 := filterBoundIdentity σ.A' σ.lam (valuationIdentity q) (Quotient.exact hl)
    have hmcImpl : filterBoundFilter_3 ω.2.2 = filterBoundFilter_3 ω'.2.2 := filterBoundIdentity C σ.mu (valuationIdentity q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [charZeroSubEqZero, hmcImpl]
    linarith
  have hValuePos_53 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (matrixInProof_18.iocLeB σ.A').suppInProof (fun a => ρ < ((s * (valuationIdentity q a - filterBoundFilter_4 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (matrixInProof_18.iocLeB σ.A').suppInProof (fun a => ρ < ((s * (valuationIdentity q a - filterBoundFilter_4 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((matrixInProof_18.iocLeB σ.A').inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * (valuationIdentity q ω.1 - filterBoundFilter_4 ω.1) : ℤ) : ℝ)) σ.wxImpl := by
    intro s ρ _ _
    have h := MvPolynomialSmallAevalIsLeftData.bitIdentity hL hst muInProof hBDistinct hCne fun a => ρ < ((s * (valuationIdentity q a - filterBoundFilter_4 a) : ℤ) : ℝ)
    have e₁ : (σ.castGtNeSec B C).suppInProof (fun ω => ρ < ((s * (valuationIdentity q ω.1 - filterBoundFilter_4 ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (matrixInProof_18.iocLeB σ.A').suppInProof
          (fun a => ρ < ((s * (valuationIdentity q a - filterBoundFilter_4 a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [hPowEqMatrix]
      exact matrixInProof_18.corollariesSumProductGt_2 (matrixInProof_18.iocLeB σ.A') μ₂ hMatrixIdentity_227.2 (fun a => ρ < ((s * (valuationIdentity q a - filterBoundFilter_4 a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, hPowEqMatrix] at h
    exact h
  have hValuePos_56 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.suppInProof (fun p => ρ < ((s * (valuationIdentity q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.suppInProof (fun p => ρ < ((s * (valuationIdentity q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((matrixInProof_18.iocLeB σ.A').inlMemInr μ₂).suppInProof
            (fun ω => ρ < ((s * (valuationIdentity q ω.2.2 - filterBoundFilter_3 ω.2.2) : ℤ) : ℝ)) σ.wxImpl := by
    intro s ρ _ _
    have h := MvPolynomialSmallAevalIsLeftData.bitIdentity_2 hL hε hst hBDistinct hCne fun c => ρ < ((s * (valuationIdentity q c - filterBoundFilter_3 c) : ℤ) : ℝ)
    have e₁ : (σ.castGtNeSec B C).suppInProof (fun ω => ρ < ((s * (valuationIdentity q ω.2.2 - filterBoundFilter_3 ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.suppInProof
          (fun p => ρ < ((s * (valuationIdentity q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [hPowEqMatrix]
      exact matrixInProof_18.corollariesSumProductGt (matrixInProof_18.iocLeB σ.A') μ₂ hsA (fun p => ρ < ((s * (valuationIdentity q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, hPowEqMatrix] at h
    exact h
  rcases hB (matrixInProof_18.iocLeB σ.A') μ₂ (fun a => valuationIdentity q a - filterBoundFilter_4 a) (fun a => Quotient.mk σ.lam a)
      (fun p => valuationIdentity q p.2 - filterBoundFilter_3 p.2) (fun p => Quotient.mk σ.mu p.2) σ.wxImpl (matrixInProof_18.matrixInProof_213 hA) hMatrixIdentity_227
      hSIdentity_3 hSIdentity_4 hdetImpl hValuePos_53 hValuePos_56 with hzeroImpl | ⟨Δ, hΔ, hElimIdentity_3, hexpImpl⟩
  · exfalso
    have hpos : ∀ ω ∈ ((matrixInProof_18.iocLeB σ.A').inlMemInr μ₂).supp, 0 < ((matrixInProof_18.iocLeB σ.A').inlMemInr μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast hBDistinct.card_pos)) (one_div_pos.2 (by exact_mod_cast hCne.card_pos)))
    have hallImpl := matrixInProof_18.suppInProof_4 (matrixInProof_18.mulNonnegMatrix (matrixInProof_18.matrixInProof_213 hA) hMatrixIdentity_227) hpos hzeroImpl
    obtain ⟨b, hb⟩ := hBDistinct
    obtain ⟨c₀, hc₀⟩ := hCne
    obtain ⟨a₀, ha₀⟩ := hA
    have hOneStrictBound_4 : ∀ a ∈ σ.A', valuationIdentity q a = filterBoundFilter_4 a := fun a ha => by
      have h : valuationIdentity q a - filterBoundFilter_4 a = 0 :=
        (hallImpl (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have hLocGt : ∀ c ∈ C, valuationIdentity q c = filterBoundFilter_3 c := fun c hc => by
      have h : valuationIdentity q c - filterBoundFilter_3 c = 0 :=
        (hallImpl (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [MvPolynomialSmallAevalIsLeftData.heightOneSpectrum_21, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [hOneStrictBound_4 a ha, hOneStrictBound_4 a' ha']
        exact filterBoundIdentity σ.A' σ.lam (valuationIdentity q) hr
    · exact h fun c hc c' hc' hr => by
        rw [hLocGt c hc, hLocGt c' hc']
        exact filterBoundIdentity C σ.mu (valuationIdentity q) hr
  · refine ⟨Δ, filterBoundFilter_3, hΔ, fun c _ c' _ h => filterBoundIdentity C σ.mu (valuationIdentity q) h, ?_, ?_⟩
    · have e : (σ.castGtNeSec B C).suppInProof_3 (fun ω => |(valuationIdentity q ω.2.2 : ℝ) - (filterBoundFilter_3 ω.2.2 : ℝ)|) =
          μ₂.suppInProof_3 fun p => |((valuationIdentity q p.2 - filterBoundFilter_3 p.2 : ℤ) : ℝ)| := by
        rw [hPowEqMatrix]
        refine (matrixInProof_18.matrixSumProductRightGt (matrixInProof_18.iocLeB σ.A') μ₂ hsA fun p => |(valuationIdentity q p.2 : ℝ) - (filterBoundFilter_3 p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have hClosedBallMembership : 0 ≤ (matrixInProof_18.iocLeB σ.A').suppInProof_3 fun a => |((valuationIdentity q a - filterBoundFilter_4 a : ℤ) : ℝ)| :=
        matrixInProof_18.valueNonneg_294 (matrixInProof_18.matrixInProof_213 hA) fun _ => abs_nonneg _
      have hRingOfIntegersIdentity : (matrixInProof_18.iocLeB σ.A').suppInProof_3 (fun a => |((valuationIdentity q a - filterBoundFilter_4 a : ℤ) : ℝ)|) +
          μ₂.suppInProof_3 (fun p => |((valuationIdentity q p.2 - filterBoundFilter_3 p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := hexpImpl
      rw [e]
      linarith
    · rw [hPowEqMatrix]
      refine hElimIdentity_3.trans (le_of_eq (matrixInProof_18.unfoldFilterCongrEq _ fun p hp => ?_))
      have hw : σ.wxImpl p.1 = σ.wxImpl p.2 := by simp only [matrixInProof_18.mvPolynomialIffAeval_2, mem_filter] at hp; exact hp.2
      have hm : filterBoundFilter_3 p.1.2.2 = filterBoundFilter_3 p.2.2.2 :=
        filterBoundIdentity C σ.mu (valuationIdentity q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |valuationIdentity q p.1.2.2 - filterBoundFilter_3 p.1.2.2 - (valuationIdentity q p.2.2.2 - filterBoundFilter_3 p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]

end Corollaries.SumProduct.ExplicitConstantsForm
