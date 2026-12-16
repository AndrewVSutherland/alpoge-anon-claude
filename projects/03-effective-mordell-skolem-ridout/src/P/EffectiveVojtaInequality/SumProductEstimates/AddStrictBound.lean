module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.MatrixConditionNumberFieldCondition.SumProductRightMkAddTheory
open Finset Real NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Laws
variable {Ω Ω₁ Ω₂ α β : Type}

private lemma suppIdentity_28 (μ : matrixInProof_18 Ω) (X : Ω → α) :
    μ.existsNeZeroInjective X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.arithmeticOrder fun ω' => X ω' = X ω) := by
  unfold matrixInProof_18.existsNeZeroInjective
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.arithmeticOrder fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.arithmeticOrder fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, matrixInProof_18.arithmeticOrder]
  ring

private lemma suppIdentitySumCongrEq (μ : matrixInProof_18 Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.existsNeZeroInjective X = μ.existsNeZeroInjective Y := by
  rw [suppIdentity_28, suppIdentity_28]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.arithmeticOrder fun ω' => X ω' = X ω) = μ.arithmeticOrder fun ω' => Y ω' = Y ω := by
    unfold matrixInProof_18.arithmeticOrder
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]

private lemma mulIdentityAndTrueGt (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₂ : μ₂.SuppCondition) (E : Ω₁ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => E ω.1) = μ₁.arithmeticOrder E := by
  unfold matrixInProof_18.arithmeticOrder matrixInProof_18.inlMemInr
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]

private lemma mulIdentityTrueAndGt (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) (E : Ω₂ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => E ω.2) = μ₂.arithmeticOrder E := by
  unfold matrixInProof_18.arithmeticOrder matrixInProof_18.inlMemInr
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]

private lemma matrixInProof_584 {s : Finset Ω} (hs : s.Nonempty) : (matrixInProof_18.iocLeB s).SuppCondition := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [matrixInProof_18.iocLeB], ?_⟩
  simp only [matrixInProof_18.iocLeB, sum_const, nsmul_eq_mul]
  field_simp

end Laws

private lemma huHcardIffSub {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    existsPresheafStalk P n x = existsPresheafStalk P n y ↔ ∀ q ∈ P, x - y ∈ SubringOrderCondition.addSubgroupInProof_16 q (n q) := by
  constructor
  · intro h q hq
    exact (SubringOrderCondition.addSubgroupIff_5 q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (SubringOrderCondition.addSubgroupIff_5 q n x y hq).2 (h q hq)
    · simp [existsPresheafStalk, hq]

private lemma updateIffAdd {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    existsPresheafStalk P (Function.update n q (n q + 1)) x = existsPresheafStalk P (Function.update n q (n q + 1)) y ↔
      existsPresheafStalk P n x = existsPresheafStalk P n y ∧ x - y ∈ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1) := by
  simp only [huHcardIffSub]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases hqqImpl : q' = q
    · rw [hqqImpl] at h1 ⊢
      simp only [Function.update_self] at h1
      exact SubringOrderCondition.addSubgroupBound q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne hqqImpl] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases hqqImpl : q' = q
    · rw [hqqImpl]
      simpa using h'
    · simpa [Function.update_of_ne hqqImpl] using h q' hq'

omit [NumberField K] in
private lemma subIff_56 (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma updateEqAdd_4 {Ω : Type} (μ : matrixInProof_18 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.suppInProof Z (fun ω => (S ω, existsPresheafStalk P n (Z ω))) -
        μ.suppInProof Z (fun ω => (S ω, existsPresheafStalk P (Function.update n q (n q + 1)) (Z ω))) =
      μ.suppInProof (fun ω => (Z ω : K ⧸ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1))) (fun ω => (S ω, existsPresheafStalk P n (Z ω))) := by
  have e1 : μ.existsNeZeroInjective (fun ω => (Z ω, (S ω, existsPresheafStalk P n (Z ω)))) =
      μ.existsNeZeroInjective (fun ω => (Z ω, (S ω, existsPresheafStalk P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine suppIdentitySumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.existsNeZeroInjective (fun ω => (S ω, existsPresheafStalk P (Function.update n q (n q + 1)) (Z ω))) =
      μ.existsNeZeroInjective (fun ω => ((Z ω : K ⧸ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1)), (S ω, existsPresheafStalk P n (Z ω)))) := by
    refine suppIdentitySumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, updateIffAdd n hq, subIff_56]
    tauto
  unfold matrixInProof_18.suppInProof
  rw [e1, e2]
  ring

private lemma updateEqAdd_3 {Ω : Type} (μ : matrixInProof_18 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.suppInProof Z (fun ω => existsPresheafStalk P n (Z ω)) -
        μ.suppInProof Z (fun ω => existsPresheafStalk P (Function.update n q (n q + 1)) (Z ω)) =
      μ.suppInProof (fun ω => (Z ω : K ⧸ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1))) (fun ω => existsPresheafStalk P n (Z ω)) := by
  have e1 : μ.existsNeZeroInjective (fun ω => (Z ω, existsPresheafStalk P n (Z ω))) =
      μ.existsNeZeroInjective (fun ω => (Z ω, existsPresheafStalk P (Function.update n q (n q + 1)) (Z ω))) := by
    refine suppIdentitySumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.existsNeZeroInjective (fun ω => existsPresheafStalk P (Function.update n q (n q + 1)) (Z ω)) =
      μ.existsNeZeroInjective (fun ω => ((Z ω : K ⧸ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1)), existsPresheafStalk P n (Z ω))) := by
    refine suppIdentitySumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, updateIffAdd n hq, subIff_56]
    tauto
  unfold matrixInProof_18.suppInProof
  rw [e1, e2]
  ring

private lemma matrixIdentity_762 (σ : MvPolynomialSmallAevalIsLeftData K) (B C : Finset K) :
    σ.castGtNeSec B C = (matrixInProof_18.iocLeB σ.A').inlMemInr (matrixInProof_18.iocLeB (B ×ˢ C)) := by
  simp only [MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, matrixInProof_18.inlMemInr]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem addStrictBound_6 {ε κ : ℝ} (hA : MatrixCondition_30 ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.IsAdmissibleCondition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)).arithmeticOrder
      fun p => p.1.1 - p.2.1 ∉ SubringOrderCondition.addSubgroupInProof_16 q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have hNeInProof : σ.A'.Nonempty := hV.2.1
  set S := SubringOrderCondition.addSubgroupInProof_16 q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (matrixInProof_18.iocLeB σ.A').SuppCondition := matrixInProof_584 hNeInProof
  have hP₂ : (matrixInProof_18.iocLeB (B ×ˢ C)).SuppCondition := matrixInProof_584 (hB.product hC)
  have hPowEqMatrix := matrixIdentity_762 σ B C
  have hdetImpl : ((matrixInProof_18.iocLeB σ.A').inlMemInr (matrixInProof_18.iocLeB (B ×ˢ C))).SuppCondition_2
      (fun ω : K × K × K => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1))
      (fun ω => (existsPresheafStalk P σ.n ω.1, existsPresheafStalk P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [huHcardIffSub] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have hElimIdentity_3 : (((matrixInProof_18.iocLeB σ.A').inlMemInr (matrixInProof_18.iocLeB (B ×ˢ C))).mvPolynomialIffAeval_2
      (fun ω : K × K × K => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1))).arithmeticOrder
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have logHeightLeFinrank : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, subIff_56]
    rw [logHeightLeFinrank, ← hPowEqMatrix]
    exact hle
  have locInProof_63 := hA (matrixInProof_18.iocLeB σ.A') (matrixInProof_18.iocLeB (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => existsPresheafStalk P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => existsPresheafStalk P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) hP₁ hP₂ hdetImpl hElimIdentity_3
  have t1 : (matrixInProof_18.iocLeB σ.A').suppInProof (fun a => (a : K ⧸ S)) (fun a => existsPresheafStalk P σ.n a) =
      (σ.castGtNeSec B C).suppInProof (fun ω => (ω.1 : K ⧸ S)) (fun ω => existsPresheafStalk P σ.n ω.1) := by
    rw [hPowEqMatrix]
    exact (SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _
      fun E => mulIdentityAndTrueGt _ _ hP₂ fun a : K => E ((a : K ⧸ S), existsPresheafStalk P σ.n a)).symm
  have t2 : (matrixInProof_18.iocLeB (B ×ˢ C)).suppInProof (fun p : K × K => (p.1 : K ⧸ S)) (fun p => existsPresheafStalk P σ.n p.1) =
      (σ.castGtNeSec B C).suppInProof (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => existsPresheafStalk P σ.n ω.2.1) := by
    rw [hPowEqMatrix]
    exact (SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _
      fun E => mulIdentityTrueAndGt _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), existsPresheafStalk P σ.n p.1)).symm
  rw [t1, t2, ← hPowEqMatrix] at locInProof_63
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((updateIffAdd σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hNeInProof.card_pos.ne'
    have spanUniv_33 : ∀ f : MvPolynomialSmallAevalIsLeftData K → ℝ, MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [MvPolynomialSmallAevalIsLeftData.eNNRealLeBall, hc]
    rw [spanUniv_33, spanUniv_33]
    have e1 := updateEqAdd_4 (σ.castGtNeSec B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := updateEqAdd_3 (σ.castGtNeSec B C) σ.n hq (fun ω : K × K × K => ω.1)
    have e3Impl := updateEqAdd_3 (σ.castGtNeSec B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : MvPolynomialSmallAevalIsLeftData.castGtNeSec B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.castGtNeSec B C := rfl
    rw [← hn', ← hS] at e1 e2 e3Impl
    have e2' := congrArg (fun t => ε * t) e2
    have e3' := congrArg (fun t => ε * t) e3Impl
    simp only [MvPolynomialSmallAevalIsLeftData.logInProof, MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity, hl]
    linarith

end Corollaries.SumProduct.MatrixConditionNumberFieldCondition.SumProductRightMkAddTheory
