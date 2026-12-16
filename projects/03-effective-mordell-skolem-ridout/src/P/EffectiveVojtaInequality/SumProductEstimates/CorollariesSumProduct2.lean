module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt
public import P.EffectiveVojtaInequality.SumProductEstimates.MulEdivAddEmodHeightOneSpectrum
public import P.EffectiveVojtaInequality.SumProductEstimates.MatrixIdentity
public import P.EffectiveVojtaInequality.SumProductEstimates.ANotMemNil
public import P.EffectiveVojtaInequality.SumProductEstimates.UpdateLtLog
public import P.EffectiveVojtaInequality.SumProductEstimates.LinarEq
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ProductSubsetProductCardSdiffAddTheory
open Finset Real NumberField IsDedekindDomain SubringOrderCondition MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma updateIffAddSubgroup {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    existsPresheafStalk P (Function.update n q (n q + g)) a = existsPresheafStalk P (Function.update n q (n q + g)) a' ↔
      existsPresheafStalk P n a = existsPresheafStalk P n a' ∧ a - a' ∈ addSubgroupInProof_16 q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨UnionSdiffOfSubsetATheory.corollariesSumProductEq P hle h, ?_⟩
    have h' := congrFun h q
    rw [addSubgroupIff_5 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [addSubgroupIff_5 q' _ a a' hq']
      by_cases hqqImpl : q' = q
      · subst hqqImpl; simpa using h'
      · have := congrFun h q'
        rw [addSubgroupIff_5 q' _ a a' hq'] at this
        simpa [Function.update_of_ne hqqImpl] using this
    · simp [existsPresheafStalk, hq']

private lemma subIff_38 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    addSubgroupInProof_21 q k x = addSubgroupInProof_21 q k y ↔ x - y ∈ addSubgroupInProof_16 q k := by
  constructor
  · intro h
    have hx : x ∈ addSubgroupInProof_21 q k x := by simp [addSubgroupInProof_21]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [addSubgroupInProof_21, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (addSubgroupInProof_16 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (addSubgroupInProof_16 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

section Laws
variable {Ω α β : Type}

private lemma logNonneg_86 (hL : MatrixLogCondition) (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.suppInProof X Y - μ.suppInProof X (fun ω => (Y ω, Z ω)) ∧
      μ.suppInProof X Y - μ.suppInProof X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have hdetImpl : μ.SuppCondition_2 (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hdetImpl
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have hMulMemAdjoin := InjEqLeAntisymmTheory.unfoldMatrixGt μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have hZImpl := (hL μ Z Y Y hμ).2.1
  have differentiableOnEqExp := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have hLogIdentity_3 := differentiableOnEqExp.trans (key _)
  have e : μ.suppInProof X Y - μ.suppInProof X (fun ω => (Y ω, Z ω)) =
      μ.suppInProof Z Y - μ.suppInProof Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith

def corollariesSumProduct_2 (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)

private lemma matrixIdentity_1193 (s t u : Finset Ω) (htsImpl : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (matrixInProof_18.iocLeB t).suppInProof X Y + (#u / #s : ℝ) * (matrixInProof_18.iocLeB u).suppInProof X Y =
      (matrixInProof_18.iocLeB s).suppInProof X (fun ω => (Y ω, corollariesSumProduct_2 t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (DecideEqFalseIffNotNegMulLogMulTheory.matrixIdentity_789 s t htsImpl X Y).symm

end Laws

omit [Field K] [NumberField K] in
private lemma corollariesSumProductGt {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (matrixInProof_18.iocLeB (A₁ ×ˢ B ×ˢ C)).suppInProof (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (matrixInProof_18.iocLeB B).suppInProof X Y := by
  refine SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E => ?_
  rw [SndSwapFstSwapTheory.matrixEqFilter, SndSwapFstSwapTheory.matrixEqFilter]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      #A₁ * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp


theorem liftLeLog_2 (hE : MatrixLogCondition) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => addSubgroupInProof_21 q (σ.n q + lift Δ) a = x₀ (existsPresheafStalk P σ.n a))) :
    (σ.castGtNeSec B C).suppInProof (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have hvImpl := hst.1
  have hA' : σ.A'.Nonempty := hvImpl.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, analyticAtEqEval]; omega
  set g := lift Δ with hgdef
  set A₁ := σ.A'.filter fun a => addSubgroupInProof_21 q (σ.n q + g) a = x₀ (existsPresheafStalk P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have hHAIdentity : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have hAbsOfPos : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ hHAIdentity) hx₀
    exact_mod_cast this
  have hstepImpl := UnionSdiffOfSubsetATheory.lamInProof_52 P A C σ hvImpl (filter_subset _ _) hAbsOfPos hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have htsImpl : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hAEqLeTrans : (#σ.A' : ℝ) ≠ 0 := hHAIdentity.ne'
  have hCardProduct : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hCardProduct_2 : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (matrixInProof_18.iocLeB s).SuppCondition := MkAddFilterTrueOfMemTheory.matrixInProof_213 (hA'.product (hB.product hC))
  have hμt : (matrixInProof_18.iocLeB t).SuppCondition := MkAddFilterTrueOfMemTheory.matrixInProof_213 (hAbsOfPos.product (hB.product hC))
  have addEqRange : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (matrixInProof_18.iocLeB t).suppInProof X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (matrixInProof_18.iocLeB ((σ.A' \ A₁) ×ˢ B ×ˢ C)).suppInProof X Y =
      (matrixInProof_18.iocLeB s).suppInProof X (fun ω => (Y ω, corollariesSumProduct_2 t ω)) := by
    intro α β X Y
    rw [← matrixIdentity_1193 s t u htsImpl hu' X Y, hCardProduct, hCardProduct_2]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, existsPresheafStalk P σ.n a = existsPresheafStalk P σ.n a' → existsPresheafStalk P n' a = existsPresheafStalk P n' a' := by
    intro a ha a' ha' h
    rw [hn', updateIffAddSubgroup σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← subIff_38, h1, h2, h]
  have hdetImpl : ∀ {γ : Type} (S : K × K × K → γ),
      (matrixInProof_18.iocLeB t).suppInProof (fun ω => ω.1) (fun ω => (S ω, existsPresheafStalk P n' ω.1)) =
        (matrixInProof_18.iocLeB t).suppInProof (fun ω => ω.1) (fun ω => (S ω, existsPresheafStalk P σ.n ω.1)) := by
    intro γ S
    refine InjEqLeAntisymmTheory.leAntisymmEq_2 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' hScIdentity_4 h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, UnionSdiffOfSubsetATheory.corollariesSumProductEq P hnn h.2⟩
    · intro ω hω ω' hScIdentity_4 h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 hScIdentity_4).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (matrixInProof_18.iocLeB t).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P n' ω.1) =
      (matrixInProof_18.iocLeB t).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) := by
    refine InjEqLeAntisymmTheory.leAntisymmEq_2 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' hScIdentity_4 h
      exact UnionSdiffOfSubsetATheory.corollariesSumProductEq P hnn h
    · intro ω hω ω' hScIdentity_4 h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 hScIdentity_4).1 h
  have hLogNonneg_2 : σ.logInProof P B C - MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (MvPolynomialSmallAevalIsLeftData.logInProof P B C) =
      ((matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) -
        (matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1), corollariesSumProduct_2 t ω))) +
      ((matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), corollariesSumProduct_2 t ω))) := by
    rw [← addEqRange, ← addEqRange]
    simp only [MvPolynomialSmallAevalIsLeftData.eNNRealLeBall, MvPolynomialSmallAevalIsLeftData.logInProof, MvPolynomialSmallAevalIsLeftData.castGtNeSec]
    rw [hdetImpl (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := logNonneg_86 hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) (corollariesSumProduct_2 t)
  have hb2 := logNonneg_86 hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (corollariesSumProduct_2 t)
  have hSphereMembership := MulNonposOfNonnegOfNonposCardPosTheory.mulLeLog_11 P A B C σ _ _ ε hε.le hstepImpl hnc (by rw [hLogNonneg_2]; linarith)
  rw [hLogNonneg_2] at hSphereMembership
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have hLamIdentity_8 : σ.contDiffAtIdentity P B C - MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity P B C) =
      ((matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) -
        (matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1) (fun ω => (existsPresheafStalk P σ.n ω.1, corollariesSumProduct_2 t ω))) +
      ((matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) -
        (t₁ * (matrixInProof_18.iocLeB t).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P n' ω.2.1) +
          t₂ * (matrixInProof_18.iocLeB u).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1))) +
      ((matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, corollariesSumProduct_2 t ω))) +
      ((matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, corollariesSumProduct_2 t ω))) +
      ((matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (matrixInProof_18.iocLeB s).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), corollariesSumProduct_2 t ω))) := by
    rw [← addEqRange, ← addEqRange, ← addEqRange, ← addEqRange]
    simp only [MvPolynomialSmallAevalIsLeftData.eNNRealLeBall, MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity, MvPolynomialSmallAevalIsLeftData.castGtNeSec]
    rw [hdet']
    ring
  have hc1 := logNonneg_86 hE _ hμ (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) (corollariesSumProduct_2 t)
  have hc3 := logNonneg_86 hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (corollariesSumProduct_2 t)
  have hc4Impl := logNonneg_86 hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (corollariesSumProduct_2 t)
  have complexInProof_9 := logNonneg_86 hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (corollariesSumProduct_2 t)
  have comapIdentityIdentity_36 := corollariesSumProductGt σ.A' B C hA' hC (fun b => b) (fun b => existsPresheafStalk P σ.n b)
  have hIsNilpotentEqSub := corollariesSumProductGt A₁ B C hAbsOfPos hC (fun b => b) (fun b => existsPresheafStalk P n' b)
  have logInProof_5 := corollariesSumProductGt σ.A' B C hA' hC (fun b => addSubgroupInProof_21 q (σ.n q + g) b) (fun b => existsPresheafStalk P σ.n b)
  have hMatrixIdentity_153 : t₂ * (matrixInProof_18.iocLeB u).suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) =
      t₂ * (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => existsPresheafStalk P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | hNeInProof
    · simp [ht₂, he]
    · rw [corollariesSumProductGt (σ.A' \ A₁) B C hNeInProof hC (fun b => b) (fun b => existsPresheafStalk P σ.n b)]
  have hμB : (matrixInProof_18.iocLeB B).SuppCondition := MkAddFilterTrueOfMemTheory.matrixInProof_213 hB
  have hMatrixGt_5 : (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => existsPresheafStalk P σ.n b) -
      (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => existsPresheafStalk P n' b) =
      (matrixInProof_18.iocLeB B).suppInProof (fun b => addSubgroupInProof_21 q (σ.n q + g) b) (fun b => existsPresheafStalk P σ.n b) := by
    have c1 := (hE (matrixInProof_18.iocLeB B) (fun b => b) (fun b => existsPresheafStalk P σ.n b) (fun b => addSubgroupInProof_21 q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (matrixInProof_18.iocLeB B) (fun b => addSubgroupInProof_21 q (σ.n q + g) b) (fun b => existsPresheafStalk P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (matrixInProof_18.iocLeB B) (fun b => addSubgroupInProof_21 q (σ.n q + g) b) (fun b => (existsPresheafStalk P σ.n b, b))
      (fun b => addSubgroupInProof_21 q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have equivPerm := InjEqLeAntisymmTheory.unfoldMatrixGt (matrixInProof_18.iocLeB B) (fun b => b) (fun b => addSubgroupInProof_21 q (σ.n q + g) b)
      (fun b => existsPresheafStalk P σ.n b)
    have cg : (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => (existsPresheafStalk P σ.n b, addSubgroupInProof_21 q (σ.n q + g) b)) =
        (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => existsPresheafStalk P n' b) := by
      refine InjEqLeAntisymmTheory.leAntisymmEq_2 hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', updateIffAddSubgroup σ.n hq hg]
        exact ⟨h.1, (subIff_38 q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', updateIffAddSubgroup σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (subIff_38 q _ b b').2 h.2⟩
    linarith
  have hAddIdentity_156 : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq hAEqLeTrans]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => addSubgroupInProof_21 q (σ.n q + g) a = x₀ (existsPresheafStalk P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have hH0 := (hE (matrixInProof_18.iocLeB B) (fun b => addSubgroupInProof_21 q (σ.n q + g) b) (fun b => existsPresheafStalk P σ.n b)
    (fun b => b) hμB).1
  have ht1Impl : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ hHAIdentity]; exact hx₀
  show (matrixInProof_18.iocLeB s).suppInProof (fun ω => addSubgroupInProof_21 q (σ.n q + g) ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) ≤ _
  rw [logInProof_5]
  rw [hLamIdentity_8, hMatrixIdentity_153, hIsNilpotentEqSub, comapIdentityIdentity_36] at hSphereMembership
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (matrixInProof_18.iocLeB B).suppInProof (fun b => addSubgroupInProof_21 q (σ.n q + g) b) (fun b => existsPresheafStalk P σ.n b)
  have htermImpl : t₁ * H ≤ (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => existsPresheafStalk P σ.n b) -
      (t₁ * (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => existsPresheafStalk P n' b) +
        t₂ * (matrixInProof_18.iocLeB B).suppInProof (fun b => b) (fun b => existsPresheafStalk P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← hMatrixGt_5]
    ring_nf
    linarith
  have hMulEqMulLeMulOfNonnegRight_14 : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right ht1Impl hH0
  nlinarith [hc1.1, hc3.1, hc4Impl.1, complexInProof_9.1, hb1.2, hb2.2]

end Corollaries.SumProduct.ProductSubsetProductCardSdiffAddTheory
