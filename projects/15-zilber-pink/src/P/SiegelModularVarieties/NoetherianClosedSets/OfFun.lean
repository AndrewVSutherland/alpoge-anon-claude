import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

noncomputable section

namespace SiegelModularVarieties.F

open MvPolynomial Finset

section SubgroupCoreConditionCondition

variable {κ : Type}

private theorem mvPolynomialIdentity_5 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (s : ℂ) (x : κ → ℂ) : eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdegImpl]
  ring

private def aevalIdentity_19 (c₀ : κ) (F : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ i ∈ range (F.totalDegree + 1), MvPolynomial.X c₀ ^ (F.totalDegree - i) * homogeneousComponent i F

private theorem aevalIdentityIsHomogeneous_4 (c₀ : κ) (F : MvPolynomial κ ℂ) :
    (aevalIdentity_19 c₀ F).IsHomogeneous F.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) c₀ (F.totalDegree - i)).mul
    (homogeneousComponent_isHomogeneous i F)
  rwa [Nat.sub_add_cancel hi'] at this

private theorem evalIdentity_127 (c₀ : κ) (F : MvPolynomial κ ℂ) (s : ℂ) {y : κ → ℂ} (hy : y c₀ = 1) :
    eval (s • y) (aevalIdentity_19 c₀ F) = s ^ F.totalDegree * eval y F := by
  have hF : eval y F = ∑ i ∈ range (F.totalDegree + 1), eval y (homogeneousComponent i F) := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    rw [map_sum]
  rw [hF]
  simp only [aevalIdentity_19, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mvPolynomialIdentity_5 (homogeneousComponent_isHomogeneous i F), Pi.smul_apply, hy,
    smul_eq_mul, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

private theorem aevalIdentityMemP {c₀ : κ} {P : Ideal (MvPolynomial κ ℂ)}
    (h1 : MvPolynomial.X c₀ - 1 ∈ P) {F : MvPolynomial κ ℂ} (hF : F ∈ P) : aevalIdentity_19 c₀ F ∈ P := by
  have hdiff : aevalIdentity_19 c₀ F - F = ∑ i ∈ range (F.totalDegree + 1),
      (MvPolynomial.X c₀ ^ (F.totalDegree - i) - 1) * homogeneousComponent i F := by
    simp only [aevalIdentity_19, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
  have : aevalIdentity_19 c₀ F - F ∈ P := by
    rw [hdiff]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X c₀ : MvPolynomial κ ℂ) 1 (F.totalDegree - i)
    rw [one_pow] at hq
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  simpa using P.add_mem this hF

end SubgroupCoreConditionCondition

section EtaleCoordinates

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem mvPolynomialIff_38 {f : A → ℂ} : f ∈ isHomogeneousIdentity θ ↔ ∃ (k : ℕ) (P : MvPolynomial κ ℂ),
    P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ (Set.univ : Set ℂ)) ∧ f = fun τ => eval (θ τ) P :=
  Iff.rfl

private theorem evalMembership_17 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) :
    (fun τ => eval (θ τ) Q) ∈ isHomogeneousIdentity θ :=
  mvPolynomialIff_38.mpr ⟨k, Q, hQ, fun _ => Set.mem_univ _, rfl⟩

private theorem evalEqZero_174 {X : Set A} {P : Ideal (MvPolynomial κ ℂ)} {τ : A} :
    τ ∈ aevalIdentity_26 X θ P ↔ τ ∈ X ∧ ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0 :=
  Iff.rfl

private theorem closedIdentity_6 (X : Set A) {f : A → ℂ} (hf : f ∈ isHomogeneousIdentity θ) :
    ClosedImpl X (isHomogeneousIdentity θ) {τ ∈ X | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.mpr hf, by ext τ; simp⟩

private theorem wSubsetX_4 {X W : Set A} {𝓕 : Set (A → ℂ)} (hW : ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem smulApplySmulEqMulEq_9 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) :
    θ τ = θ τ c₀ • totalDegreeEqAeval θ c₀ τ := by
  funext c
  simp only [totalDegreeEqAeval, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem oneIdentity_273 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) : totalDegreeEqAeval θ c₀ τ c₀ = 1 :=
  div_self h

private theorem evalEqZero_96 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ} :
    F ∈ existsDifferentiableOnMetric θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (totalDegreeEqAeval θ c₀ τ) F = 0 := by
  simp only [existsDifferentiableOnMetric, mem_vanishingIdeal_iff, Set.mem_image, Set.mem_ofPred_eq, aeval_eq_eval]
  constructor
  · intro h τ hτ h0
    exact h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
  · rintro h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
    exact h τ hτ h0

private theorem evalEqZero_200 {c₀ : κ} {W : Set A} {Q : MvPolynomial κ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : Q ∈ existsDifferentiableOnMetric θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) Q = 0 := by
  rw [evalEqZero_96]
  refine forall₂_congr fun τ _ => imp_congr_right fun h0 => ?_
  rw [smulApplySmulEqMulEq_9 h0, mvPolynomialIdentity_5 hQ, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h0)]

private theorem fMembership_54 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ}
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) (aevalIdentity_19 c₀ F) = 0) : F ∈ existsDifferentiableOnMetric θ c₀ W := by
  rw [evalEqZero_96]
  intro τ hτ h0
  have := h τ hτ h0
  rw [smulApplySmulEqMulEq_9 h0, evalIdentity_127 _ _ _ (oneIdentity_273 h0)] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)

private theorem mvPolynomialMembership_64 (c₀ : κ) (W : Set A) :
    (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ existsDifferentiableOnMetric θ c₀ W := by
  rw [evalEqZero_96]
  intro τ _ h0
  simp [oneIdentity_273 h0]

private theorem valueEqZero_1006 {X W : Set A} {c₀ : κ} (hW : Subvariety X (isHomogeneousIdentity θ) W)
    (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) {f : A → ℂ} (hf : f ∈ isHomogeneousIdentity θ)
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → f τ = 0) : ∀ τ ∈ W, f τ = 0 := by
  have hX := wSubsetX_4 hW.1
  have hc0 : (fun τ => θ τ c₀) ∈ isHomogeneousIdentity θ := by
    simpa using evalMembership_17 (θ := θ) (isHomogeneous_X ℂ c₀)
  have hcov : W ⊆ {τ ∈ X | θ τ c₀ = 0} ∪ {τ ∈ X | f τ = 0} := by
    intro τ hτ
    by_cases h0 : θ τ c₀ = 0
    · exact Or.inl ⟨hX hτ, h0⟩
    · exact Or.inr ⟨hX hτ, h τ hτ h0⟩
  rcases hW.2.2 _ _ (closedIdentity_6 X hc0) (closedIdentity_6 X hf) hcov with h1 | h1
  · obtain ⟨τ, hτ, h0⟩ := hc
    exact absurd (h1 hτ).2 h0
  · exact fun τ hτ => (h1 hτ).2

end EtaleCoordinates

section Closure

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem closedCondition_18 (X Y : Set A) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hirr : ∀ f ∈ isHomogeneousIdentity θ, ∀ f' ∈ isHomogeneousIdentity θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) :
    Subvariety X (isHomogeneousIdentity θ) {τ ∈ X | ∀ f ∈ isHomogeneousIdentity θ, (∀ y ∈ Y, f y = 0) → f τ = 0} := by
  refine ⟨⟨{f | f ∈ isHomogeneousIdentity θ ∧ ∀ y ∈ Y, f y = 0}, fun f hf => hf.1, ?_⟩, ?_, ?_⟩
  · ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf => h f hf.1 hf.2⟩
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf hIdealIdentity_17 => h f ⟨hf, hIdealIdentity_17⟩⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYX hy, fun f _ h => h y hy⟩
  · rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩ hsub
    by_contra hNeInProof
    simp only [not_or, Set.not_subset] at hNeInProof
    obtain ⟨⟨τ₁, hτ₁, hn₁⟩, ⟨τ₂, hτ₂, hn₂⟩⟩ := hNeInProof
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hn₁ hn₂
    obtain ⟨f, hAlgebraMapEqAeval_2, hf⟩ := hn₁ hτ₁.1
    obtain ⟨f', hMemValuationSubringIff, hf'⟩ := hn₂ hτ₂.1
    have hIdealIdentity_17 : ¬ ∀ y ∈ Y, f y = 0 := fun h => hf (hτ₁.2 f (hT₁ hAlgebraMapEqAeval_2) h)
    have hHfIdentity_5 : ¬ ∀ y ∈ Y, f' y = 0 := fun h => hf' (hτ₂.2 f' (hT₂ hMemValuationSubringIff) h)
    refine (hirr f (hT₁ hAlgebraMapEqAeval_2) f' (hT₂ hMemValuationSubringIff) fun y hy => ?_).elim hIdealIdentity_17 hHfIdentity_5
    have hy' : y ∈ {τ ∈ X | ∀ f ∈ isHomogeneousIdentity θ, (∀ y ∈ Y, f y = 0) → f τ = 0} :=
      ⟨hYX hy, fun g _ hg => hg y hy⟩
    rcases hsub hy' with h | h
    · rw [h.2 f hAlgebraMapEqAeval_2, zero_mul]
    · rw [h.2 f' hMemValuationSubringIff, mul_zero]

private theorem zeroLocusMem {X W : Set A} (hW : ClosedImpl X (isHomogeneousIdentity θ) W) :
    {τ ∈ X | ∀ f ∈ isHomogeneousIdentity θ, (∀ y ∈ W, f y = 0) → f τ = 0} = W := by
  obtain ⟨T, hT, rfl⟩ := hW
  ext τ
  constructor
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f hf => h f (hT hf) fun y hy => hy.2 f hf⟩
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f _ hf => hf τ ⟨hτ, h⟩⟩

end Closure

section Model

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem isPrimeEqMvPolynomial {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ModelInProof X θ 𝒯) (c₀ : κ)
    {W : Set A} (hW : Subvariety X (isHomogeneousIdentity θ) W) (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    (existsDifferentiableOnMetric θ c₀ W).IsPrime ∧ aevalIdentity_26 X θ (existsDifferentiableOnMetric θ c₀ W) = W ∧
      ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ existsDifferentiableOnMetric θ c₀ W := by
  have hX := wSubsetX_4 hW.1
  have hvan : ∀ (Q : MvPolynomial κ ℂ) (k : ℕ), Q.IsHomogeneous k → Q ∈ existsDifferentiableOnMetric θ c₀ W →
      ∀ τ ∈ W, eval (θ τ) Q = 0 := fun Q k hQ hQa =>
    valueEqZero_1006 hW hc (evalMembership_17 hQ) ((evalEqZero_200 hQ).mp hQa)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, evalEqZero_96]
    obtain ⟨τ, hτ, h0⟩ := hc
    intro h
    simpa using h τ hτ h0
  · intro F G hFG
    have hFMemIntermediateField : (fun τ => θ τ c₀ * eval (θ τ) (aevalIdentity_19 c₀ F)) ∈ isHomogeneousIdentity θ := by
      simpa using evalMembership_17 (θ := θ) ((isHomogeneous_X ℂ c₀).mul (aevalIdentityIsHomogeneous_4 c₀ F))
    have hcov : W ⊆ {τ ∈ X | θ τ c₀ * eval (θ τ) (aevalIdentity_19 c₀ F) = 0} ∪
        {τ ∈ X | eval (θ τ) (aevalIdentity_19 c₀ G) = 0} := by
      intro τ hτ
      by_cases h0 : θ τ c₀ = 0
      · exact Or.inl ⟨hX hτ, by rw [h0, zero_mul]⟩
      · have h := (evalEqZero_96.mp hFG) τ hτ h0
        rw [map_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine Or.inl ⟨hX hτ, ?_⟩
          rw [smulApplySmulEqMulEq_9 h0, evalIdentity_127 _ _ _ (oneIdentity_273 h0), h, mul_zero, mul_zero]
        · refine Or.inr ⟨hX hτ, ?_⟩
          rw [smulApplySmulEqMulEq_9 h0, evalIdentity_127 _ _ _ (oneIdentity_273 h0), h, mul_zero]
    rcases hW.2.2 _ _ (closedIdentity_6 X hFMemIntermediateField) (closedIdentity_6 X (evalMembership_17 (aevalIdentityIsHomogeneous_4 c₀ G)))
      hcov with h1 | h1
    · exact Or.inl (fMembership_54 fun τ hτ h0 => (mul_eq_zero.mp (h1 hτ).2).resolve_left h0)
    · exact Or.inr (fMembership_54 fun τ hτ _ => (h1 hτ).2)
  · obtain ⟨T, hT, hWT⟩ := hW.1
    ext τ
    rw [evalEqZero_174]
    constructor
    · rintro ⟨hXMembership_2, hτ⟩
      rw [hWT]
      refine ⟨hXMembership_2, fun f hf => ?_⟩
      obtain ⟨k, Q, hQ, -, rfl⟩ := mvPolynomialIff_38.mp (hT hf)
      refine hτ Q ((evalEqZero_200 hQ).mpr fun τ' hτ' _ => ?_) k hQ
      rw [hWT] at hτ'
      exact hτ'.2 _ hf
    · intro hτ
      exact ⟨hX hτ, fun Q hQa k hQ => hvan Q k hQ hQa τ hτ⟩
  · obtain ⟨τ, hτ, h0⟩ := hc
    obtain ⟨T, hT, hχ⟩ := hM.aevalIdentity_3 τ (hX hτ)
    refine ⟨T, hT, fun h => hχ ?_⟩
    have := (evalEqZero_96.mp h) τ hτ h0
    simp only [map_prod, eval_X, totalDegreeEqAeval, Finset.prod_div_distrib, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by simp [h0])

private theorem mvPolynomialIdentity_571 [Fintype κ] {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ModelInProof X θ 𝒯) (c₀ : κ)
    (P : Ideal (MvPolynomial κ ℂ)) (hP : existsDifferentiableOnMetric θ c₀ X ≤ P) :
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ aevalIdentity_26 X θ P, θ τ c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      Subvariety X (isHomogeneousIdentity θ) (aevalIdentity_26 X θ P) ∧ existsDifferentiableOnMetric θ c₀ (aevalIdentity_26 X θ P) = P) := by
  have h1 : MvPolynomial.X c₀ - 1 ∈ P := hP (mvPolynomialMembership_64 c₀ X)
  have himgImpl : ∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ aevalIdentity_26 X θ P, θ τ c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ τ = x := by
    intro x hx hT
    have hzeroImpl : ∀ F ∈ P, eval x F = 0 := fun F hF => by
      simpa [aeval_eq_eval] using hx F hF
    have hxc : x c₀ = 1 := by
      have := hzeroImpl _ h1
      simp only [map_sub, eval_X, map_one] at this
      exact sub_eq_zero.mp this
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc
    obtain ⟨τ, hτ, s, hs, hxs⟩ := hM.image x hx0 hT fun k Q hQ hQLeX =>
      hzeroImpl Q (hP ((evalEqZero_200 hQ).mpr fun τ hτ _ => hQLeX τ hτ))
    have hscImpl : s * θ τ c₀ = 1 := by
      rw [hxs] at hxc
      simpa using hxc
    have h0 : θ τ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one hscImpl
    refine ⟨τ, evalEqZero_174.mpr ⟨hτ, fun Q hQ k hk => ?_⟩, h0, ?_⟩
    · have := hzeroImpl Q hQ
      rw [hxs, mvPolynomialIdentity_5 hk] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs)
    · funext c
      simp only [totalDegreeEqAeval, hxs, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h0]
      linear_combination (-θ τ c) * hscImpl
  refine ⟨himgImpl, fun primeInProof_32 ⟨T, hT, hχ⟩ => ?_⟩
  have hzlImpl : ∀ τ ∈ aevalIdentity_26 X θ P, θ τ c₀ ≠ 0 → ∀ F ∈ P, eval (totalDegreeEqAeval θ c₀ τ) F = 0 := by
    intro τ hτ h0 F hF
    have := (evalEqZero_174.mp hτ).2 _ (aevalIdentityMemP h1 hF) _ (aevalIdentityIsHomogeneous_4 c₀ F)
    rw [smulApplySmulEqMulEq_9 h0, evalIdentity_127 _ _ _ (oneIdentity_273 h0)] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  have hradImpl : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
    have := primeInProof_32
    exact IsPrime.vanishingIdeal_zeroLocus P
  have haff : existsDifferentiableOnMetric θ c₀ (aevalIdentity_26 X θ P) = P := by
    refine le_antisymm (fun F hF => ?_) fun F hF => evalEqZero_96.mpr fun τ hτ h0 => hzlImpl τ hτ h0 F hF
    have hmem : F * ∏ i ∈ T, MvPolynomial.X i ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval, map_mul]
      by_cases hx0 : ∏ i ∈ T, x i = 0
      · simp [map_prod, hx0]
      · obtain ⟨τ, hτ, h0, rfl⟩ := himgImpl x hx ⟨T, hT, hx0⟩
        rw [evalEqZero_96.mp hF τ hτ h0, zero_mul]
    rw [hradImpl] at hmem
    exact (primeInProof_32.mem_or_mem hmem).resolve_right hχ
  refine ⟨?_, haff⟩
  have hclosed : ClosedImpl X (isHomogeneousIdentity θ) (aevalIdentity_26 X θ P) := by
    refine ⟨{f | ∃ Q ∈ P, ∃ k, Q.IsHomogeneous k ∧ f = fun τ => eval (θ τ) Q}, ?_, ?_⟩
    · rintro f ⟨Q, -, k, hk, rfl⟩
      exact evalMembership_17 hk
    · ext τ
      rw [evalEqZero_174]
      constructor
      · rintro ⟨hτ, h⟩
        refine ⟨hτ, ?_⟩
        rintro f ⟨Q, hQ, k, hk, rfl⟩
        exact h Q hQ k hk
      · rintro ⟨hτ, h⟩
        exact ⟨hτ, fun Q hQ k hk => h _ ⟨Q, hQ, k, hk, rfl⟩⟩
  have hNeInProof : (aevalIdentity_26 X θ P).Nonempty := by
    have : ∏ i ∈ T, MvPolynomial.X i ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by rwa [hradImpl]
    simp only [mem_vanishingIdeal_iff, not_forall] at this
    obtain ⟨x, hx, hAlgebraMapIdentity_29⟩ := this
    rw [aeval_eq_eval] at hAlgebraMapIdentity_29
    simp only [map_prod, eval_X] at hAlgebraMapIdentity_29
    obtain ⟨τ, hτ, -⟩ := himgImpl x hx ⟨T, hT, hAlgebraMapIdentity_29⟩
    exact ⟨τ, hτ⟩
  rw [← zeroLocusMem hclosed]
  refine closedCondition_18 X _ (wSubsetX_4 hclosed) hNeInProof ?_
  intro f hf f' hf' hff'
  obtain ⟨k, F, hF, -, rfl⟩ := mvPolynomialIff_38.mp hf
  obtain ⟨k', G, hG, -, rfl⟩ := mvPolynomialIff_38.mp hf'
  have hFG : F * G ∈ P := by
    rw [← haff, evalEqZero_200 (hF.mul hG)]
    intro τ hτ _
    simpa using hff' τ hτ
  rcases primeInProof_32.mem_or_mem hFG with h | h
  · exact Or.inl fun τ hτ => (evalEqZero_174.mp hτ).2 F h k hF
  · exact Or.inr fun τ hτ => (evalEqZero_174.mp hτ).2 G h k' hG

end Model

end SiegelModularVarieties.F

theorem SiegelModularVarieties.F.ofFunInProof : SiegelModularVarieties.F.ModelClosedConditionCondition_2 := by
  intro A κ _ X θ 𝒯 hM
  exact ⟨fun Y hYX hY hirr => SiegelModularVarieties.F.closedCondition_18 X Y hYX hY hirr, fun c₀ =>
    ⟨fun W hW hc => SiegelModularVarieties.F.isPrimeEqMvPolynomial hM c₀ hW hc, fun P hP => SiegelModularVarieties.F.mvPolynomialIdentity_571 hM c₀ P hP⟩⟩
