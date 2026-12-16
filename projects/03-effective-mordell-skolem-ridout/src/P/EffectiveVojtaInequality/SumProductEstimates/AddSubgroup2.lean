module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.ANotMemNil
public import P.EffectiveVojtaInequality.SumProductEstimates.UpdateLtLog
public import P.EffectiveVojtaInequality.SumProductEstimates.LinarEq
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt
public import P.EffectiveVojtaInequality.SumProductEstimates.ExistsSupp2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.MkAddFilterTrueOfMemTheory
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))

theorem updateIffAddSubgroup_2 (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    existsPresheafStalk P (Function.update n q (n q + 1)) a = existsPresheafStalk P (Function.update n q (n q + 1)) a' ↔
      existsPresheafStalk P n a = existsPresheafStalk P n a' ∧ a - a' ∈ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨UnionSdiffOfSubsetATheory.corollariesSumProductEq P hle h, ?_⟩
    have h' := congrFun h q
    rw [SubringOrderCondition.addSubgroupIff_5 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [SubringOrderCondition.addSubgroupIff_5 q' _ a a' hq']
      by_cases hqqImpl : q' = q
      · subst hqqImpl
        simpa using hx
      · have h' := congrFun h q'
        rw [SubringOrderCondition.addSubgroupIff_5 q' _ a a' hq'] at h'
        simpa [Function.update_of_ne hqqImpl] using h'
    · simp [existsPresheafStalk, hq']

theorem subIdentity_183 (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : existsPresheafStalk P n a = existsPresheafStalk P n a') :
    existsPresheafStalk P n (s - a) = existsPresheafStalk P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [SubringOrderCondition.addSubgroupIff_5 q _ _ _ hq]
    have h' := congrFun h q
    rw [SubringOrderCondition.addSubgroupIff_5 q _ a a' hq] at h'
    have := (SubringOrderCondition.addSubgroupInProof_16 q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [existsPresheafStalk, hq]

abbrev addSubgroupInProof_55 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1) :=
  QuotientAddGroup.mk a

theorem addSubgroupIff_18 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    addSubgroupInProof_55 n q a = addSubgroupInProof_55 n q a' ↔ a - a' ∈ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1) := by
  rw [addSubgroupInProof_55, addSubgroupInProof_55, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (SubringOrderCondition.addSubgroupInProof_16 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (SubringOrderCondition.addSubgroupInProof_16 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this

theorem updateEqAddSubgroup {Ω β : Type} (hL : MatrixLogCondition) {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.suppInProof a (fun ω => (Y₀ ω, existsPresheafStalk P n (a ω))) -
        μ.suppInProof a (fun ω => (Y₀ ω, existsPresheafStalk P (Function.update n q (n q + 1)) (a ω))) =
      μ.suppInProof (fun ω => addSubgroupInProof_55 n q (a ω)) (fun ω => (Y₀ ω, existsPresheafStalk P n (a ω))) := by
  set x : Ω → K ⧸ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1) := fun ω => addSubgroupInProof_55 n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, existsPresheafStalk P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, existsPresheafStalk P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.suppInProof a Y = μ.suppInProof (fun ω => (a ω, x ω)) Y := by
    refine InjEqLeAntisymmTheory.linarEq hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.suppInProof a (fun ω => (Y ω, x ω)) = μ.suppInProof a Y' := by
    refine InjEqLeAntisymmTheory.leAntisymmEq_2 hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (updateIffAddSubgroup_2 P n hq _ _).2 ⟨h.1.2, (addSubgroupIff_18 n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (updateIffAddSubgroup_2 P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (addSubgroupIff_18 n q _ _).2 hr.2⟩
  linarith

theorem matrixInProof_213 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (matrixInProof_18.iocLeB s).SuppCondition := by
  refine ⟨fun _ => by simp [matrixInProof_18.iocLeB], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [matrixInProof_18.iocLeB, this]

theorem mulIdentityAndTrueGt {Ω₁ Ω₂ : Type} (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₂ : μ₂.SuppCondition) (E : Ω₁ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => E ω.1) = μ₁.arithmeticOrder E := by
  rw [SumEqZeroIffOfNonposSumProductTheory.suppIdentity_6]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]

theorem mulIdentityTrueAndGt {Ω₁ Ω₂ : Type} (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) (E : Ω₂ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => E ω.2) = μ₂.arithmeticOrder E := by
  rw [SumEqZeroIffOfNonposSumProductTheory.suppIdentity_6]
  unfold matrixInProof_18.arithmeticOrder
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]

theorem extIffGt {Ω α β : Type} (hL : MatrixLogCondition) {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β) :
    μ.suppInProof X Y = μ.suppInProof X (fun ω => ((), Y ω)) :=
  InjEqLeAntisymmTheory.leAntisymmEq_2 hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

theorem matrixStrictBound_2 (hL : MatrixLogCondition) {ε κ κ' : ℝ} (hA : MatrixCondition_30 ε κ) (A B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K)
    (R₀ : ℕ) (hσ : σ.IsAdmissibleCondition P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((matrixInProof_18.iocLeB σ.A').inlMemInr (matrixInProof_18.iocLeB B)).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2, existsPresheafStalk P σ.n ω.1)).arithmeticOrder
      fun p => p.1.1 - p.2.1 ∉ SubringOrderCondition.addSubgroupInProof_16 q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := matrixInProof_18.iocLeB σ.A'
  set μ₂ := matrixInProof_18.iocLeB B
  set L := matrixInProof_18.iocLeB (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.SuppCondition := matrixInProof_213 hσ.1.2.1
  have h₂ : μ₂.SuppCondition := matrixInProof_213 hB
  have primeInProof_32 : (μ₁.inlMemInr μ₂).SuppCondition := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun _ => True)
    simp only [matrixInProof_18.arithmeticOrder, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have hMatrixIdentity_34 : L.SuppCondition := matrixInProof_213 (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, existsPresheafStalk P n ω.1) with hW
  set x : K → K ⧸ SubringOrderCondition.addSubgroupInProof_16 q (n q + 1) := addSubgroupInProof_55 n q with hx
  have hlt := MulNonposOfNonnegOfNonposCardPosTheory.updateLtLog P A B C σ ε κ' R₀ hσ hq
  have hPowLeJ_5 : σ.logInProof P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : MvPolynomialSmallAevalIsLeftData K).logInProof P B C =
      (μ₁.inlMemInr μ₂).suppInProof (fun ω => x ω.1) W := by
    have e₁ : L.suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P n ω.1)) =
        (μ₁.inlMemInr μ₂).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2, existsPresheafStalk P n ω.1)) :=
      SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.matrixIdentity_564 σ.A' B C hC fun differentiableOnIdentity => E (differentiableOnIdentity.1, (differentiableOnIdentity.1 + differentiableOnIdentity.2, existsPresheafStalk P n differentiableOnIdentity.1))
    have e₂ : L.suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P n' ω.1)) =
        (μ₁.inlMemInr μ₂).suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2, existsPresheafStalk P n' ω.1)) :=
      SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.matrixIdentity_564 σ.A' B C hC fun differentiableOnIdentity => E (differentiableOnIdentity.1, (differentiableOnIdentity.1 + differentiableOnIdentity.2, existsPresheafStalk P n' differentiableOnIdentity.1))
    have e₃ := updateEqAddSubgroup P hL primeInProof_32 n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [MvPolynomialSmallAevalIsLeftData.logInProof, MvPolynomialSmallAevalIsLeftData.castGtNeSec]
    linarith
  have hLamIdentity_8 : σ.contDiffAtIdentity P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : MvPolynomialSmallAevalIsLeftData K).contDiffAtIdentity P B C =
      μ₁.suppInProof x (existsPresheafStalk P n) + μ₂.suppInProof x (existsPresheafStalk P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P m ω.1) = μ₁.suppInProof (fun a => a) (existsPresheafStalk P m) :=
      fun m => SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E => by
        rw [SndSwapFstSwapTheory.matrixIdentity_564 σ.A' B C hC fun differentiableOnIdentity => E (differentiableOnIdentity.1, existsPresheafStalk P m differentiableOnIdentity.1)]
        exact mulIdentityAndTrueGt μ₁ μ₂ h₂ fun a => E (a, existsPresheafStalk P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P m ω.2.1) = μ₂.suppInProof (fun b => b) (existsPresheafStalk P m) :=
      fun m => SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E => by
        rw [SndSwapFstSwapTheory.matrixIdentity_564 σ.A' B C hC fun differentiableOnIdentity => E (differentiableOnIdentity.2, existsPresheafStalk P m differentiableOnIdentity.2)]
        exact mulIdentityTrueAndGt μ₁ μ₂ h₁ fun b => E (b, existsPresheafStalk P m b)
    have singleIdentity := updateEqAddSubgroup P hL h₁ n hq (fun a => a) (fun _ => ())
    have evalIdentity := updateEqAddSubgroup P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← extIffGt hL h₁, ← extIffGt hL h₁, ← extIffGt hL h₁] at singleIdentity
    rw [← extIffGt hL h₂, ← extIffGt hL h₂, ← extIffGt hL h₂] at evalIdentity
    simp only [MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity, MvPolynomialSmallAevalIsLeftData.castGtNeSec]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have hdetImpl : (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (existsPresheafStalk P n ω.1, existsPresheafStalk P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : existsPresheafStalk P n ω.2 = existsPresheafStalk P n ω'.2 := by
      rw [hb, hb', h.1]
      exact subIdentity_183 P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, addSubgroupInProof_55, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have logHeightLeFinrank : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ SubringOrderCondition.addSubgroupInProof_16 q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, addSubgroupIff_18])
  by_contra hle
  push Not at hle
  rw [← logHeightLeFinrank] at hle
  have locInProof_63 := hA μ₁ μ₂ x (existsPresheafStalk P n) x (existsPresheafStalk P n) W h₁ h₂ hdetImpl hle
  rw [← hPowLeJ_5, ← hLamIdentity_8] at locInProof_63
  linarith

end Corollaries.SumProduct.MkAddFilterTrueOfMemTheory
