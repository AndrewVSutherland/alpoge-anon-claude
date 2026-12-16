module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt
public import P.EffectiveVojtaInequality.SumProductEstimates.MulEdivAddEmodHeightOneSpectrum
public import P.EffectiveVojtaInequality.SumProductEstimates.PowBound
public import P.EffectiveVojtaInequality.SumProductEstimates.InlBound
public import P.EffectiveVojtaInequality.SumProductEstimates.LinarEq
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.EbFilterTrueTheory
open Finset Real NumberField IsDedekindDomain MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical

variable {Ω α β γ δ : Type}

private lemma suppBound_7 (hE : MatrixLogCondition) {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.suppInProof (fun ω => (X ω, Z ω)) Y ≤ μ.suppInProof X Y + μ.suppInProof Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith

private lemma corollariesSumProductLe (hE : MatrixLogCondition) {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.SuppCondition_2 (fun ω => (W ω, Y ω)) X) : μ.suppInProof X W ≤ μ.suppInProof Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := InjEqLeAntisymmTheory.unfoldMatrixGt μ X Y W
  linarith

private lemma suppBound_10 (hE : MatrixLogCondition) {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.SuppCondition_2 Z Y) : μ.suppInProof X Z ≤ μ.suppInProof X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h

private lemma unfoldMatrix_2 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (W : Ω → γ) : (μ.mvPolynomialIffAeval_2 W).SuppCondition := by
  refine ⟨IseqvProductTheory.valueNonneg_72 μ hμ W, ?_⟩
  have h := SndSwapFstSwapTheory.unfoldMatrixGt_3 μ W hμ fun _ => True
  simp only [matrixInProof_18.arithmeticOrder, filter_true] at h
  rw [h]
  exact hμ.2

variable {K : Type} [Field K] [NumberField K]

theorem addSubgroupLeMvPolynomial (hE : MatrixLogCondition) {ε κ mvPolynomialInProof_61 icoInProof_12 : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.castGtNeSec B C).suppInProof (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) ≤ mvPolynomialInProof_61)
    (hξ : (σ.castGtNeSec B C).suppInProof
      (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ icoInProof_12) :
    ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)).suppInProof
      (fun x => (existsLogCard q m Δ x.1.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        addSubgroupInProof_21 q (σ.n q + lift Δ) x.1.2.1, addSubgroupInProof_21 q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), existsPresheafStalk P σ.n x.1.2.1)) ≤ 2 * mvPolynomialInProof_61 + 2 * icoInProof_12 := by
  have hvImpl := hst.1
  set μ := σ.castGtNeSec B C with fractionalIdeal_5
  have hμ : μ.SuppCondition := IseqvProductTheory.isProbabilityMeasureInProof hvImpl.2.1 hB hC
  set ν := μ.mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1) with hMaxSqrtIdentity
  have hν : ν.SuppCondition := unfoldMatrix_2 μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ existsPresheafStalk P σ.n x.1.1 = existsPresheafStalk P σ.n x.2.1 := by
    intro x hx
    simp only [hMaxSqrtIdentity, fractionalIdeal_5, matrixInProof_18.mvPolynomialIffAeval_2, MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := existsLogCard q m Δ
  set k : ℤ := σ.n q + lift Δ
  set subalgebraValuationSubring : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (subalgebraValuationSubring x.1, existsPresheafStalk P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, addSubgroupInProof_21 q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => addSubgroupInProof_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => addSubgroupInProof_21 q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => addSubgroupInProof_21 q k x.2.2.1
  have hProdIdentity_8 : ν.suppInProof (fun x => (e x.1.2.2, addSubgroupInProof_21 q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.suppInProof (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    corollariesSumProductLe hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.suppInProof (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.suppInProof X₁ V + ν.suppInProof X₂ V + ν.suppInProof X₃ V + ν.suppInProof X₄ V := by
    have a1 := suppBound_7 hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := suppBound_7 hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := suppBound_7 hE hν X₃ X₄ V
    linarith
  have h₁ : ν.suppInProof X₁ V ≤ icoInProof_12 := by
    have s1 := suppBound_10 hE hν X₁ (fun x => subalgebraValuationSubring x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.suppInProof X₁ (fun x => subalgebraValuationSubring x.1) = μ.suppInProof
        (fun ω => (e ω.2.2, addSubgroupInProof_21 q (k + e ω.2.2) (ω.1 * ω.2.2))) subalgebraValuationSubring :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_3 μ _ hμ fun ω => E ((e ω.2.2, addSubgroupInProof_21 q (k + e ω.2.2) (ω.1 * ω.2.2)), subalgebraValuationSubring ω)
    linarith
  have h₂ : ν.suppInProof X₂ V ≤ icoInProof_12 := by
    have s0 := corollariesSumProductLe hE hν X₂
      (fun x => (e x.1.2.2, addSubgroupInProof_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have hdetImpl : ν.SuppCondition_2 V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, subalgebraValuationSubring, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨h1Impl, h2', h3Impl, h4Impl⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (hvImpl.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (hvImpl.2.2.2.2 _ h1Impl.1 _ h2'.1 _ h1Impl.2.2 h4Impl))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := suppBound_10 hE hν
      (fun x => (e x.1.2.2, addSubgroupInProof_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V hdetImpl
    have s2 : ν.suppInProof (fun x => (e x.1.2.2, addSubgroupInProof_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.suppInProof (fun ω => (e ω.2.2, addSubgroupInProof_21 q (k + e ω.2.2) (ω.1 * ω.2.2))) subalgebraValuationSubring := by
      refine SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E => ?_
      have hx := SumNbijMemProductTheory.matrixIdentity_608 σ.A' B C (fun p => (p.1 + p.2, existsPresheafStalk P σ.n p.1))
        fun x => E ((e x.1.2.2, addSubgroupInProof_21 q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), subalgebraValuationSubring x.1)
      rw [← SndSwapFstSwapTheory.unfoldMatrixGt_3 μ _ hμ fun ω => E ((e ω.2.2, addSubgroupInProof_21 q (k + e ω.2.2) (ω.1 * ω.2.2)), subalgebraValuationSubring ω)]
      exact hx
    linarith
  have h₃ : ν.suppInProof X₃ V ≤ mvPolynomialInProof_61 := by
    have s1 := suppBound_10 hE hν X₃ (fun x => existsPresheafStalk P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.suppInProof X₃ (fun x => existsPresheafStalk P σ.n x.1.2.1) =
        μ.suppInProof (fun ω => addSubgroupInProof_21 q k ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_3 μ _ hμ fun ω => E (addSubgroupInProof_21 q k ω.2.1, existsPresheafStalk P σ.n ω.2.1)
    linarith
  have h₄ : ν.suppInProof X₄ V ≤ mvPolynomialInProof_61 := by
    have s1 := suppBound_10 hE hν X₄ (fun x => existsPresheafStalk P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, existsPresheafStalk P σ.n x.1.2.1 = existsPresheafStalk P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have evalIdentity : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [evalIdentity, eb']
      exact MkAddFilterTrueOfMemTheory.subIdentity_183 P σ.n _ h4
    have s2 : ν.suppInProof X₄ (fun x => existsPresheafStalk P σ.n x.1.2.1) = ν.suppInProof X₄ (fun x => existsPresheafStalk P σ.n x.2.2.1) :=
      InjEqLeAntisymmTheory.leAntisymmEq_2 hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have s3Impl : ν.suppInProof X₄ (fun x => existsPresheafStalk P σ.n x.2.2.1) =
        μ.suppInProof (fun ω => addSubgroupInProof_21 q k ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_5 μ _ hμ fun ω => E (addSubgroupInProof_21 q k ω.2.1, existsPresheafStalk P σ.n ω.2.1)
    linarith
  have := hProdIdentity_8.trans hsplit
  linarith

end Corollaries.SumProduct.EbFilterTrueTheory
