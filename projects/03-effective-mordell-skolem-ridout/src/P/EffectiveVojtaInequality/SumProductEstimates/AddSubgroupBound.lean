module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt
public import P.EffectiveVojtaInequality.SumProductEstimates.MatrixBound
public import P.EffectiveVojtaInequality.SumProductEstimates.PowBound

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.FilterFilterProductTheory
open Finset NumberField IsDedekindDomain SubringOrderCondition
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem addBound_697 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder (fun ω => E ω ∧ F ω) + μ.arithmeticOrder (fun ω => ¬ F ω) := by
  unfold matrixInProof_18.arithmeticOrder
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩

theorem matrixIdentity_1211 {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (matrixInProof_18.iocLeB (A' ×ˢ B ×ˢ C)).arithmeticOrder (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [SndSwapFstSwapTheory.matrixEqFilter]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]

theorem filterBound_4 {B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.supportLeLog B C R₀) (haAImpl : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.submatrixInProof C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.submatrixInProof C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨haAImpl, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.submatrixInProof C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.submatrixInProof C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.submatrixInProof C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.submatrixInProof C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.submatrixInProof C a c < R₀) = C.filter fun c => R₀ ≤ σ.submatrixInProof C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.submatrixInProof C a c) := by omega
  exact_mod_cast this

theorem addSubgroupBound_6 {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)).arithmeticOrder
      fun p => p.1.1 - p.2.1 ∉ addSubgroupInProof_16 q k) :
    κ / 4 ≤ ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)).arithmeticOrder
      fun x => x.1.1 - x.2.1 ∉ addSubgroupInProof_16 q k ∧ R₀ ≤ σ.submatrixInProof C x.1.1 x.1.2.2 := by
  have hμ := IseqvProductTheory.isProbabilityMeasureInProof hst.1.2.1 hB hC
  set ν := (σ.castGtNeSec B C).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1) with hν
  have hWiEqLeFloor := IseqvProductTheory.valueNonneg_72 (σ.castGtNeSec B C) hμ fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.supportLeLog B C R₀
  have hg0 := AndFalseSumNbijTheory.matrixBound_186 σ.A' B C (fun p : K × K => (p.1 + p.2, existsPresheafStalk P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ addSubgroupInProof_16 q k) (fun a c => R₀ ≤ σ.submatrixInProof C a c) good
    (fun a ha => by
      have h := filterBound_4 R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.arithmeticOrder (fun x => x.1.1 - x.2.1 ∉ addSubgroupInProof_16 q k ∧ good x.1.1) ≤
      2 * ν.arithmeticOrder (fun x => x.1.1 - x.2.1 ∉ addSubgroupInProof_16 q k ∧ R₀ ≤ σ.submatrixInProof C x.1.1 x.1.2.2) := hg0
  have hsplit := addBound_697 ν hWiEqLeFloor (fun x => x.1.1 - x.2.1 ∉ addSubgroupInProof_16 q k) (fun x => good x.1.1)
  have hUnivGtGood : ν.arithmeticOrder (fun x => ¬ good x.1.1) ≤ #(σ.supportLeLog B C R₀) / #σ.A' := by
    rw [hν, SndSwapFstSwapTheory.unfoldMatrixGt_3 (σ.castGtNeSec B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← matrixIdentity_1211 σ.A' B C (σ.supportLeLog B C R₀) (filter_subset _ _) hB hC]
    refine IseqvProductTheory.unfoldMatrixLe_3 _ hμ.1 fun ω hω h => ?_
    have hScIdentity_4 : ω.1 ∈ σ.A' := by simpa [MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨hScIdentity_4, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.supportLeLog B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith

end Corollaries.SumProduct.FilterFilterProductTheory
