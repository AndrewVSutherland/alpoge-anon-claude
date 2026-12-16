module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

namespace MvPolynomialSmallAevalIsLeftData
variable (σ : MvPolynomialSmallAevalIsLeftData K) (C : Finset K)

private noncomputable def idealInclusion (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2

private noncomputable def valuationBound_9 (y : K × K) : Finset K := (σ.idealInclusion C y).image Prod.snd


private lemma idealInclusionIffLam {y p : K × K} :
    p ∈ σ.idealInclusion C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter

private lemma yMemIdealInclusion_2 {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.idealInclusion C y :=
  (σ.idealInclusionIffLam C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩

private lemma univIdentity_7 {y p : K × K} (hp : p ∈ σ.idealInclusion C y) : σ.idealInclusion C p = σ.idealInclusion C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.idealInclusionIffLam C).1 hp
  ext z
  rw [σ.idealInclusionIffLam C, σ.idealInclusionIffLam C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩

private lemma yMemIdealInclusion {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.idealInclusion C y) : y ∈ σ.idealInclusion C p := by
  rw [σ.univIdentity_7 C hp]; exact σ.yMemIdealInclusion_2 C hy

private lemma idealInclusionInclusion (y : K × K) : σ.idealInclusion C y ⊆ σ.A' ×ˢ C := filter_subset _ _

private lemma injOnIdealInclusion (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.idealInclusion C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨hPowLeJ_6, h1, -⟩ := (σ.idealInclusionIffLam C).1 hp
  obtain ⟨-, h1Impl, -⟩ := (σ.idealInclusionIffLam C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hPowLeJ_6).2)
  have : p.1 = p'.1 := by
    rw [← e] at h1Impl
    exact mul_right_cancel₀ hc (h1.trans h1Impl.symm)
  exact Prod.ext this e

private lemma valuationBoundEqIdealInclusion (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.valuationBound_9 C y) = #(σ.idealInclusion C y) :=
  card_image_of_injOn (σ.injOnIdealInclusion C h0 y)

private lemma valuationBoundEqIdealInclusion_2 (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.valuationBound_9 C y, g c = ∑ p ∈ σ.idealInclusion C y, g p.2 :=
  sum_image (σ.injOnIdealInclusion C h0 y)

private lemma valuationBoundIdentity_49 {y p : K × K} (hp : p ∈ σ.idealInclusion C y) : σ.valuationBound_9 C p = σ.valuationBound_9 C y := by
  rw [valuationBound_9, valuationBound_9, σ.univIdentity_7 C hp]

private lemma cMembership_10 {y : K × K} {c : K} (hc : c ∈ σ.valuationBound_9 C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨hPowLeJ_6, -, -, h⟩ := (σ.idealInclusionIffLam C).1 hp
  exact ⟨(mem_product.1 hPowLeJ_6).2, h⟩

private lemma idealInclusionEqSum (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.idealInclusion C y, h p) / #(σ.idealInclusion C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.idealInclusion C y, h p) / #(σ.idealInclusion C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.idealInclusion C y then h p / #(σ.idealInclusion C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.idealInclusionInclusion C y)]
        exact sum_congr rfl fun p hp => by rw [σ.univIdentity_7 C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.idealInclusion C p then h p / #(σ.idealInclusion C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.idealInclusion C y
        · simp only [hpy, σ.yMemIdealInclusion C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.idealInclusion C p := fun h => hpy (σ.yMemIdealInclusion C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.idealInclusionInclusion C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.idealInclusion C p) := by exact_mod_cast card_pos.2 ⟨p, σ.yMemIdealInclusion_2 C hp⟩
        field_simp

private lemma valuationBoundIdentity_48 (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.valuationBound_9 C y, G (σ.valuationBound_9 C y) c) / #(σ.valuationBound_9 C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.valuationBound_9 C y) y.2 := by
  rw [← σ.idealInclusionEqSum C (fun p => G (σ.valuationBound_9 C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.valuationBoundEqIdealInclusion_2 C h0, σ.valuationBoundEqIdealInclusion C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.valuationBoundIdentity_49 C hp]

private lemma rangeIdentity_35 (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]

private lemma idealInclusionIff_4 {B : Finset K} {ω dimInProof_29 : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.wxImpl ω = σ.wxImpl dimInProof_29 ↔ (ω.1, ω.2.2) ∈ σ.idealInclusion C (dimInProof_29.1, dimInProof_29.2.2) := by
  rw [σ.idealInclusionIffLam C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩

private lemma sumIdentity_795 {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.castGtNeSec B C).suppInProof_3 (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.rangeIdentity_35 C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]

private lemma suppIdentity_7 {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 σ.wxImpl).arithmeticOrder (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.valuationBound_9 C y).filter (E y.1 y.2)) : ℝ) / #(σ.valuationBound_9 C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ dimInProof_29 ∈ X, (σ.castGtNeSec B C).arithmeticOrder (fun ω => σ.wxImpl ω = σ.wxImpl dimInProof_29) =
      #B * #(σ.idealInclusion C (dimInProof_29.1, dimInProof_29.2.2)) / #X := by
    intro dimInProof_29 _
    rw [matrixInProof_18.arithmeticOrder, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.idealInclusion C (dimInProof_29.1, dimInProof_29.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.idealInclusion C (dimInProof_29.1, dimInProof_29.2.2) <;> simp [h, σ.idealInclusionIff_4 C hω, MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, hX]
    rw [σ.rangeIdentity_35 C B (fun a c => if (a, c) ∈ σ.idealInclusion C (dimInProof_29.1, dimInProof_29.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.idealInclusionInclusion C _), sum_const, nsmul_eq_mul]
    ring
  rw [matrixInProof_18.arithmeticOrder, sum_filter]
  have hsupp : ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 σ.wxImpl).supp = (X ×ˢ X).filter (fun p => σ.wxImpl p.1 = σ.wxImpl p.2) := by
    ext p; simp [matrixInProof_18.mvPolynomialIffAeval_2, MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.valuationBound_9 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.valuationBound_9 C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.idealInclusion C (ω.1, ω.2.2)) / #X) with hvImpl
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.idealInclusion C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.yMemIdealInclusion_2 C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.idealInclusion C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' hScIdentity_4 => ?_) ?_
    · have hw : ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 σ.wxImpl).w (ω, ω') = v := by
        show (σ.castGtNeSec B C).w ω * (σ.castGtNeSec B C).w ω' / (σ.castGtNeSec B C).arithmeticOrder (fun x => σ.wxImpl x = σ.wxImpl ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.wxImpl ω = σ.wxImpl ω' ↔ (ω'.1, ω'.2.2) ∈ σ.idealInclusion C (ω.1, ω.2.2) := eq_comm.trans (σ.idealInclusionIff_4 C hScIdentity_4)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.idealInclusion C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.rangeIdentity_35 C B (fun a c => if (a, c) ∈ σ.idealInclusion C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.idealInclusion C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.idealInclusion C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.idealInclusionInclusion C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.valuationBound_9 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.idealInclusion C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [MvPolynomialSmallAevalIsLeftData.valuationBound_9, filter_image]
      exact card_image_of_injOn ((σ.injOnIdealInclusion C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.valuationBoundEqIdealInclusion C h0, hvImpl, hXY]
    field_simp
  rw [σ.rangeIdentity_35 C B (fun a c => (#((σ.valuationBound_9 C (a, c)).filter (E a c)) : ℝ) / #(σ.valuationBound_9 C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp

private lemma filterBound_20 {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (hUnivGtGood : (#(σ.supportLeLog B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.idealInclusion C y)) := by
  have hToRealEqENNReal_2 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.idealInclusion C (a, c)) < R₀) : ℝ) ≤
      #C / 2 + (if a ∈ σ.supportLeLog B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.supportLeLog B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.idealInclusion C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.submatrixInProof C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.submatrixInProof C a p.2 < R₀) =
          #B * #(C.filter fun c => σ.submatrixInProof C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.submatrixInProof C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.idealInclusion C (a, c)) < R₀) = #(C.filter fun c => σ.submatrixInProof C a c < R₀) := rfl
      rw [e]
      nlinarith
  have cardInProof_126 : #((σ.A' ×ˢ C).filter fun y => #(σ.idealInclusion C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.idealInclusion C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.idealInclusion C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.supportLeLog B C R₀) * #C / 2 := by
    rw [cardInProof_126, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.supportLeLog B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have coeffInProof_52 := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.idealInclusion C y))
  simp_rw [not_le] at coeffInProof_52
  have hCardIdentity_17 : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.idealInclusion C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.idealInclusion C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast coeffInProof_52
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith

end MvPolynomialSmallAevalIsLeftData

private noncomputable def comapEqValuation (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0

omit [NumberField K] in
private lemma reduceDIteMem {Γ : Finset K} (h : Γ.Nonempty) : comapEqValuation Γ ∈ Γ := by
  simp only [comapEqValuation, h, ↓reduceDIte]
  exact h.choose_spec

omit [Field K] [NumberField K] in
private lemma filterIdentity_12 (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl

omit [NumberField K] in
private lemma mulStrictBound_21 {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (valuationBound_14 K).r c c')
    (w : InfinitePlace K) : w c < 2 * w c' := by
  have e : ⌊Real.logb 2 (w c)⌋ = ⌊Real.logb 2 (w c')⌋ := congrFun h w
  have p : 0 < w c := w.pos_iff.2 hc
  have p' : 0 < w c' := w.pos_iff.2 hc'
  have h1 : Real.logb 2 (w c) < (⌊Real.logb 2 (w c')⌋ : ℝ) + 1 := e ▸ Int.lt_floor_add_one _
  have h2 : (⌊Real.logb 2 (w c')⌋ : ℝ) ≤ Real.logb 2 (w c') := Int.floor_le _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) p] at h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) p'] at h2
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  linarith

theorem productCardPos : NumberFieldHeightOneSpectrum_75 := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ hCardBound_13 hR₀ hB hC dirInProof_15 muInProof hP hmuImpl hst hscImpl
  obtain ⟨hvalImpl, -, hUnivGtGood, -⟩ := hst
  choose! Δ m hscImpl using hscImpl
  have hYne : (σ.A' ×ˢ C).Nonempty := hvalImpl.2.1.product hC
  have hPowEqPowPos : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast hYne.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.valuationBound_9 C),
      (#((σ.A' ×ˢ C).filter fun y => σ.valuationBound_9 C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.valuationBound_9 C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.valuationBound_9 C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have hNeInProof : ∀ y ∈ σ.A' ×ˢ C, (σ.valuationBound_9 C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.yMemIdealInclusion_2 C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.valuationBound_9 C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.valuationBound_9 C y = Γ) / #(σ.A' ×ˢ C),
    σ.heightOneSpectrum_21 P C, Δ, fun q Γ => m q (comapEqValuation Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨hNeInProof y hy, fun h => muInProof (σ.cMembership_10 C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨hcCImpl, h1⟩ := σ.cMembership_10 C hc
    obtain ⟨hAddIdentity_126, h2⟩ := σ.cMembership_10 C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, mulStrictBound_21 (ne_of_mem_of_not_mem hcCImpl muInProof) (ne_of_mem_of_not_mem hAddIdentity_126 muInProof)
      (hmuImpl hr)⟩
    by_cases hqPImpl : q ∈ P
    · simp only [MvPolynomialSmallAevalIsLeftData.heightOneSpectrum_21, mem_filter, not_and, not_or, not_not] at hq
      exact (hq hqPImpl).2 c hcCImpl c' hAddIdentity_126 hr
    · rw [hP q hqPImpl c (mem_union_right _ hcCImpl), hP q hqPImpl c' (mem_union_right _ hAddIdentity_126)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ hPowEqPowPos]
    have h4 := σ.filterBound_20 C hB hCardBound_13 hUnivGtGood
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.valuationBound_9 C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.idealInclusion C y) :=
      filter_congr fun y _ => by rw [σ.valuationBoundEqIdealInclusion C muInProof]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, hexpImpl, -⟩, hmatchImpl⟩ := hscImpl q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(valuationIdentity q c : ℝ) - m q (comapEqValuation Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.valuationBoundIdentity_48 C muInProof fun Γ c => |(valuationIdentity q c : ℝ) - m q (comapEqValuation Γ)|]
      rw [σ.sumIdentity_795 C hB fun _ c => |(valuationIdentity q c : ℝ) - m q c|] at hexpImpl
      refine le_trans (le_of_eq ?_) hexpImpl
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hPowLeJ_6, h1⟩ := σ.cMembership_10 C (reduceDIteMem (hNeInProof y hy))
      rw [← hm _ (mem_product.1 hy).2 _ hPowLeJ_6 h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine hmatchImpl.trans (le_of_eq ?_)
      rw [MvPolynomialSmallAevalIsLeftData.submatrixValuationIdentity, σ.suppIdentity_7 C hB muInProof fun a c c' =>
        R₀ ≤ σ.submatrixInProof C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.valuationBound_9 C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.valuationBoundIdentity_48 C muInProof G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.submatrixInProof C y.1 y.2 = #(σ.valuationBound_9 C y) := (σ.valuationBoundEqIdealInclusion C muInProof y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := filterIdentity_12 (σ.valuationBound_9 C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuationIdentity q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp

end Corollaries.SumProduct
