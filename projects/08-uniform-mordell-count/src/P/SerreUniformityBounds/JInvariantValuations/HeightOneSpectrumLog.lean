module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition3
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

private lemma heightOneSpectrumNeVAdd {F : Type} [Field F] [NumberField F] (z : F) :
    {v : HeightOneSpectrum (𝓞 F) | vAdd v z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz, vAdd]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset fun v hvImpl => ?_
  have h1 : v.valuation F z ≠ 1 := fun h1 => hvImpl (by simp [vAdd, h1])
  have h0 : v.valuation F z ≠ 0 := by simpa using hz
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

private lemma vAddDistinct_3 {F : Type} [Field F] [NumberField F] {m k : ℕ} {x : F}
    {v : HeightOneSpectrum (𝓞 F)} (h : valuationVAdd m k x v ≠ 0) :
    vAdd v x ≠ 0 ∨ vAdd v (x - 1728) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold valuationVAdd arithmeticVariants_15
  simp [hc.1, hc.2]

private lemma supportGtLog_14 {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (valuationVAdd m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
  ((heightOneSpectrumNeVAdd x).union (heightOneSpectrumNeVAdd (x - 1728))).subset fun _ hvImpl =>
    vAddDistinct_3 (Nat.cast_ne_zero.mp (left_ne_zero_of_mul hvImpl))

private lemma valuationEqOne_138 {F : Type} [Field F] [NumberField F] {m k : ℕ}
    {x : F} {v : HeightOneSpectrum (𝓞 F)} (h : valuationVAdd m k x v ≠ 0) : v.valuation F (m : F) = 1 := by
  by_contra hc
  exact h (by simp [valuationVAdd, hc])

section Extension

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuationIdentity_29 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : F) :
    w.valuation L (algebraMap F L y) = v.valuation F y := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver L v w y,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]

private lemma algebraMapIdentity_445 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m k : ℕ) (x : F) :
    valuationVAdd m k (algebraMap F L x) w = valuationVAdd m k x v := by
  have hvImpl := valuationIdentity_29 v w hvw he
  have h1728 : algebraMap F L x - 1728 = algebraMap F L (x - 1728) := by rw [map_sub, map_ofNat]
  have hm : ((m : ℕ) : L) = algebraMap F L (m : F) := by simp
  unfold valuationVAdd vAdd
  rw [h1728, hm, hvImpl, hvImpl, hvImpl]

omit [NumberField F] [NumberField L] in
private lemma bijOnEqAsIdeal (v : HeightOneSpectrum (𝓞 F)) :
    Set.BijOn (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal)
      {w | w.asIdeal.under (𝓞 F) = v.asIdeal} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨fun w hw => ⟨w.isPrime, ⟨(Set.mem_ofPred_eq ▸ hw).symm⟩⟩,
    fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h, fun P hP => ?_⟩
  obtain ⟨hPp, hPl⟩ := hP
  exact ⟨⟨P, hPp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPl.over.symm, rfl⟩

private lemma idealSpan_7 (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.primesOver (𝓞 L)).Finite := by
  rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot]
  exact Finset.finite_toSet _

private lemma heightOneSpectrumEqAsIdeal_2 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  have h := bijOnEqAsIdeal (L := L) v
  exact Set.Finite.of_finite_image (h.image_eq ▸ idealSpan_7 v) h.injOn

private lemma heightOneSpectrumEqFinrank_7 (v : HeightOneSpectrum (𝓞 F))
    (he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) = finrank F L := by
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := (idealSpan_7 v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hsum
  have htermImpl : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) =
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
    intro w hw
    rw [he w hw, one_mul]
  rw [finsum_mem_eq_of_bijOn
      (g := fun P : Ideal (𝓞 L) => ((P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) : ℝ))
      _ (bijOnEqAsIdeal v) htermImpl, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Nat.cast_sum,
    hsum]

private lemma heightOneSpectrumEqFinrank_3 (m k : ℕ) (x : F)
    (hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hg : valuationVAdd m k x v ≠ 0) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (valuationVAdd m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank F L * ((valuationVAdd m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hm := valuationEqOne_138 hg
  have he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w hw => hunr v w hw hm
  have htermImpl : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (valuationVAdd m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        ((valuationVAdd m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) * (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) := by
    intro w hw
    have hvw : w.asIdeal.under (𝓞 F) = v.asIdeal := hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
    rw [algebraMapIdentity_445 v w hvw (he w hvw), ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.cast_pow, Real.log_pow]
    ring
  rw [finsum_mem_congr rfl htermImpl, ← mul_finsum_mem, heightOneSpectrumEqFinrank_7 v he]
  ring

end Extension

theorem heightOneSpectrumLog_4 : NumberFieldHeightOneSpectrum_100 := by
  intro F L _ _ _ _ _ x m k hunr
  set tendstoGtMvPolynomial : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => (valuationVAdd m k x v : ℝ) * log (Ideal.absNorm v.asIdeal) with valuationVAddLog
  set rangeIoiInr : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => (valuationVAdd m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) with valuationVAddAlgebraMap
  have hsF : (Function.support tendstoGtMvPolynomial).Finite := supportGtLog_14 m k x
  have hsL : (Function.support rangeIoiInr).Finite := supportGtLog_14 m k (algebraMap F L x)
  have hUnder : ∀ w, 0 ≤ rangeIoiInr w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hdisj : (Function.support tendstoGtMvPolynomial).PairwiseDisjoint
      fun v => {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal} := by
    intro v₁ _ v₂ _ hNeInProof
    refine Set.disjoint_left.mpr fun w h₁ h₂ => hNeInProof (HeightOneSpectrum.ext ?_)
    have e₁ : w.asIdeal.under (𝓞 F) = v₁.asIdeal := h₁
    have e₂ : w.asIdeal.under (𝓞 F) = v₂.asIdeal := h₂
    exact e₁.symm.trans e₂
  have key : (finrank F L : ℝ) * ∑ᶠ v, tendstoGtMvPolynomial v ≤ ∑ᶠ w, rangeIoiInr w := by
    calc (finrank F L : ℝ) * ∑ᶠ v, tendstoGtMvPolynomial v = ∑ᶠ v ∈ Function.support tendstoGtMvPolynomial, (finrank F L : ℝ) * tendstoGtMvPolynomial v := by
          rw [← finsum_mem_support, mul_finsum_mem]
      _ = ∑ᶠ v ∈ Function.support tendstoGtMvPolynomial, ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, rangeIoiInr w := by
          refine finsum_mem_congr rfl fun v hvImpl => (heightOneSpectrumEqFinrank_3 m k x hunr v ?_).symm
          exact fun h => hvImpl (by simp [valuationVAddLog, h])
      _ = ∑ᶠ w ∈ ⋃ v ∈ Function.support tendstoGtMvPolynomial, {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, rangeIoiInr w :=
          (finsum_mem_biUnion hdisj hsF fun v _ => heightOneSpectrumEqAsIdeal_2 v).symm
      _ ≤ ∑ᶠ w, rangeIoiInr w := by
          rw [finsum_mem_def]
          exact finsum_le_finsum (hsL.subset fun w hw => (Set.indicator_apply_ne_zero.mp hw).2) hsL
            (Set.indicator_le_self' fun w _ => hUnder w)
  have hd : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hSubmoduleLeM : (0 : ℝ) < finrank F L := by exact_mod_cast Module.finrank_pos
  rw [hd, div_le_div_iff₀ hF (mul_pos hF hSubmoduleLeM)]
  calc (∑ᶠ v, tendstoGtMvPolynomial v) * (finrank ℚ F * finrank F L) = (finrank F L * ∑ᶠ v, tendstoGtMvPolynomial v) * finrank ℚ F := by ring
    _ ≤ (∑ᶠ w, rangeIoiInr w) * finrank ℚ F := mul_le_mul_of_nonneg_right key hF.le

end Arithmetic.Variants.ModularFormHeights
