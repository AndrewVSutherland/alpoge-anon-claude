module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldAlgebraicIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
open MvPolynomial
open scoped NNReal

variable {Φ : Type} [Field Φ]

private theorem huHcardEqIsLocalRing (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    huHcard w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem huHcardIff (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    huHcard w x = 0 ↔ w x < 1 := by
  rw [huHcardEqIsLocalRing w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem huHcardEqZero (w : Valuation Φ ℝ≥0) : huHcard w 0 = 0 :=
  (huHcardIff w (by simp)).2 (by simp)

private theorem huHcardEqOne_2 (w : Valuation Φ ℝ≥0) : huHcard w 1 = 1 := by
  rw [huHcardEqIsLocalRing w (by simp)]
  exact map_one _

private theorem huHcardIdentity_5 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    huHcard w (x + y) = huHcard w x + huHcard w y := by
  rw [huHcardEqIsLocalRing w ((w.map_add x y).trans (max_le hx hy)), huHcardEqIsLocalRing w hx, huHcardEqIsLocalRing w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem huHcardIdentity_4 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    huHcard w (x * y) = huHcard w x * huHcard w y := by
  rw [huHcardEqIsLocalRing w ((map_mul w x y).trans_le (mul_le_one' hx hy)), huHcardEqIsLocalRing w hx, huHcardEqIsLocalRing w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem huHcardIdentity_9 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    huHcard w (-x) = -huHcard w x := by
  rw [huHcardEqIsLocalRing w ((Valuation.map_neg w x).trans_le hx), huHcardEqIsLocalRing w hx, ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def mvPolynomialInProof_192 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (Q : MvPolynomial σ R) :
    MvPolynomial σ S :=
  ∑ d ∈ Q.support, monomial d (f (Q.coeff d))

private theorem mvPolynomialEqCoeff_6 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (hf : f 0 = 0)
    (Q : MvPolynomial σ R) (d : σ →₀ ℕ) : (mvPolynomialInProof_192 f Q).coeff d = f (Q.coeff d) := by
  classical
  rw [mvPolynomialInProof_192, coeff_sum]
  simp only [coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

private theorem aevalEqSupport_2 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : σ → A)
    (P : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    aeval x P = ∑ d ∈ s, algebraMap R A (P.coeff d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.1 hd, map_zero, zero_mul]

variable (E : Type) [Field E] [Algebra E Φ]

private theorem huHcardMemRange (w : Valuation Φ ℝ≥0) (c : E) :
    huHcard w (algebraMap E Φ c) ∈ subfieldResidueField w (Set.range (algebraMap E Φ)) := by
  by_cases h : w (algebraMap E Φ c) ≤ 1
  · exact Subfield.subset_closure ⟨algebraMap E Φ c, ⟨⟨c, rfl⟩, h⟩, rfl⟩
  · rw [huHcard, dif_neg h]
    exact zero_mem _

private def rangeAlgebraMap_3 (w : Valuation Φ ℝ≥0) (c : E) : subfieldResidueField w (Set.range (algebraMap E Φ)) :=
  ⟨huHcard w (algebraMap E Φ c), huHcardMemRange E w c⟩

private theorem valueEqZero_994 (w : Valuation Φ ℝ≥0) : rangeAlgebraMap_3 E w 0 = 0 :=
  Subtype.ext (show huHcard w (algebraMap E Φ 0) = 0 by rw [map_zero, huHcardEqZero])

private def subfieldIsLocalRing (w : Valuation Φ ℝ≥0) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {q | ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ huHcard w (algebraMap E Φ e) = q}
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e * f, by rw [map_mul, map_mul]; exact mul_le_one' he hf, by rw [map_mul, huHcardIdentity_4 w he hf]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, huHcardEqOne_2]⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e + f, by rw [map_add]; exact (w.map_add _ _).trans (max_le he hf),
      by rw [map_add, huHcardIdentity_5 w he hf]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, huHcardEqZero]⟩
  neg_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨-e, by rw [map_neg, Valuation.map_neg]; exact he, by rw [map_neg, huHcardIdentity_9 w he]⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases h0 : huHcard w (algebraMap E Φ e) = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp, by rw [map_zero, huHcardEqZero]⟩
    have h1 : w (algebraMap E Φ e) = 1 :=
      le_antisymm he (not_lt.1 fun h => h0 ((huHcardIff w he).2 h))
    have hNeInProof : algebraMap E Φ e ≠ 0 := fun h => by simp [h] at h1
    have hi : w (algebraMap E Φ e⁻¹) = 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    refine ⟨e⁻¹, hi.le, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← huHcardIdentity_4 w hi.le he, map_inv₀, inv_mul_cancel₀ hNeInProof, huHcardEqOne_2]

private theorem algebraMapEqQ_5 (w : Valuation Φ ℝ≥0) {q : IsLocalRing.ResidueField w.valuationSubring}
    (hq : q ∈ subfieldResidueField w (Set.range (algebraMap E Φ))) :
    ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ huHcard w (algebraMap E Φ e) = q := by
  refine (Subfield.closure_le.2 ?_ : subfieldResidueField w (Set.range (algebraMap E Φ)) ≤ subfieldIsLocalRing E w) hq
  rintro _ ⟨x, ⟨⟨e, rfl⟩, hx⟩, rfl⟩
  exact ⟨e, hx, rfl⟩

variable {E}

private theorem aevalIdentity_515 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (P : MvPolynomial (Fin g) E) (hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1) :
    w (aeval t P) ≤ 1 ∧ huHcard w (aeval t P) = aeval (huHcard w ∘ t) (mvPolynomialInProof_192 (rangeAlgebraMap_3 E w) P) := by
  have hm : ∀ x, w x ≤ 1 → x ∈ w.valuationSubring := fun x hx => (w.mem_valuationSubring_iff x).2 hx
  obtain ⟨y, hydef⟩ : ∃ y : w.valuationSubring, y = ∑ d ∈ P.support,
      (⟨algebraMap E Φ (P.coeff d), hm _ (hP d)⟩ : w.valuationSubring) *
        ∏ i ∈ d.support, (⟨t i, hm _ (ht i)⟩ : w.valuationSubring) ^ d i := ⟨_, rfl⟩
  have hy : (y : Φ) = aeval t P := by
    rw [aevalEqSupport_2 t P subset_rfl, hydef]
    change w.valuationSubring.subtype _ = _
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hle : w (aeval t P) ≤ 1 := hy ▸ (w.mem_valuationSubring_iff _).1 y.2
  refine ⟨hle, ?_⟩
  calc huHcard w (aeval t P) = IsLocalRing.residue w.valuationSubring y := by
        rw [huHcardEqIsLocalRing w hle]
        exact congrArg _ (Subtype.ext hy.symm)
    _ = aeval (huHcard w ∘ t) (mvPolynomialInProof_192 (rangeAlgebraMap_3 E w) P) := by
        rw [aevalEqSupport_2 _ _ (s := P.support) ?_, hydef]
        · simp only [map_sum, map_mul, map_prod, map_pow]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [mvPolynomialEqCoeff_6 _ (valueEqZero_994 E w)]
          congr 1
          · change _ = huHcard w (algebraMap E Φ (P.coeff d))
            rw [huHcardEqIsLocalRing w (hP d)]
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [Function.comp_apply, huHcardEqIsLocalRing w (ht i)]
        · intro d hd
          rw [mem_support_iff, mvPolynomialEqCoeff_6 _ (valueEqZero_994 E w)] at hd
          rw [mem_support_iff]
          intro h
          exact hd (by rw [h, valueEqZero_994])

private theorem algebraicIndependentRange (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hG : Dual.ContinuousOnPtsCondition (w.comap (algebraMap E Φ)) w t) :
    AlgebraicIndependent (subfieldResidueField w (Set.range (algebraMap E Φ))) (huHcard w ∘ t) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hNeInProof
  have hex : ∀ q : subfieldResidueField w (Set.range (algebraMap E Φ)),
      ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ rangeAlgebraMap_3 E w e = q ∧ (q = 0 → e = 0) := by
    intro q
    by_cases h : q = 0
    · exact ⟨0, by simp, by rw [h, valueEqZero_994], fun _ => rfl⟩
    · obtain ⟨e, he, hr⟩ := algebraMapEqQ_5 E w q.2
      exact ⟨e, he, Subtype.ext hr, fun h' => absurd h' h⟩
  choose lift hLeRflIdentity_22 liftInProof_70 liftInProof_67 using hex
  obtain ⟨P, hPdef⟩ : ∃ P, P = mvPolynomialInProof_192 lift Q := ⟨_, rfl⟩
  have hPc : ∀ d, P.coeff d = lift (Q.coeff d) := fun d => by
    rw [hPdef, mvPolynomialEqCoeff_6 lift (liftInProof_67 0 rfl)]
  have hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1 := fun d => by rw [hPc]; exact hLeRflIdentity_22 _
  obtain ⟨hle, hres⟩ := aevalIdentity_515 w t ht P hP
  have hQ' : mvPolynomialInProof_192 (rangeAlgebraMap_3 E w) P = Q := by
    ext d
    rw [mvPolynomialEqCoeff_6 _ (valueEqZero_994 E w), hPc, liftInProof_70]
  rw [hQ', hQ] at hres
  have hlt := (huHcardIff w hle).1 hres
  obtain ⟨d0, hd0Impl⟩ := exists_coeff_ne_zero hNeInProof
  have hu : w (algebraMap E Φ (P.coeff d0)) = 1 := by
    refine le_antisymm (hP d0) (not_lt.1 fun h => hd0Impl ?_)
    rw [← liftInProof_70 (Q.coeff d0), ← hPc d0]
    exact Subtype.ext ((huHcardIff w (hP d0)).2 h)
  have hmem : d0 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero] at hu
    exact zero_ne_one hu
  rw [hG P] at hlt
  have h1 : (1 : ℝ≥0) ≤ P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d) := by
    rw [← hu]
    exact Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) hmem
  exact lt_irrefl _ (h1.trans_lt hlt)

private theorem dualComap (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hI : AlgebraicIndependent (subfieldResidueField w (Set.range (algebraMap E Φ))) (huHcard w ∘ t)) :
    Dual.ContinuousOnPtsCondition (w.comap (algebraMap E Φ)) w t := by
  intro P
  rcases P.support.eq_empty_or_nonempty with he | hNeInProof
  · obtain rfl := support_eq_empty.1 he
    simp
  obtain ⟨d0, hd0Impl, hmax⟩ :=
    Finset.exists_max_image P.support (fun d => w (algebraMap E Φ (P.coeff d))) hNeInProof
  have ha : P.coeff d0 ≠ 0 := mem_support_iff.1 hd0Impl
  have hM : 0 < w (algebraMap E Φ (P.coeff d0)) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 ha
  have hbound : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ w (algebraMap E Φ (P.coeff d0)) := by
    intro d
    by_cases hd : d ∈ P.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le
  have hsup : (P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) =
      w (algebraMap E Φ (P.coeff d0)) :=
    le_antisymm (Finset.sup_le fun d _ => hbound d)
      (Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) hd0Impl)
  rw [hsup]
  obtain ⟨P', hCoeffInProof_26⟩ : ∃ P', P' = C (P.coeff d0)⁻¹ * P := ⟨_, rfl⟩
  have hP' : ∀ d, w (algebraMap E Φ (P'.coeff d)) ≤ 1 := by
    intro d
    rw [hCoeffInProof_26, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ hM, mul_one]
    exact hbound d
  obtain ⟨hle, hres⟩ := aevalIdentity_515 w t ht P' hP'
  have hne0 : mvPolynomialInProof_192 (rangeAlgebraMap_3 E w) P' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin g) _ => p.coeff d0) h0
    rw [mvPolynomialEqCoeff_6 _ (valueEqZero_994 E w), hCoeffInProof_26, coeff_C_mul, inv_mul_cancel₀ ha, MvPolynomial.coeff_zero] at h1
    have h2 : huHcard w (algebraMap E Φ 1) = 0 := congrArg Subtype.val h1
    rw [map_one, huHcardEqOne_2] at h2
    exact one_ne_zero h2
  have hvalImpl : w (aeval t P') = 1 := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    rw [(huHcardIff w hle).2 hlt] at hres
    exact hne0 (algebraicIndependent_iff.1 hI _ hres.symm)
  rw [hCoeffInProof_26, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hM.ne'] at hvalImpl
  exact hvalImpl.symm

theorem letIToAlgebra_5 : ValuationLetICondition := by
  intro E Φ _ _ b w g t ht
  letI := b.toAlgebra
  exact ⟨algebraicIndependentRange w t ht, dualComap w t ht⟩

end Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
