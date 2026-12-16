module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.WithoutComplexMultiplication
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

open Corollaries AbcStatement Real NumberField IsDedekindDomain Module
open scoped Classical

namespace LargeGaloisImage.F
noncomputable section

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

abbrev matrixInProof_12 : ℕ := ringChar (𝓞 L ⧸ w.asIdeal)

theorem matrixPrime : (matrixInProof_12 w).Prime :=
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  haveI := w.isPrime
  CharP.char_is_prime (𝓞 L ⧸ w.asIdeal) _

omit [NumberField L] in
theorem castRingHomMembership (n : ℕ) : (n : 𝓞 L) ∈ w.asIdeal ↔ matrixInProof_12 w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]

theorem valuationIffAsIdeal_3 (r : 𝓞 L) : w.valuation L (algebraMap (𝓞 L) L r) < 1 ↔ r ∈ w.asIdeal :=
  w.valuation_lt_one_iff_mem r

theorem valuationEqOne_11 {r : 𝓞 L} (h : r ∉ w.asIdeal) : w.valuation L (algebraMap (𝓞 L) L r) = 1 :=
  le_antisymm (w.valuation_le_one r) (not_lt.1 fun h' => h ((valuationIffAsIdeal_3 w r).1 h'))

theorem valuationLtOne_39 : w.valuation L (matrixInProof_12 w : L) < 1 := by
  simpa using (valuationIffAsIdeal_3 w (matrixInProof_12 w)).2 ((castRingHomMembership w _).2 dvd_rfl)

theorem matrixDvdN {n k : ℕ} (hn : n ≠ 0) (h : w.valuation L (n : L) ≤ w.valuation L (matrixInProof_12 w : L) ^ k) :
    matrixInProof_12 w ^ k ∣ n := by
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn _ (matrixPrime w).ne_one
  have h1 : w.valuation L (m : L) = 1 := by
    simpa using valuationEqOne_11 w (r := m) (by rwa [castRingHomMembership])
  have h0 : 0 < w.valuation L (matrixInProof_12 w : L) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 (matrixPrime w).ne_zero))
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, h1, mul_one,
    pow_le_pow_iff_right_of_lt_one₀ h0 (valuationLtOne_39 w)] at h
  exact (pow_dvd_pow _ h).mul_right _

theorem vAddEqMultiplicity {r : 𝓞 L} (hr : r ≠ 0) :
    vAdd w (algebraMap (𝓞 L) L r) = multiplicity w.asIdeal (Ideal.span {r}) := by
  rw [vAdd, w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity hr, WithZero.log_exp, neg_neg]

theorem vAddIdentity_2 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : vAdd w (x * y) = vAdd w x + vAdd w y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy), neg_add]

theorem vAddIdentity_5 {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ a ∈ s, f a ≠ 0) :
    vAdd w (∏ a ∈ s, f a) = ∑ a ∈ s, vAdd w (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [vAdd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, vAddIdentity_2 w (h a (by simp))
      (Finset.prod_ne_zero_iff.2 fun b hb => h b (by simp [hb])), ih fun b hb => h b (by simp [hb])]

theorem multiplicityIdentity : vAddRingChar w = multiplicity w.asIdeal (Ideal.span {(matrixInProof_12 w : 𝓞 L)}) := by
  rw [← vAddEqMultiplicity w (Nat.cast_ne_zero.2 (matrixPrime w).ne_zero), map_natCast, vAddRingChar]

theorem multiplicityBound {I J Q : Ideal (𝓞 L)} {k : ℕ} (hJImpl : J ≠ ⊥) (hQ : ¬ w.asIdeal ∣ Q) (h : I ∣ J ^ k * Q) :
    multiplicity w.asIdeal I ≤ k * multiplicity w.asIdeal J := by
  have hf : FiniteMultiplicity w.asIdeal J := FiniteMultiplicity.of_prime_left w.prime hJImpl
  rw [← hf.multiplicity_pow w.prime, ← (hf.pow w.prime).pow_dvd_iff_le_multiplicity]
  exact w.prime.pow_dvd_of_dvd_mul_right _ hQ ((pow_multiplicity_dvd _ _).trans h)

theorem split {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) (P : Ideal (𝓞 L)) [P.IsMaximal] :
    ∃ (a : ℕ) (Q : Ideal (𝓞 L)), P ⊔ Q = ⊤ ∧ I = P ^ a * Q :=
  ⟨_, Ideal.eq_prime_pow_mul_coprime hI P⟩

theorem asIdealIff_6 (σ : L ≃ₐ[ℚ] L) : ValuationCondition_2 w σ ↔ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L) := by
  have e : ∀ r : 𝓞 L, algebraMap (𝓞 L) L (σ • r) = σ (algebraMap (𝓞 L) L r) := fun _ => rfl
  rw [AddSubgroup.mem_inertia]
  refine ⟨fun h r => ?_, fun h x hx => ?_⟩
  · have := h _ (w.valuation_le_one r)
    rw [← e, ← map_sub, valuationIffAsIdeal_3] at this
    exact this
  · obtain ⟨n, ⟨d, hd⟩, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
    have h1 : σ • d ∉ w.asIdeal := fun h' => hd (by simpa using sub_mem h' (h d))
    have h2 : (σ x - x) * algebraMap (𝓞 L) L (σ • d) =
        algebraMap (𝓞 L) L (σ • n - n) - x * algebraMap (𝓞 L) L (σ • d - d) := by
      simp only [map_sub, e, ← hnd, map_mul]
      ring
    have h3 := congrArg (w.valuation L) h2
    rw [map_mul, valuationEqOne_11 w h1, mul_one] at h3
    rw [h3]
    refine Valuation.map_sub_lt _ ((valuationIffAsIdeal_3 w _).2 (h n)) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' hx).trans_lt ((valuationIffAsIdeal_3 w _).2 (h d))

variable (K : Type) [Field K] [NumberField K] [Algebra K L]

variable (L) in
def idealInProof_7 : Ideal (𝓞 L) := (differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))

omit [NumberField L] in
variable (L) in
theorem idealNeBot_3 : idealInProof_7 L K ≠ ⊥ := by
  rw [idealInProof_7, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
  exact differentIdeal_ne_bot

theorem asIdealIff_2 (J : Ideal (𝓞 K)) :
    w.asIdeal ∣ J.map (algebraMap (𝓞 K) (𝓞 L)) ↔ w.asIdeal.under (𝓞 K) ∣ J := by
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]

theorem algebraMapDivisibility_2 {I J : Ideal (𝓞 K)} (h : I ∣ J) :
    I.map (algebraMap (𝓞 K) (𝓞 L)) ∣ J.map (algebraMap (𝓞 K) (𝓞 L)) :=
  Ideal.dvd_iff_le.2 (Ideal.map_mono (Ideal.dvd_iff_le.1 h))

theorem heightOneSpectrumDistinct_7 {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    {w : HeightOneSpectrum (𝓞 L) | multiplicity w.asIdeal I ≠ 0}.Finite :=
  (Ideal.finite_factors hI).subset fun w h =>
    (multiplicity_ne_zero (FiniteMultiplicity.of_prime_left w.prime hI)).1 h

variable (L) in
theorem logDiscrEqHeightOneSpectrum : logDiscr_2 K = affineHeightLeAdd fun w : HeightOneSpectrum (𝓞 L) => multiplicity w.asIdeal (idealInProof_7 L K) := by
  have hf := heightOneSpectrumDistinct_7 (idealNeBot_3 L K)
  have h1 : Ideal.absNorm (idealInProof_7 L K) = (discr K).natAbs ^ finrank K L := by
    rw [idealInProof_7, Ideal.absNorm_algebraMap, absNorm_differentIdeal K,
      IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  have h2 := Ideal.finprod_heightOneSpectrum_pow_multiplicity (idealNeBot_3 L K)
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw] at h2
  rw [← h2, map_prod] at h1
  have h3 := congrArg (fun n : ℕ => log n) h1
  simp only [map_pow, Nat.cast_prod, Nat.cast_pow] at h3
  rw [log_prod fun w _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))] at h3
  simp only [log_pow] at h3
  rw [affineHeightLeAdd, finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw, h3, logDiscr_2, ← finrank_mul_finrank ℚ K L, Nat.cast_natAbs, Int.cast_abs]
  have : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  push_cast
  field_simp

theorem cardLeC {a b : HeightOneSpectrum (𝓞 L) → ℝ} (h0 : ∀ w, 0 ≤ a w) (h : ∀ w, a w ≤ b w)
    (hb : b.support.Finite) : affineHeightLeAdd a ≤ affineHeightLeAdd b := by
  have ha : a.support.Finite := hb.subset fun w hw h' => hw (le_antisymm (h' ▸ h w) (h0 w))
  refine div_le_div_of_nonneg_right (finsum_le_finsum (ha.subset ?_) (hb.subset ?_) fun w => ?_) (Nat.cast_nonneg _)
  · exact Function.support_mul_subset_left _ _
  · exact Function.support_mul_subset_left _ _
  · exact mul_le_mul_of_nonneg_right (h w) (log_natCast_nonneg _)

theorem algebraMapIdentity_155 [IsGalois ℚ L] :
    ¬ w.asIdeal ∣ idealInProof_7 L K ↔ ∀ σ, ValuationCondition_2 w σ → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x := by
  have := w.isPrime
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  rw [idealInProof_7, asIdealIff_2, not_dvd_differentIdeal_iff, Algebra.isUnramifiedAt_iff_of_isDedekindDomain]
  have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (w.asIdeal.under ℤ) w.asIdeal
  have h2 := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) (w.asIdeal.under (𝓞 K)) w.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (L ≃ₐ[ℚ] L)] at h1
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (L ≃ₐ[K] L)] at h2
  rw [Ideal.ramificationIdx_tower (w.asIdeal.under (𝓞 K)) w.asIdeal, ← h2] at h1
  let f : w.asIdeal.inertia (L ≃ₐ[K] L) → w.asIdeal.inertia (L ≃ₐ[ℚ] L) := fun σ => ⟨σ.1.restrictScalars ℚ, σ.2⟩
  have hf : Function.Injective f := fun σ τ h =>
    Subtype.ext (AlgEquiv.restrictScalars_injective ℚ (congrArg Subtype.val h))
  refine ⟨fun h σ hσ x => ?_, fun h => ?_⟩
  · rw [h, one_mul] at h1
    obtain ⟨τ, hτ⟩ := (hf.bijective_of_nat_card_le h1.le).2 ⟨σ, (asIdealIff_6 w σ).1 hσ⟩
    obtain rfl : τ.1.restrictScalars ℚ = σ := congrArg Subtype.val hτ
    exact τ.1.commutes x
  · have hs : Function.Surjective f := fun σ =>
      ⟨⟨AlgEquiv.ofRingEquiv (f := σ.1.toRingEquiv) (h σ.1 ((asIdealIff_6 w _).2 σ.2)), σ.2⟩, rfl⟩
    rw [← Nat.card_eq_of_bijective f ⟨hf, hs⟩] at h1
    exact (Nat.mul_eq_right Nat.card_pos.ne').1 h1.symm

theorem hasDerivAtEqEta : SubalgebraInsertCondition_2 := fun L K _ _ _ _ _ _ => by
  constructor
  · refine (Ideal.finite_factors (idealNeBot_3 L L)).subset fun w ⟨σ, h1, h2⟩ => ?_
    by_contra h
    exact h2 (AlgEquiv.ext ((algebraMapIdentity_155 w L).1 h σ h1))
  have e : 2 * logDiscr_2 K = affineHeightLeAdd fun w : HeightOneSpectrum (𝓞 L) => 2 * multiplicity w.asIdeal (idealInProof_7 L K) := by
    rw [logDiscrEqHeightOneSpectrum L K, affineHeightLeAdd, affineHeightLeAdd, ← mul_div_assoc, mul_finsum]
    simp only [mul_assoc]
  rw [e]
  refine cardLeC (fun w => ?_) (fun w => ?_) ((heightOneSpectrumDistinct_7 (idealNeBot_3 L K)).subset fun w hw h => hw (by simp [h]))
  · rw [multiplicityIdentity]
    positivity
  split_ifs with h
  swap
  · positivity
  have := w.isMaximal
  have h1 : w.asIdeal.under (𝓞 K) ∣ differentIdeal ℤ (𝓞 K) := by
    rw [← asIdealIff_2]
    by_contra h'
    obtain ⟨σ, h1, x, h2⟩ := h
    exact h2 ((algebraMapIdentity_155 w K).1 h' σ h1 x)
  have hl := matrixPrime w
  have hNeInProof : Ideal.span {(matrixInProof_12 w : 𝓞 K)} ≠ ⊥ := by simpa using hl.ne_zero
  obtain ⟨a, Q, hQ, hQ'⟩ := split hNeInProof (w.asIdeal.under (𝓞 K))
  have : Fact (matrixInProof_12 w).Prime := ⟨hl⟩
  have h2 := pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(matrixInProof_12 w : ℤ)}) (w.asIdeal.under (𝓞 K)) a
    (by simpa using hl.ne_zero) (by rw [Ideal.map_span, Set.image_singleton, map_natCast]; exact ⟨Q, hQ'⟩)
  have h3 : Ideal.span {(matrixInProof_12 w : 𝓞 K)} ∣ differentIdeal ℤ (𝓞 K) ^ 2 * Q := by
    rw [hQ', sq]
    refine mul_dvd_mul_right (.trans ?_ (mul_dvd_mul h2 h1)) _
    rw [← pow_succ]
    exact pow_dvd_pow _ (by omega)
  have h4 := algebraMapDivisibility_2 (L := L) K h3
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_mul, Ideal.map_pow] at h4
  have h5 := multiplicityBound w (idealNeBot_3 L K) (fun h => by
    rw [asIdealIff_2, Ideal.dvd_iff_le] at h
    rw [sup_eq_left.2 h] at hQ
    exact Ideal.IsMaximal.ne_top inferInstance hQ) h4
  rw [multiplicityIdentity]
  exact_mod_cast h5

end
end LargeGaloisImage.F
