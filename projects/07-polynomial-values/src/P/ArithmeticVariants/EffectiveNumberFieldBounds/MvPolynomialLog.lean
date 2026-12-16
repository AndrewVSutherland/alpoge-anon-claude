module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.NumberFieldEvalCondition
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.MvPolynomial
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.HeightBound
public import P.EffectiveVojtaInequality.ModelProximityRelations.NumberFieldHeightOneSpectrum
public import P.EffectiveVojtaInequality.ModelProximityRelations.RootInfinitePlace
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.NumberFieldLogHeight

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData
open Polynomial NumberField Height Module Real

namespace NumberFieldSeparableCondition

variable {F : Type} [Field F] [NumberField F]

theorem logLePosLog (w : FinitePlace F) {x : F} (h : 1 < w x) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  rcases Arithmetic.V.FinitePlaceCoreTheory.posLogEqLog Arithmetic.V.FinitePlaceCoreTheory.numberFieldHeightOneSpectrum_2 w hx with h0 | h0
  · have : 0 < log⁺ (w x) := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg w x)]; exact h.le)]
      exact log_pos h
    linarith
  · exact h0

theorem logBound_367 (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (FinitePlace.pos_iff.2 hx)).2 h1
    have := logLePosLog w h2
    linarith [posLog_nonneg (x := w x)]
  · have := logLePosLog w h1
    linarith [posLog_nonneg (x := w x⁻¹)]

theorem sumLeOne_12 (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F)
    (h : ∀ i ∈ s, w (g i) ≤ 1) : w (∑ i ∈ s, g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem submatrixLeOne_2 (w : FinitePlace F) {M : ℕ} (b : Fin M → F) (hb : ∀ j, w (b j) ≤ 1) (i : ℕ) :
    w ((arithmeticFrame b).coeff i) ≤ 1 := by
  rw [arithmeticFrame, coeff_add, finsetSum_coeff]
  refine (w.add_le _ _).trans (max_le ?_ (sumLeOne_12 w _ _ fun j _ => ?_))
  · rw [coeff_X_pow]
    split_ifs <;> simp
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hb j
    · simp

theorem monicInProof_29 (M : ℕ) : (polynomialMvPolynomial_28 M).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem natDegreeEqM (M : ℕ) : (polynomialMvPolynomial_28 M).natDegree = M := by
  rw [polynomialMvPolynomial_28, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem mvPolynomialIdentity_383 {M : ℕ} (b : Fin M → F) : (polynomialMvPolynomial_28 M).map (mvPolynomialInProof_560 b) = arithmeticFrame b := by
  simp [polynomialMvPolynomial_28, arithmeticFrame, Polynomial.map_sum, mvPolynomialInProof_560]

theorem resultantEqMvPolynomial {M : ℕ} (b : Fin M → F) :
    resultant (arithmeticFrame b) (derivative (arithmeticFrame b)) = mvPolynomialInProof_560 b (mvPolynomialInProof_630 M) := by
  have hdegImpl : (arithmeticFrame b).natDegree = (polynomialMvPolynomial_28 M).natDegree := by
    rw [← mvPolynomialIdentity_383 b, (monicInProof_29 M).natDegree_map]
  have coeffInProof_54 : (derivative (arithmeticFrame b)).natDegree = (derivative (polynomialMvPolynomial_28 M)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hdegImpl]
  rw [mvPolynomialInProof_630, ← resultant_map_map (φ := mvPolynomialInProof_560 b), ← derivative_map, mvPolynomialIdentity_383, hdegImpl, coeffInProof_54]

theorem logHeightBound_89 {M : ℕ} (p : mvPolynomialInProof_455 M) : ∃ A c : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F),
      logHeight₁ (mvPolynomialInProof_560 b p) ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
  obtain ⟨c, hc⟩ := Arithmetic.V.BoundedDegreeImpl.prodNeZeroIffMvPolynomial (ι := Fin M) (κ := Fin 2) ![p, 1] p.totalDegree (by
    intro j; fin_cases j <;> simp)
  refine ⟨p.totalDegree, c, Nat.cast_nonneg _, fun F _ _ b => ?_⟩
  have h1 := hc F b
  have e1 : (fun j => MvPolynomial.aeval b (![p, 1] j)) = ![mvPolynomialInProof_560 b p, 1] := by
    ext j; fin_cases j <;> simp [mvPolynomialInProof_560, MvPolynomial.aeval_def]
  have e2 : logHeight (fun o : Option (Fin M) => o.elim 1 b) ≤ ∑ j, logHeight₁ (b j) := by
    rw [← logHeight_comp_equiv (finSuccEquiv M)]
    refine (Arithmetic.V.BoundedDegreeImpl.heightBound_2 _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp [finSuccEquiv_zero, finSuccEquiv_succ]
  rw [e1, ← logHeight₁_eq_logHeight] at h1
  nlinarith [mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) p.totalDegree)]

theorem finitePlaceLog_3 (x : F) : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h]
    simp

theorem finitePlaceLeLogHeight (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

theorem heightOneSpectrumLeLogHeight_3 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x⁻¹) ≤ logHeight₁ x := by
  simpa [logHeight₁_inv] using finitePlaceLeLogHeight x⁻¹

end NumberFieldSeparableCondition

theorem mvPolynomialLog_4 : NumberFieldSeparableCondition := by
  classical
  intro N M hN hM
  obtain ⟨A, c, hA, hc⟩ := NumberFieldSeparableCondition.logHeightBound_89 (mvPolynomialInProof_630 M)
  refine ⟨1 + 2 * A + 2 * |c| + 2 * log ((N * M.factorial : ℕ) : ℝ), ?_⟩
  intro F _ _ b hsep
  have hnatImpl : (arithmeticFrame b).natDegree = M := by
    rw [← NumberFieldSeparableCondition.mvPolynomialIdentity_383 b, (NumberFieldSeparableCondition.monicInProof_29 M).natDegree_map,
      NumberFieldSeparableCondition.natDegreeEqM]
  have hΔ : resultant (arithmeticFrame b) (derivative (arithmeticFrame b)) ≠ 0 :=
    resultant_ne_zero _ _ ((separable_def _).1 hsep)
  have hn0Impl : 0 < N * M.factorial := Nat.mul_pos hN (Nat.factorial_pos M)
  have hK : (((N * (arithmeticFrame b).natDegree.factorial : ℕ)) : F) ≠ 0 := by
    rw [hnatImpl]
    exact_mod_cast hn0Impl.ne'
  set Δ := resultant (arithmeticFrame b) (derivative (arithmeticFrame b)) with hPeriodPairIdentity_2
  set K : F := ((N * (arithmeticFrame b).natDegree.factorial : ℕ) : F) with hLogIdentity_4
  set g : FinitePlace F → ℝ := fun w => ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) +
    (log⁺ (w K) + log⁺ (w K⁻¹)) with hgdef
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    have : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    simp only [hgdef]
    linarith [posLog_nonneg (x := w Δ), posLog_nonneg (x := w Δ⁻¹), posLog_nonneg (x := w K),
      posLog_nonneg (x := w K⁻¹)]
  have hle : ∀ w : FinitePlace F,
      (if IsSmoothIsSaturatedCondition N (arithmeticFrame b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ g w := by
    intro w
    split_ifs with hgood
    · exact hg0 w
    have hs : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    have p1 := posLog_nonneg (x := w Δ)
    have p2 := posLog_nonneg (x := w Δ⁻¹)
    have p3Impl := posLog_nonneg (x := w K)
    have primrecGtPair := posLog_nonneg (x := w K⁻¹)
    simp only [hgdef]
    by_cases hb : ∀ j, w (b j) ≤ 1
    · by_cases hd : w Δ = 1
      · have hk : w K ≠ 1 := fun hk => hgood ⟨NumberFieldSeparableCondition.submatrixLeOne_2 w b hb, hd, hk⟩
        have := NumberFieldSeparableCondition.logBound_367 w hK hk
        linarith
      · have := NumberFieldSeparableCondition.logBound_367 w hΔ hd
        linarith
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      have h1 := NumberFieldSeparableCondition.logLePosLog w hj
      have h2 : log⁺ (w (b j)) ≤ ∑ j, log⁺ (w (b j)) :=
        Finset.single_le_sum (f := fun j => log⁺ (w (b j))) (fun _ _ => posLog_nonneg) (Finset.mem_univ j)
      linarith
  have hfin : ∀ x : F, Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) :=
    NumberFieldSeparableCondition.finitePlaceLog_3
  have fb : Function.HasFiniteSupport fun w : FinitePlace F => ∑ j, log⁺ (w (b j)) :=
    Function.HasFiniteSupport.sum (fun j => hfin (b j)) Finset.univ
  have hHasFiniteSupportIdentity : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w Δ) + log⁺ (w Δ⁻¹) :=
    (hfin Δ).add (hfin Δ⁻¹)
  have submoduleZMod_8 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w K) + log⁺ (w K⁻¹) :=
    (hfin K).add (hfin K⁻¹)
  have hHasFiniteSupportGt_2 : Function.HasFiniteSupport fun w : FinitePlace F =>
      ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) := fb.add hHasFiniteSupportIdentity
  have hSupportEqBy_3 : Function.HasFiniteSupport g := hHasFiniteSupportGt_2.add submoduleZMod_8
  have hHasFiniteSupportGt : Function.HasFiniteSupport fun w : FinitePlace F =>
      (if IsSmoothIsSaturatedCondition N (arithmeticFrame b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    refine Set.Finite.subset hSupportEqBy_3 fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0
    have h1 := hle w
    have h2 : 0 ≤ (if IsSmoothIsSaturatedCondition N (arithmeticFrame b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      split_ifs
      · exact le_rfl
      · exact Real.log_natCast_nonneg _
    exact hw (le_antisymm (h0 ▸ h1) h2)
  have hsum : ∑ᶠ w, g w = ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w Δ)) + ∑ᶠ w : FinitePlace F, log⁺ (w Δ⁻¹)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w K)) + ∑ᶠ w : FinitePlace F, log⁺ (w K⁻¹)) := by
    simp only [hgdef]
    rw [finsum_add_distrib hHasFiniteSupportGt_2 submoduleZMod_8, finsum_add_distrib fb hHasFiniteSupportIdentity, finsum_add_distrib (hfin Δ) (hfin Δ⁻¹),
      finsum_add_distrib (hfin K) (hfin K⁻¹), finsum_sum_comm _ _ fun j _ => hfin (b j)]
  have hb : ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) ≤ ∑ j, logHeight₁ (b j) :=
    Finset.sum_le_sum fun j _ => NumberFieldSeparableCondition.finitePlaceLeLogHeight (b j)
  have hD1 := NumberFieldSeparableCondition.finitePlaceLeLogHeight Δ
  have hD2Impl := NumberFieldSeparableCondition.heightOneSpectrumLeLogHeight_3 Δ
  have hK1 := NumberFieldSeparableCondition.finitePlaceLeLogHeight K
  have hK2 := NumberFieldSeparableCondition.heightOneSpectrumLeLogHeight_3 K
  have hLogHeightEqBy_2 : logHeight₁ Δ ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
    rw [hPeriodPairIdentity_2, NumberFieldSeparableCondition.resultantEqMvPolynomial]
    exact hc F b
  have hLogHeightEqFinrank : logHeight₁ K = finrank ℚ F * log ((N * M.factorial : ℕ) : ℝ) := by
    rw [hLogIdentity_4, hnatImpl]
    exact Arithmetic.IsDedekindDomainHeightOneSpectrumTheory.numberFieldLogHeight F _ hn0Impl
  have hS : 0 ≤ ∑ j, logHeight₁ (b j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL : 0 ≤ log ((N * M.factorial : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcd : c * finrank ℚ F ≤ |c| * finrank ℚ F := mul_le_mul_of_nonneg_right (le_abs_self c) hd
  refine (finsum_le_finsum hHasFiniteSupportGt hSupportEqBy_3 hle).trans ?_
  rw [hsum]
  nlinarith [mul_nonneg (abs_nonneg c) hS, mul_nonneg hL hS, mul_nonneg hA hd, mul_nonneg (abs_nonneg c) hd]

end Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData
