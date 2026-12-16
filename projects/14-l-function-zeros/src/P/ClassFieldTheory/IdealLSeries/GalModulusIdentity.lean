import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.DifferentiableDedekindZetaCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm2
import P.ClassFieldTheory.IdealLSeries.DifferentiableNeValuationIdentity
import P.ClassFieldTheory.IdealLSeries.MulEqExp
import P.ClassFieldTheory.IdealLSeries.ModulusIdentity
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepIdentity3
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepIdentity2
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.DedekindZetaExpIdentity
import P.ClassFieldTheory.ArtinReciprocity.OneLeCardIdeal
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def logInProof_139 {F : Type} [Field F] [NumberField F] (c : NumberFieldToFunIdealModulusData F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.heightOneSpectrumIcc n / (Real.log n : ℂ) else 0

private lemma logBound_662 (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have differentiableOnEqExp : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le differentiableOnEqExp),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 differentiableOnEqExp

private lemma lSeriesSummable_4 {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma lSeriesSummableLog_4 {F : Type} [Field F] [NumberField F] (c : NumberFieldToFunIdealModulusData F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (logInProof_139 c T) s := by
  refine lSeriesSummable_4 (c.lSeriesSummable hs) (Real.log 2)⁻¹ fun n => ?_
  unfold logInProof_139
  split_ifs
  · exact logBound_662 _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma pMembership_14 {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have hNeInProof : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self hNeInProof, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, hmemImpl⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at hmemImpl
  exact hprime.mem_of_pow_mem _ hmemImpl

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem galModulusIdentity (hr : NumberFieldIsGaloisCondition) (hhk : NumberFieldDifferentiableCondition)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : NumberFieldToFunIdealModulusData K) (c' : NumberFieldToFunIdealModulusData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : DifferentiableDedekindZetaCondition c' M) : DifferentiableDedekindZetaCondition c M := by
  classical
  choose d galModulusIdentity_2 hd using fun χ : Gal(K'/K) →* ℂˣ => modulusIdentity_2 c (IicPrimeCardCondition.galInProof hr χ)
  obtain ⟨R, hR⟩ := ArtinReciprocity.NormIndex.finitePlaceIsUnramifiedIn (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have hPowEqPolynomial : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → ArtinReciprocity.IdealIsMaximalCondition K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp isDedekindDomainHeightOneSpectrum_8
    obtain ⟨ℓ, hℓ, hmem⟩ := pMembership_14 p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, isDedekindDomainHeightOneSpectrum_8⟩, hℓ⟩, hmem⟩
  obtain ⟨A', hHA_2, hMatrixNeHA_2, hAevalIdentityTotalDegree⟩ := mulEqExp c' T hPowEqPolynomial
  choose A gam_3 hA0Impl hMatrixNonneg using fun χ : Gal(K'/K) →* ℂˣ => mulEqExp (d χ) T hPowEqPolynomial
  obtain ⟨f', -, hLSeries⟩ := differentiableNeValuationIdentity hhk c'
  choose F finiteDimensionalInProof_43 hSubIdentity_3 using fun χ : Gal(K'/K) →* ℂˣ => differentiableNeValuationIdentity hhk (d χ)
  obtain ⟨f, E, g, -, detFinThree_13, hgd, hfe, hE0, hfg⟩ := h
  have hsum : logInProof_139 c' T = ∑ χ ∈ IicPrimeCardCondition.submonoidDep K K', logInProof_139 (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold logInProof_139
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, submonoidDepIdentity hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := submonoidDepIdentity_3 hr hhk hab c c' hc' d hd
  have hkeyImpl : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ s * F χ s =
        (if (d χ).CharZeroSchemeCondition then s - 1 else 1) * exp (LSeries (logInProof_139 (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).lSeriesCoeff s = exp (LSeries (logInProof_139 (d χ) T) s) := hMatrixNonneg χ s hs
      rw [hSubIdentity_3 χ s hs, ← e]
      ring
    have e' : A' s * c'.lSeriesCoeff s = exp (LSeries (logInProof_139 c' T) s) := hAevalIdentityTotalDegree s hs
    have hL : ∑ χ ∈ IicPrimeCardCondition.submonoidDep K K', LSeries (logInProof_139 (d χ) T) s =
        LSeries (logInProof_139 c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => lSeriesSummableLog_4 (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      hLSeries s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have hNumEqBy : (1 : Gal(K'/K) →* ℂˣ) ∈ IicPrimeCardCondition.submonoidDep K K' := by simp [IicPrimeCardCondition.submonoidDep]
  have hagreeImpl : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have hvImpl := IicPrimeCardCondition.toFunAsIdeal (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (IicPrimeCardCondition.galInProof hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from hvImpl, mul_one]
  refine idealAbsNorm_11 hhk ⊤ top_ne_bot hagreeImpl ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ s) * (∏ χ ∈ (IicPrimeCardCondition.submonoidDep K K').erase 1, F χ s) * g s,
    finiteDimensionalInProof_43 1, hHA_2.mul detFinThree_13, ?_, hSubIdentity_3 1, fun s hs => mul_ne_zero (hMatrixNeHA_2 s hs) (hE0 s hs), ?_⟩
  · have absoluteValueInProof_13 : Differentiable ℂ (∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ) :=
      Differentiable.finsetProd fun χ _ => gam_3 χ
    have overInProof_24 : Differentiable ℂ (∏ χ ∈ (IicPrimeCardCondition.submonoidDep K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => finiteDimensionalInProof_43 χ
    rw [Finset.prod_fn] at absoluteValueInProof_13 overInProof_24
    exact (absoluteValueInProof_13.mul overInProof_24).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [hLSeries s hs, hfe s hs]
    have hprodImpl := hkeyImpl s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) hNumEqBy, hff] at hprodImpl
    calc F 1 s * ((∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ s) *
          (∏ χ ∈ (IicPrimeCardCondition.submonoidDep K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ IicPrimeCardCondition.submonoidDep K K', A χ s) *
          (F 1 s * ∏ χ ∈ (IicPrimeCardCondition.submonoidDep K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [hprodImpl]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
