import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.CoeffEqOne
import P.ClassFieldTheory.IdealLSeries.MulEqExp
import P.ClassFieldTheory.IdealLSeries.DifferentiableNeValuationIdentity

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem idealAbsNorm_13 (hhk : NumberFieldDifferentiableCondition) (c d : NumberFieldToFunIdealModulusData K) (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    (hc : c.CharZeroSchemeCondition) : d.CharZeroSchemeCondition := by
  classical
  by_contra hd
  set T : Finset ℕ := (Ideal.absNorm (a * c.modulus)).primeFactors with hTdef
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have inlInr : Ideal.absNorm (a * c.modulus) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact mul_ne_zero ha c.hModulusNeBot
  have hvalImpl : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → d.toFun v.asIdeal = 1 := by
    intro v hvImpl
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hnle : ¬ a * c.modulus ≤ v.asIdeal := by
      intro hle
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact v.isPrime.ne_top
      have hmem : (Ideal.absNorm v.asIdeal).minFac ∈ T :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, (Nat.minFac_dvd _).trans hdvd, inlInr⟩
      exact hvImpl _ hmem (Nat.minFac_dvd _)
    have hna : ¬ a ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_left.trans hle)
    have hnm : ¬ c.modulus ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_right.trans hle)
    have hcop : IsCoprime v.asIdeal c.modulus :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hnm (le_sup_right.trans e.ge)))
    rw [← h v.asIdeal hmax hna]
    exact hc v.asIdeal v.ne_bot hcop
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → d.heightOneSpectrumIcc n = (NumberFieldToFunIdealModulusData.ackMembership K).heightOneSpectrumIcc n := by
    intro n hn
    unfold NumberFieldToFunIdealModulusData.heightOneSpectrumIcc
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    by_cases zMod_270 : Ideal.absNorm v.asIdeal ^ k = n
    · have hk1Impl : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hvImpl : ∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun ℓ hℓ hdvd =>
        hn ℓ hℓ (by rw [← zMod_270]; exact dvd_pow hdvd (by omega))
      rw [if_pos zMod_270, if_pos zMod_270, hvalImpl v hvImpl]
      rfl
    · rw [if_neg zMod_270, if_neg zMod_270]
  obtain ⟨AdImpl, hAdd, -, gam_3⟩ := mulEqExp d T hT
  obtain ⟨A1, extInProof_46, hAckMembership_2, hA1⟩ := mulEqExp (NumberFieldToFunIdealModulusData.ackMembership K) T hT
  have hBallMembership : ∀ s : ℂ, 1 < s.re → AdImpl s * d.lSeriesCoeff s = A1 s * dedekindZeta K s := by
    intro s hs
    rw [gam_3 s hs, ← NumberFieldToFunIdealModulusData.ackMembershipEqDedekindZeta (K := K) s, hA1 s hs]
    congr 2
    funext n
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, if_pos hn, hvm n hn]
    · rw [if_neg hn, if_neg hn]
  obtain ⟨f, hfd, hf⟩ := differentiableNeValuationIdentity hhk d
  have hf' : ∀ s : ℂ, 1 < s.re → f s = d.lSeriesCoeff s := fun s hs => by
    rw [hf s hs, if_neg hd, one_mul]
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - 1) * (AdImpl x * f x)) :=
    (continuous_ofReal.sub continuous_const).mul
      ((hAdd.continuous.comp continuous_ofReal).mul (hfd.continuous.comp continuous_ofReal))
  have h0 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (AdImpl x * f x)) (𝓝[>] 1) (𝓝 0) := by
    convert (hcont.tendsto 1).mono_left nhdsWithin_le_nhds using 2
    simp
  have hTendstoEqBy_11 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    convert ((extInProof_46.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds
      using 2 <;> simp [Function.comp_def]
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (AdImpl x * f x)) (𝓝[>] 1)
      (𝓝 (A1 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (hTendstoEqBy_11.mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [hf' x hx', hBallMembership x hx']
    ring
  have heq := tendsto_nhds_unique h0 h1
  exact mul_ne_zero (hAckMembership_2 1 (by simp)) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    heq.symm

theorem iffDeduction (hhk : NumberFieldDifferentiableCondition) {c d : NumberFieldToFunIdealModulusData K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p) :
    c.CharZeroSchemeCondition ↔ d.CharZeroSchemeCondition :=
  ⟨idealAbsNorm_13 hhk c d a ha h,
    idealAbsNorm_13 hhk d c a ha fun p hp hap => (h p hp hap).symm⟩

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
