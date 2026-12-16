import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.DifferentiableDedekindZetaCondition
import P.ClassFieldTheory.IdealLSeries.MulEqExp
import P.ClassFieldTheory.IdealLSeries.DifferentiableNeValuationIdentity
import P.ClassFieldTheory.IdealLSeries.IffDeduction

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem idealAbsNorm_11 (hhk : NumberFieldDifferentiableCondition) {c d : NumberFieldToFunIdealModulusData K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    {M : Type} [Field M] [NumberField M] (hd : DifferentiableDedekindZetaCondition d M) : DifferentiableDedekindZetaCondition c M := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, hAevalDistinct_2, hidImpl⟩ := hd
  set T : Finset ℕ := (Ideal.absNorm a).primeFactors with hTdef
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hNa : Ideal.absNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → c.heightOneSpectrumIcc n = d.heightOneSpectrumIcc n := by
    intro n hn
    unfold NumberFieldToFunIdealModulusData.heightOneSpectrumIcc
    refine finsum_congr (fun v => Finset.sum_congr rfl (fun k hk => ?_))
    split_ifs with zMod_270
    · have hk1Impl : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ a ≤ v.asIdeal := by
        intro hle
        have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm a := Ideal.absNorm_dvd_absNorm_of_le hle
        have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
          intro h1
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        obtain ⟨p, hp, hpvImpl⟩ := Nat.exists_prime_and_dvd hne1
        have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, hpvImpl.trans hdvd, hNa⟩
        apply hn p hpT
        rw [← zMod_270]
        exact hpvImpl.trans (dvd_pow_self _ (by omega))
      rw [h v.asIdeal v.isMaximal hnot]
    · rfl
  obtain ⟨castInProof_2, hasCompactSupportInProof_5, hCastDeduction, hCastDeduction_2⟩ := DeductionImpl.InfinitePlaceIsMaximalTheory.mulEqExp c T hT
  obtain ⟨AdImpl, gam_3, hGamDeduction_2, hGamDeduction⟩ := DeductionImpl.InfinitePlaceIsMaximalTheory.mulEqExp d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.heightOneSpectrumIcc n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.heightOneSpectrumIcc n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have hCoeffMemL : ∀ s : ℂ, 1 < s.re → castInProof_2 s * c.lSeriesCoeff s = AdImpl s * d.lSeriesCoeff s := by
    intro s hs
    rw [hCastDeduction_2 s hs, hGamDeduction s hs, hS]
  have hP : c.CharZeroSchemeCondition ↔ d.CharZeroSchemeCondition := DeductionImpl.InfinitePlaceIsMaximalTheory.iffDeduction hhk a ha h
  obtain ⟨traceEqZero, hfc, hDeduction⟩ := DeductionImpl.InfinitePlaceIsMaximalTheory.differentiableNeValuationIdentity hhk c
  classical
  refine ⟨traceEqZero, fun s ↦ AdImpl s * E s, fun s ↦ castInProof_2 s * g s, hfc, gam_3.mul hE, hasCompactSupportInProof_5.mul hg, hDeduction, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (hGamDeduction_2 s hs) (hAevalDistinct_2 s hs)
  · intro s hs
    have hpr : (if c.CharZeroSchemeCondition then s - 1 else 1) = (if d.CharZeroSchemeCondition then s - 1 else 1) := by
      by_cases hc : c.CharZeroSchemeCondition
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := hidImpl s hs
    have h2 := hCoeffMemL s hs
    have h3 := hDeduction s hs
    have h4 := hfeq s hs
    calc traceEqZero s * (castInProof_2 s * g s) = (if c.CharZeroSchemeCondition then s - 1 else 1) * (castInProof_2 s * c.lSeriesCoeff s) * g s := by
          rw [h3]; ring
      _ = (if d.CharZeroSchemeCondition then s - 1 else 1) * (AdImpl s * d.lSeriesCoeff s) * g s := by rw [hpr, h2]
      _ = AdImpl s * (f s * g s) := by rw [h4]; ring
      _ = AdImpl s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
