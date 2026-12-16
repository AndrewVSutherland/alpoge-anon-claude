import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.HeightOneSpectrum
import P.ClassFieldTheory.IdealLSeries.CardIdentity
import P.ClassFieldTheory.IdealLSeries.LogLeCard
import P.ClassFieldTheory.IdealLSeries.HeightOneSpectrumIdentity2
import P.ClassFieldTheory.IdealLSeries.IicLeLog2
import P.ClassFieldTheory.IdealLSeries.IicIdentity2
import P.ClassFieldTheory.ExplicitFormulaBounds.DiscrAbsDiscrGtTwo

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem logNonneg_103 (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _

private theorem idealBound_3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := InfinitePlaceIsDedekindDomainTheory.primeEqPow v
  rw [he]
  exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

private theorem iccEqZero {X : Type} [AddCommMonoid X] (a n : ℕ) (h : n < a)
    (f : ℕ → X) : ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => if_neg ?_
  have hk1Impl : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have : a ≤ a ^ k := Nat.le_self_pow hk1Impl a
  omega

private theorem heightOneSpectrumEqIcc {X : Type} [AddCommMonoid X] (n M : ℕ) (hNLeAdd : n ≤ M)
    (f : HeightOneSpectrum (𝓞 K) → ℕ → X) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) =
    ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro v hvImpl
  rw [Function.mem_support] at hvImpl
  by_contra hvs
  apply hvImpl
  apply iccEqZero
  by_contra h
  exact hvs (hs v (by omega))

open scoped Classical in
private theorem iccIdentity_13 (σ : Gal(L/K)) (n M : ℕ) (hNLeAdd : n ≤ M)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    heightOneSpectrumIcc_4 σ n = ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) := by
  unfold heightOneSpectrumIcc_4
  simp only [ite_and]
  exact heightOneSpectrumEqIcc n M hNLeAdd _ s hs

open scoped Classical in
private theorem idealEqCard (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (n k : ℕ) (hk : 1 ≤ k) :
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k else 0).im = 0 ∧
    (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k else 0).re ∧
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k else 0).re -
      (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if v ∈ heightOneSpectrum_15 K L then (if Ideal.absNorm v.asIdeal ^ k = n then
        (Nat.card Gal(L/K) : ℝ) / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
  have hl := logNonneg_103 v
  by_cases hvImpl : v ∈ heightOneSpectrum_15 K L
  · have hc : ¬ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ :=
      fun ⟨τ, _, hτ⟩ => vNotMem hvImpl τ hτ
    obtain ⟨h1, h2, h3⟩ := cardIdentity_114 hr hab σ v hk hvImpl
    rw [if_pos hvImpl, if_neg hc]
    split_ifs with hn
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1]
      refine ⟨by ring, by simpa using mul_nonneg hl h2, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp
  · rw [galIdentity_5 hr hab σ v hk hvImpl, if_neg hvImpl]
    split_ifs with hn hc
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp only [Complex.natCast_re, Complex.natCast_im]
      refine ⟨by ring, by rw [mul_comm], by rw [mul_comm]; simp⟩
    · simp
    · simp

theorem valueEqZero_570 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (zModIdentity_42 hr σ n).im = 0 := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n).toFinset :=
    fun v hvImpl => (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n).mem_toFinset.mpr hvImpl
  rw [heightOneSpectrumIdentity_3, heightOneSpectrumEqIcc n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k) _ hs,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (idealEqCard hr hab σ v n k (Finset.mem_Icc.mp hk).1).1

theorem cardBound_203 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * heightOneSpectrumIcc_4 σ n ≤ (zModIdentity_42 hr σ n).re := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n).toFinset :=
    fun v hvImpl => (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n).mem_toFinset.mpr hvImpl
  rw [heightOneSpectrumIdentity_3, heightOneSpectrumEqIcc n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k) _ hs,
    iccIdentity_13 σ n n le_rfl _ hs, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (idealEqCard hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.1

theorem iicLeLog_4 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((zModIdentity_42 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * heightOneSpectrumIcc_4 σ n) ≤
      2 * cfInProof_3 L * Real.log x := by
  classical
  set N := ⌊x⌋₊ with hXIdentity_2
  set g : ℝ := (Nat.card Gal(L/K) : ℝ) with hgdef
  set R' := (differentIdealDifferentIdealNeBot_2 (K := K) (L := L)).toFinset with hR'
  set U := (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) N).toFinset ∪ R' with hU
  have hsU : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ N → v ∈ U :=
    fun v hvImpl => Finset.mem_union_left _ ((InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) N).mem_toFinset.mpr hvImpl)
  have hstepImpl : ∀ n ∈ Finset.Iic N, (zModIdentity_42 hr σ n).re - g * heightOneSpectrumIcc_4 σ n ≤
      ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ heightOneSpectrum_15 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
    intro n hn
    have hnN : n ≤ N := Finset.mem_Iic.mp hn
    rw [heightOneSpectrumIdentity_3, heightOneSpectrumEqIcc n N hnN
      (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k) _ hsU,
      iccIdentity_13 σ n N hnN _ hsU, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (idealEqCard hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.2
  have hfilt : U.filter (· ∈ heightOneSpectrum_15 K L) = R' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, U, R']
    tauto
  have hg : 0 < g := by
    rw [hgdef]; exact_mod_cast Nat.card_pos
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have isIntegralInProof_183 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hGLeLamIdentity : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hLogEqLogLeLog_27 : Real.log N ≤ Real.log x := Real.log_le_log hNpos isIntegralInProof_183
  have hD : 0 ≤ cfInProof_3 L := valueNonneg_94 L
  have hl2Impl : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (R'.card : ℝ) * Real.log 2 ≤ 2 / g * cfInProof_3 L := by
    calc (R'.card : ℝ) * Real.log 2 = ∑ v ∈ R', Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R', Real.log (Ideal.absNorm v.asIdeal) := by
          refine Finset.sum_le_sum fun v _ => Real.log_le_log (by norm_num) ?_
          exact_mod_cast idealBound_3 v
      _ = ∑ᶠ v ∈ heightOneSpectrum_15 K L, Real.log (Ideal.absNorm v.asIdeal) :=
          (finsum_mem_eq_finite_toFinset_sum _ differentIdealDifferentIdealNeBot_2).symm
      _ ≤ 2 / g * cfInProof_3 L := logLeCard_8
  have h3 : (R'.card : ℝ) * Real.log 2 * g ≤ 2 * cfInProof_3 L := by
    have e : 2 / g * cfInProof_3 L * g = 2 * cfInProof_3 L := by field_simp
    calc (R'.card : ℝ) * Real.log 2 * g ≤ 2 / g * cfInProof_3 L * g :=
          mul_le_mul_of_nonneg_right hcard hg.le
      _ = 2 * cfInProof_3 L := e
  calc ∑ n ∈ Finset.Iic N, ((zModIdentity_42 hr σ n).re - g * heightOneSpectrumIcc_4 σ n)
      ≤ ∑ n ∈ Finset.Iic N, ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ heightOneSpectrum_15 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) :=
        Finset.sum_le_sum hstepImpl
    _ = ∑ v ∈ U, ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if v ∈ heightOneSpectrum_15 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := Finset.sum_comm
    _ = ∑ v ∈ U, (if v ∈ heightOneSpectrum_15 K L then g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvImpl
        · simp only [Finset.mul_sum, mul_ite, mul_zero]
        · simp
    _ = ∑ v ∈ R', g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [← Finset.sum_filter, hfilt]
    _ ≤ ∑ v ∈ R', g / 2 * Real.log N := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact iicLeLog_5 _ N (idealBound_3 v)
    _ = (R'.card : ℝ) * (g / 2 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R'.card : ℝ) * g * Real.log N * (1 / 2) := by ring
    _ ≤ (R'.card : ℝ) * g * Real.log N * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2Impl (by positivity)
    _ = ((R'.card : ℝ) * Real.log 2 * g) * Real.log N := by ring
    _ ≤ (2 * cfInProof_3 L) * Real.log N := mul_le_mul_of_nonneg_right h3 hGLeLamIdentity
    _ ≤ 2 * cfInProof_3 L * Real.log x := mul_le_mul_of_nonneg_left hLogEqLogLeLog_27 (by positivity)

end

end IicPrimeCardCondition
end DeductionImpl
