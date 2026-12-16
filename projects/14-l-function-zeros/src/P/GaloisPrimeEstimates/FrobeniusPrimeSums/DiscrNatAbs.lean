module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnEqExp
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank

@[expose] public section

namespace ZeroFreeHalfPlane

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
noncomputable def dedekindZetaInProof (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ identityFrobeniusPrimes L then (n : ℝ) ^ (-(1 + ε)) else 0

noncomputable def primeCardIdeal (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (countPrimeIdealsOfNorm L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem nNotMem {n : ℕ} (hd : (n : ℤ) ∣ discr L) : n ∉ identityFrobeniusPrimes L := by
  rintro ⟨_, h⟩
  simp [frobeniusWeight, hd] at h

theorem valueNonneg_448 (ε : ℝ) (n : ℕ) : 0 ≤ dedekindZetaInProof L ε n := by
  unfold dedekindZetaInProof
  split_ifs <;> positivity

theorem summableInProof_6 {ε : ℝ} (hε : 0 < ε) : Summable (dedekindZetaInProof L ε) := by
  refine Summable.of_nonneg_of_le (valueNonneg_448 L ε) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1))
  unfold dedekindZetaInProof
  split_ifs
  · exact le_rfl
  · positivity

theorem sumEqPrimes_3 (ε : ℝ) :
    ((∑' n, primeCardIdeal L ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (countPrimeIdealsOfNorm L p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, primeCardIdeal L ε n =
      ∑' p : Nat.Primes, (countPrimeIdealsOfNorm L p : ℝ) * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by
        by_contra h
        simp only [Set.mem_ofPred_eq] at h
        exact hn (by simp [primeCardIdeal, h]))]
    exact tsum_congr fun p => by simp [primeCardIdeal, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

noncomputable def discrNatAbs_6 : Finset ℕ :=
  (discr L).natAbs.primeFactors

theorem primeIff_5 {n : ℕ} : n ∈ discrNatAbs_6 L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
  rw [discrNatAbs_6, Nat.mem_primeFactors, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem finrankIdentity_90 [IsGalois ℚ L] (ε : ℝ) (n : ℕ) :
    primeCardIdeal L ε n = Module.finrank ℚ L * dedekindZetaInProof L ε n +
      if n ∈ discrNatAbs_6 L then primeCardIdeal L ε n else 0 := by
  by_cases hD : n ∈ discrNatAbs_6 L
  · have hs := nNotMem L ((primeIff_5 L).1 hD).2
    simp [dedekindZetaInProof, hs, hD]
  · simp only [hD, ↓reduceIte, add_zero]
    by_cases hp : n.Prime
    · have hd : ¬ (n : ℤ) ∣ discr L := fun h => hD ((primeIff_5 L).2 ⟨hp, h⟩)
      simp only [primeCardIdeal, hp, ↓reduceIte, cardIdealEqFinrank L hp hd, dedekindZetaInProof]
      split_ifs <;> simp
    · have hs : n ∉ identityFrobeniusPrimes L := fun h => hp h.1
      simp [primeCardIdeal, dedekindZetaInProof, hp, hs]

theorem valueNonneg_382 (ε : ℝ) (n : ℕ) : 0 ≤ primeCardIdeal L ε n := by
  unfold primeCardIdeal
  split_ifs <;> positivity

theorem cardIdealBound {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    primeCardIdeal L ε n ≤ countPrimeIdealsOfNorm L n := by
  unfold primeCardIdeal
  split_ifs with hp
  · have h1 : (n : ℝ) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    calc (countPrimeIdealsOfNorm L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) ≤ (countPrimeIdealsOfNorm L n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = countPrimeIdealsOfNorm L n := mul_one _
  · exact Nat.cast_nonneg _

open scoped Classical in
theorem sumEqFinrank_4 [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, primeCardIdeal L ε n =
      Module.finrank ℚ L * ∑' n, dedekindZetaInProof L ε n + ∑ n ∈ discrNatAbs_6 L, primeCardIdeal L ε n := by
  have hfin : ∀ n ∉ discrNatAbs_6 L,
      (if n ∈ discrNatAbs_6 L then primeCardIdeal L ε n else 0) = 0 := fun n hn => by simp [hn]
  rw [tsum_congr (finrankIdentity_90 L ε), Summable.tsum_add ((summableInProof_6 L hε).mul_left _)
    (summable_of_ne_finset_zero hfin), tsum_mul_left, tsum_eq_sum hfin]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

theorem existsFinrankLog [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, dedekindZetaInProof L ε n - Real.log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := differentiableOnEqExp_2 L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖ with hMaxSqrtEqMax
  have hρ : ρ ≠ 0 := by
    rw [hMaxSqrtEqMax, Complex.norm_real]
    exact norm_ne_zero_iff.mpr (dedekindZeta_residue_ne_zero L)
  set K' : ℝ := ∑ n ∈ discrNatAbs_6 L, (countPrimeIdealsOfNorm L n : ℝ) with hK'
  have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hContDiffOnIdentity : ContinuousAt h 1 :=
    (hh.differentiableAt (hopen.mem_nhds (show (1 : ℝ) / 2 < (1 : ℂ).re by
      rw [Complex.one_re]; norm_num))).continuousAt
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hw1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 1 < 1 + ε
      have : (0 : ℝ) < ε := hε
      linarith
  have hres := ((Real.continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)
  have hMetricIdentity := (Metric.tendsto_nhds.mp hres) 1 one_pos
  have hh1Impl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    hw.eventually (hContDiffOnIdentity.norm.eventually (eventually_lt_nhds (by linarith)))
  refine ⟨(|Real.log ρ| + 1) + (‖h 1‖ + 1) + K', ?_⟩
  filter_upwards [hMetricIdentity, hh1Impl, self_mem_nhdsWithin] with ε hl hb hε
  have hε0 : (0 : ℝ) < ε := hε
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with starInProof_8
  have hreImpl : 1 < w.re := by
    rw [starInProof_8, Complex.ofReal_re]
    linarith
  set S := ∑' n, primeCardIdeal L ε n with hS
  have hnorm : ‖dedekindZeta L w‖ = Real.exp (S + (h w).re) := by
    rw [heq w hreImpl, ← sumEqPrimes_3, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have hContDiffAtIdentity_5 : Real.log ‖dedekindZeta L w‖ = S + (h w).re := by
    rw [hnorm, Real.log_exp]
  have hpos : 0 < ‖dedekindZeta L w‖ := by
    rw [hnorm]
    exact Real.exp_pos _
  have hl' : |Real.log ε + Real.log ‖dedekindZeta L w‖ - Real.log ρ| < 1 := by
    have e : ‖(((1 + ε : ℝ) : ℂ) - 1) * dedekindZeta L w‖ = ε * ‖dedekindZeta L w‖ := by
      rw [norm_mul]
      congr 1
      rw [show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
    rw [← Real.log_mul hε0.ne' hpos.ne', ← e, ← Real.dist_eq]
    simpa [Function.comp_def, starInProof_8] using hl
  have hD := sumEqFinrank_4 L hε0
  have hD0 : 0 ≤ ∑ n ∈ discrNatAbs_6 L, primeCardIdeal L ε n :=
    Finset.sum_nonneg fun n _ => valueNonneg_382 L ε n
  have hD1 : ∑ n ∈ discrNatAbs_6 L, primeCardIdeal L ε n ≤ K' :=
    Finset.sum_le_sum fun n _ => cardIdealBound L hε0 n
  have hByIdentity_7 : |(h w).re| ≤ ‖h 1‖ + 1 := (Complex.abs_re_le_norm _).trans hb.le
  have hLogEqBy_244 : |Real.log ε + Real.log ‖dedekindZeta L w‖| ≤ |Real.log ρ| + 1 := by
    have := abs_sub_abs_le_abs_sub (Real.log ε + Real.log ‖dedekindZeta L w‖) (Real.log ρ)
    linarith
  have hkeyImpl : Module.finrank ℚ L * ∑' n, dedekindZetaInProof L ε n - Real.log (1 / ε) =
      (Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ discrNatAbs_6 L, primeCardIdeal L ε n := by
    rw [hContDiffAtIdentity_5, one_div, Real.log_inv, hS, hD]
    ring
  rw [hkeyImpl]
  calc |(Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ discrNatAbs_6 L, primeCardIdeal L ε n|
      ≤ |Real.log ε + Real.log ‖dedekindZeta L w‖| + |(h w).re| +
          |∑ n ∈ discrNatAbs_6 L, primeCardIdeal L ε n| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|Real.log ρ| + 1) + (‖h 1‖ + 1) + K' := by
        rw [abs_of_nonneg hD0]
        linarith

end ZeroFreeHalfPlane
