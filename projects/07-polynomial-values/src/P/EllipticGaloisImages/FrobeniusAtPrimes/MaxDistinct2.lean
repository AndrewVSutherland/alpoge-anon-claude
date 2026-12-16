module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.AsIdealLeFinrank
public import P.EllipticGaloisImages.FrobeniusAtPrimes.LogLeMax2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sumBound_55 (A B : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  have := Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)
  linarith

private lemma isCoprimeIsCoprimeIffCoprime_3 {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊤)
    {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (hNeInProof : l ≠ l') (h : (l : 𝓞 K) ∈ I)
    (h' : (l' : 𝓞 K) ∈ I) : False := by
  have hc : IsCoprime (l : ℤ) (l' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 hNeInProof)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 K))
  apply hI
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma logLeMul_35 (d : ℝ) (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have hm2Impl : 3 * Real.log 2 ≤ 3 * d * Real.log 2 := by nlinarith
  nlinarith

theorem maxDistinct (errInProof_16 : NumberFieldPrimeCondition_2) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ maxInProof_11 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧
      (l : ℝ) ≤ maxInProof_11 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, vAdd q (x k) = 0 := by
  classical
  choose S hSp hCNeAdd hSMembership_2 using fun k => asIdealLeFinrank_2 (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have hPowEqPolynomial : ∀ l ∈ T, l.Prime := by
    intro l hl
    rw [hT, Finset.mem_union] at hl
    rcases hl with hl | hl
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.1 hl]; exact Nat.prime_three
    · simp only [Finset.mem_union] at hl
      rcases hl with ((hl | hl) | hl) | hl
      · exact hSp 0 l hl
      · exact hSp 1 l hl
      · exact hSp 2 l hl
      · exact hSp 3 l hl
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have differentiableOnEqExp : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have hFactorialIdentity_2 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K * (h + 9) := by
    have epsInProof_12 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sumBound_55 {2, 3} (S 0 ∪ S 1 ∪ S 2 ∪ S 3) differentiableOnEqExp
    have hu1 := sumBound_55 (S 0 ∪ S 1 ∪ S 2) (S 3) differentiableOnEqExp
    have hu2 := sumBound_55 (S 0 ∪ S 1) (S 2) differentiableOnEqExp
    have hu3 := sumBound_55 (S 0) (S 1) differentiableOnEqExp
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := logLeMul_35 (finrank ℚ K) hd1Impl
    have h0 := hSMembership_2 0
    have h1 := hSMembership_2 1
    have h2 := hSMembership_2 2
    have h3 := hSMembership_2 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K * (h + 9) := by nlinarith
  obtain ⟨l, hl, hLogBound_42, hlb, q, hIsMaximalIdentity, hlq, hqnImpl⟩ :=
    errInProof_16 K T (8 * finrank ℚ K * (h + 9)) hPowEqPolynomial hS0 hFactorialIdentity_2
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hB := logLeMax_5 (finrank ℚ K) (discr K).natAbs h Module.finrank_pos hD hh
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at hB
  have hlB : (l : ℝ) ≤ maxInProof_11 (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have hl2Impl : l ≠ 2 := fun e => hLogBound_42 (by rw [hT, e]; simp)
  have realInProof_36 : l ≠ 3 := fun e => hLogBound_42 (by rw [hT, e]; simp)
  have hLBound : 5 ≤ l := by
    by_contra hlt
    have isUnitInProof_123 := hl.two_le
    interval_cases l
    · exact hl2Impl rfl
    · exact realInProof_36 rfl
    · exact absurd hl (by norm_num)
  by_cases hlpImpl : l = p
  · left
    rw [← hlpImpl]
    exact hlB
  · right
    have hQNeIdeal : q ≠ ⊥ := by
      intro e
      rw [e, Ideal.absNorm_bot] at hqnImpl
      exact hl.ne_zero hqnImpl.symm
    refine ⟨l, ⟨q, hIsMaximalIdentity.isPrime, hQNeIdeal⟩, hl, hLBound, hlpImpl, hlB, hqnImpl, fun k => ?_⟩
    by_contra hk
    obtain ⟨l', hSMembership_5, hPowOfDvd⟩ := hCNeAdd k ⟨q, hIsMaximalIdentity.isPrime, hQNeIdeal⟩ hk
    have hTMembership_4 := hsub k hSMembership_5
    exact isCoprimeIsCoprimeIffCoprime_3 hIsMaximalIdentity.ne_top hl (hPowEqPolynomial l' hTMembership_4) (fun e => hLogBound_42 (e ▸ hTMembership_4)) hlq hPowOfDvd

end Corollaries
