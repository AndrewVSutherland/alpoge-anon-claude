import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.IsogenyEstimates.Frame
import P.EllipticTranscendence.IsogenyEstimates.Subfield
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldAlgebraicNumbersCondition
import P.EllipticTranscendence.IsogenyEstimates.AlgebraicClosureCore

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.OneLtAbsNormMaxSynthPendingDepthTheory

open IsogenyEstimates IsogenyEstimates.F IsogenyEstimates.G NumberField IsDedekindDomain

theorem logLeMul_38 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have h6Impl : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem iccLeLog (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem hNposCore : FrCondition := by
  intro polynomialPadicAlgCl_2 hMap_2 frInProof_2 hunitInProof_6 hAb K _ _ W _ N T hSet fr subalgebraInProof_15 hKBound_3
  classical
  have hNpos := hSet.1
  have hM1 : 1 ≤ Core.coreInProof_2 subalgebraInProof_15 := Nat.one_le_pow _ _ (by omega)
  by_cases extInProof_19 : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.coreInProof_2 subalgebraInProof_15 : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.coreInProof_2 subalgebraInProof_15 : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases polynomialPadicAlgCl_2 K W N T hSet extInProof_19 fr subalgebraInProof_15 hKBound_3 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨hnfImpl, hMem_20, hsub, -⟩ := frInProof_2 K W N T hSet fr
  have hK0 : fr.lamDivMem ≠ 0 := fun h => CoeIsUnitTheory.lamNeZero_3 fr (congrArg Subtype.val h)
  have hK1 : fr.lamDivMem ≠ 1 := fun h => CoeIsUnitTheory.lamNeOne fr (congrArg Subtype.val h)
  obtain ⟨hR0Impl, S, hS, hRS⟩ := hunitInProof_6 (intermediateFieldAlgebraicClosure W) fr.lamDivMem hK0 hK1
  let ι : intermediateFieldAlgebraicClosure W →+* KInProof fr T :=
    (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)).codRestrict (KInProof fr T) (fun a => hsub a a.2)
  have hD := (hMap_2 (intermediateFieldAlgebraicClosure W) fr.lamDivMem (KInProof fr T) ι).2
  have hn0Impl : 1 ≤ Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) := Module.finrank_pos
  have hFinrankIdentity_35 : Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) ≤ Module.finrank ℚ (intermediateFieldAlgebraicClosure W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (intermediateFieldInProof_16 fr.lamDivMem).val.toLinearMap) Subtype.val_injective
  have hd0Impl : (0 : ℝ) < (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have hLogIdentity_10 : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) * logFinrank_8 (intermediateFieldAlgebraicClosure W) fr.lamDivMem := by
    rw [hRS]; field_simp
  generalize Core.coreInProof_2 subalgebraInProof_15 = M at *
  set P := (discr (intermediateFieldInProof_16 fr.lamDivMem)).natAbs.primeFactors with hPdef
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let supportLeLog : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (intermediateFieldAlgebraicClosure W)), (p : 𝓞 (intermediateFieldAlgebraicClosure W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (intermediateFieldAlgebraicClosure W) fr.lamDivMem = 1 ∧ v.valuation (intermediateFieldAlgebraicClosure W) (1 - fr.lamDivMem) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have e3Impl := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) supportLeLog (fun p => Real.log p)
  have b1Impl : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    logLeMul_38 _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have b2Impl : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := iccLeLog ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have b3Impl : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter supportLeLog, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set fEqFinrank := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter supportLeLog with hC3
    have hPrimeIdentity_6 : ∀ p ∈ fEqFinrank, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ fEqFinrank, ∃ v ∈ S, (p : 𝓞 (intermediateFieldAlgebraicClosure W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, hvImpl, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, hvImpl⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 primorialInProof_5 primorialInProof_6 using hch
    have hinj : ∀ x ∈ fEqFinrank.attach, ∀ y ∈ fEqFinrank.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := primorialInProof_6 y.1 y.2
      rw [← hxy] at hy
      have h5 := ((hAb (intermediateFieldAlgebraicClosure W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (hPrimeIdentity_6 x.1 x.2) (primorialInProof_6 x.1 x.2)).2 (y.1 : ℤ)
      have h6Impl : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast h6Impl
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hPrimeIdentity_6 x.1 x.2) (hPrimeIdentity_6 y.1 y.2)).1 h7)
    calc ∑ p ∈ fEqFinrank, Real.log p = ∑ x ∈ fEqFinrank.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach fEqFinrank (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ fEqFinrank.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (hPrimeIdentity_6 x.1 x.2).pos
          · exact ((hAb (intermediateFieldAlgebraicClosure W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (hPrimeIdentity_6 x.1 x.2) (primorialInProof_6 x.1 x.2)).1
      _ = ∑ v ∈ fEqFinrank.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (intermediateFieldAlgebraicClosure W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hvImpl
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hvImpl
            exact primorialInProof_5 x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have b4Impl := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ supportLeLog p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, hPowEqLeSelfPow_6⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, hNLeAdd⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, hPowEqLeSelfPow_6, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v hvImpl
    by_contra hcon
    exact hnb ⟨v, hvImpl, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) * logFinrank_8 (intermediateFieldAlgebraicClosure W) fr.lamDivMem +
      (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / subalgebraInProof_15 + (M : ℝ)) := by
    rw [hLogIdentity_10] at b3Impl
    linarith
  have hLogIdentity_248 : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have hCoeffNeMapZero : (1 : ℝ) ≤ (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) := by exact_mod_cast hn0Impl
  have hFinrankIdentity_24 : (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) ≤ (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) := by exact_mod_cast hFinrankIdentity_35
  have hrd : logNumberField_2 (intermediateFieldInProof_16 fr.lamDivMem) ≤ (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold logNumberField_2
    have hpos : (0 : ℝ) < (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) := by ring
    linarith
  calc logNumberField_2 (intermediateFieldInProof_16 fr.lamDivMem) ≤ (Module.finrank ℚ (intermediateFieldInProof_16 fr.lamDivMem) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right hFinrankIdentity_24 hLogIdentity_248
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig hd0Impl.le



end IsogenyEstimates.F.OneLtAbsNormMaxSynthPendingDepthTheory

namespace IsogenyEstimates.F

theorem primorialInProof_2 : FrCondition := OneLtAbsNormMaxSynthPendingDepthTheory.hNposCore

end IsogenyEstimates.F
