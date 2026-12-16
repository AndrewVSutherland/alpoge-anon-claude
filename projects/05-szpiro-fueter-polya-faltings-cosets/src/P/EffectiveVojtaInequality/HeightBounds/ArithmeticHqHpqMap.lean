module
public import P.EffectiveVojtaInequality.HeightBounds.PrimeSpectrumLast
public import P.EffectiveVojtaInequality.HeightBounds.RingOfIntegersEquiv
public import P.VarietiesOverNumberFields.LogWronskianCovers.Derivation

@[expose] public section

namespace Arithmetic.V.LastSumUnivCastSuccTheory

open MvPolynomial AbcStatement NumberField Height

variable {k : ℕ}

theorem aevalEqAlgebraMap_2 {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem aevalEqEval_16 {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem mvPolynomialEqZero_56 (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (algebraMapMvPolynomial_2 k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (mvPolynomialInProof_499 k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) (aeval (mvPolynomialInProof_499 k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (mvPolynomialInProof_499 k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem arithmeticGt_12 (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    Arithmetic.V.PairForm.MvPolynomialIsHomogeneousCondition_37 (pairInProof_5 k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have hIdealEqHa : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (mvPolynomialInProof_499 k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [mvPolynomialEqOne_13, map_one, div_self hIdealEqHa]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, mvPolynomialEqSum_13]
        simp only [map_neg, map_add, map_one, map_sum, aeval_X]
        have hs : ((a 0 : ℤ) : ℚ) + ∑ j : Fin k, (a j.castSucc.succ : ℚ) + a (Fin.last (k + 1)) = 0 := by
          have h := hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last] at h
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          push_cast at h'
          linarith
        rw [← Finset.sum_div]
        field_simp
        linear_combination -hs
      | cast j => rw [mvPolynomialIdentity_155, aeval_X]
  have h := mvPolynomialEqZero_56 p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem prodIdentity_156 (i : Fin (k + 2)) :
    arithmeticInProof_255 i * ∏ j, algebraMapMvPolynomial_2 k j = algebraMapMvPolynomial_2 k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => valueNeZero_112 k j)

theorem pairIdentity_16 {A : Subalgebra ℚ (pairInProof_5 k).K}
    (hx : ∀ b, (pairInProof_5 k).x b ∈ A) (hf : ∀ i, arithmeticInProof_255 i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨arithmeticInProof_255 i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(pairInProof_5 k).x j, hx j⟩ =
      φ ⟨(pairInProof_5 k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finset_prod]
  exact prodIdentity_156 i

theorem aevalNeZero_54 {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (hPolynomialEqZero_2 : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have hIdealEqHa : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, aevalEqAlgebraMap_2 hG, aevalEqEval_16]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hIdealEqHa)) (Int.cast_ne_zero.2 hPolynomialEqZero_2)

theorem aevalEqZero_134 :
    aeval (algebraMapMvPolynomial_2 k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact sumEqZero_7 k

theorem oneLeAbcStatement (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem divPosPair (hpts : Arithmetic.V.PairForm.PairSubalgebraCondition_3)
    (hV : PairCondition_2) : MvPolynomialIsHomogeneousCondition_15 := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hAddIdentity_27 : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε hAddIdentity_27
  obtain ⟨U, C, hU⟩ := hV (pairInProof_5 k) 1 0 (k + 2) (fun i => arithmeticInProof_255 i)
    (fun i => lastUnfold i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, hCoeffEqBy, hEvalNeZero, hPair_4⟩ := hpts (pairInProof_5 k) U.A U.singleMemAntidiagonalTupleMem U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), hCoeffEqBy, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply hEvalNeZero
    have h0 : aeval (algebraMapMvPolynomial_2 k) G = 0 := by
      rw [hH, map_mul, aevalEqZero_134, zero_mul]
    exact h0
  intro a hsum hgcd ha hPolynomialEqZero_2 i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have hyneImpl : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have polynomialEval_19 := aevalNeZero_54 hCoeffEqBy a (ha 0) hPolynomialEqZero_2
  obtain ⟨φ, hφ⟩ := hPair_4 ℚ y hy0 (arithmeticGt_12 a (ha 0) hsum) polynomialEval_19
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(pairInProof_5 k).x i, U.singleMemAntidiagonalTupleMem i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨arithmeticInProof_255 i, U.fMembership_4 i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := pairIdentity_16 U.singleMemAntidiagonalTupleMem U.fMembership_4 φ i
    have hPairEqProd : ∏ j : Fin (k + 2), φ ⟨(pairInProof_5 k).x j, U.singleMemAntidiagonalTupleMem j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨arithmeticInProof_255 i, U.fMembership_4 i⟩ * ∏ j, y j = y i := by
      rw [← hPairEqProd, ← hφ i]
      exact hm
    have hprodImpl : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hyneImpl j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff hprodImpl]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨arithmeticInProof_255 i, U.fMembership_4 i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have hprodImpl : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hyneImpl j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero hprodImpl)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (naturalRadical (∏ j, a j).natAbs : ℝ) with hR
  have hT : (pairInProof_5 k).heightOneSpectrumValuation (F := ℚ) y ≤ Real.log R := pairInProof_14 a ha
  have hR0Impl : 0 < R := by rw [hR]; exact_mod_cast oneLeAbcStatement _
  have hai : |(a i : ℝ)| ≤ M := by
    rw [hM, ← Int.cast_abs]
    exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove i
  have hM1 : 1 ≤ M := by
    have h0 : |(a 0 : ℝ)| ≤ M := by
      rw [hM, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove 0
    have : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (ha 0)
    linarith
  have hL : Real.log M ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by
    rw [hhy, show logHeight (ι := Fin ((pairInProof_5 k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (pairInProof_5 k).heightOneSpectrumValuation (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL hAddIdentity_27.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have hexpImpl : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos hR0Impl]

end Arithmetic.V.LastSumUnivCastSuccTheory

namespace AbcStatement

theorem arithmeticHqHpqMap : PairCondition_2 → MvPolynomialIsHomogeneousCondition_15 :=
  Arithmetic.V.LastSumUnivCastSuccTheory.divPosPair Arithmetic.V.PairForm.hqHpq

end AbcStatement
