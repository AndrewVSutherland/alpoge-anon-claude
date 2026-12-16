import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.LamHcong
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.ModelSpecCondition
import P.EllipticTranscendence.DifferentialElimination.Submodule2
import P.EllipticTranscendence.DifferentialElimination.MvPolynomial
import P.EllipticTranscendence.DifferentialElimination.LamEqFactorial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

theorem mulLePow_53 (δ : ℕ) (hδ : 1024 ≤ δ) : matrixZMod_7 δ + 1 ≤ δ ^ 15 := by
  have h1 : 11 ^ 10 ≤ δ ^ 4 := (show 11 ^ 10 ≤ 1024 ^ 4 by norm_num).trans (Nat.pow_le_pow_left hδ 4)
  have : matrixZMod_7 δ ≤ δ ^ 14 := by
    unfold matrixZMod_7 matrixZMod
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h1
      _ = δ ^ 14 := by rw [← pow_add]
  have h3 : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
  calc matrixZMod_7 δ + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
    _ ≤ δ ^ 15 := powBoundInProof_434 (by omega) (by      norm_num) (by norm_num)

theorem powBoundInProof_668 (δ : ℕ) (hδ : 1024 ≤ δ) (N : Polynomial MvPolynomialCarrier_2) (hNdImpl : N.natDegree ≤ matrixZMod_7 δ)
    (hNi : ∀ i, l1InProof_2 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    existsIsUnitFactorial_2 N ≤ 2 ^ δ ^ 314 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  rw [coeffIdentity_200 N _ Polynomial.supp_subset_range_natDegree_succ]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hNi i).trans ?_
  rw [Finset.card_range, smul_eq_mul]
  have hB : 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ δ ^ 313 := by
    have : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
      exact (Nat.add_le_add_left this _).trans (powBoundInProof_434 h2 (by norm_num) (by norm_num))
    exact transcendentalAlgebraMap h2 le_rfl (powBoundInProof_80 h1 (xLePow_25 this) le_rfl le_rfl) (by norm_num) (by norm_num)
  exact transcendentalAlgebraMap h2 (xLePow_25 ((Nat.succ_le_succ hNdImpl).trans (mulLePow_53 δ hδ))) hB (by norm_num) (by norm_num)

theorem maxBound (δ T' : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) : T' + relInProof δ ≤ δ ^ 674 :=
  (Nat.add_le_add_right hT' _).trans (powBoundInProof_434 (by omega) (by norm_num) (by norm_num))

theorem lamLePow_5 (δ T' c : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) (hc : c ≤ 3 * δ ^ 24)
    (lam : Fin 10 → MvPolynomialCarrier_2) (lamInProof_112 : ∀ i, l1InProof_2 (lam i) ≤ 2 ^ (δ ^ 2)) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2)
    (hNdImpl : N.natDegree ≤ matrixZMod_7 δ)
    (hNi : ∀ i, l1InProof_2 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14))
    (hk : PpImpl.natDegree ≤ δ ^ 43)
    (hSumMemRange : ∑ n ∈ Finset.range (PpImpl.natDegree + 1), l1InProof_2 (PpImpl.coeff n) ≤ 2 ^ (δ ^ 892))
    (hPowBound_88 : l1InProof_2 α ≤ 2 ^ (δ ^ 1530)) (hPowBound_87 : l1InProof_2 β' ≤ 2 ^ (δ ^ 1530)) :
    existsIsUnitFactorial_2 (polynomialInProof_12 lam (relInProof δ) T' c N PpImpl α β') ≤ 2 ^ δ ^ 1533 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set T := T' + relInProof δ with hTdef
  have hT := maxBound δ T' hδ hT'
  have coefficientNormInProof : 1 ≤ T := by
    have : 1 ≤ relInProof δ := Nat.one_le_pow _ _ (by omega)
    omega
  have hPowEqPowSucc_11 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  set P := existsIsUnitFactorial_2 (polynomialInProof_16 (relInProof δ) T c) * (2 ^ (δ ^ 2)) ^ (2 * T) + 1 with hP
  have polynomialInProof_119 := (polynomialBound_43 lam _ hM lamInProof_112 (relInProof δ) T c).trans (Nat.le_succ _)
  refine (polynomialLeFactorial_2 lam (relInProof δ) T' c N PpImpl α β' P (by omega) polynomialInProof_119).trans ?_
  have supportInProof_11 : T.factorial ≤ 2 ^ δ ^ 1348 := factorialLePow_13 h1 hT
  have hμf : (relInProof δ).factorial ≤ 2 ^ δ ^ 56 := factorialLePow_13 h1 (le_of_eq rfl)
  have hc3 : (c + 1) ^ 3 ≤ 2 ^ δ ^ 26 := by
    have : c + 1 ≤ δ ^ 25 := by
      have : 3 * δ ^ 24 + 1 ≤ δ * δ ^ 24 := by
        have := Nat.one_le_pow 24 δ (by omega); nlinarith
      have e : δ ^ 25 = δ * δ ^ 24 := by rw [← pow_succ']
      omega
    exact powBoundInProof_80 h1 (xLePow_25 this) (show 3 ≤ δ ^ 1 by rw [pow_one]; omega) le_rfl
  have hmarkedImpl : (100 * T) ^ T ≤ 2 ^ δ ^ 1349 := by
    have : 100 * T ≤ δ ^ 675 := by rw [← hPowEqPowSucc_11]; exact Nat.mul_le_mul (by omega) hT
    exact powBoundInProof_80 h1 (xLePow_25 this) hT (by norm_num)
  have realInProof_81 : 3 * T + 1 ≤ 2 ^ δ ^ 675 := by
    refine xLePow_25 ?_
    rw [← hPowEqPowSucc_11]; nlinarith
  have hMulEqOne_2 : (2 ^ (δ ^ 2)) ^ (2 * T) ≤ 2 ^ δ ^ 677 := by
    have : 2 * T ≤ δ ^ 675 := by rw [← hPowEqPowSucc_11]; exact Nat.mul_le_mul (by omega) hT
    exact powBoundInProof_80 h1 (le_refl _) this (by norm_num)
  have hb1 : (c + 1) ^ 3 * (relInProof δ).factorial ≤ 2 ^ δ ^ 57 := transcendentalAlgebraMap h2 hc3 hμf (by norm_num) (by norm_num)
  have hb2 : (c + 1) ^ 3 * (relInProof δ).factorial * T.factorial ≤ 2 ^ δ ^ 1349 :=
    transcendentalAlgebraMap h2 hb1 supportInProof_11 (by norm_num) (by norm_num)
  have coeffInProof_53 : (c + 1) ^ 3 * (relInProof δ).factorial * T.factorial * (100 * T) ^ T ≤ 2 ^ δ ^ 1350 :=
    transcendentalAlgebraMap h2 hb2 hmarkedImpl (by norm_num) (by norm_num)
  have hb : existsIsUnitFactorial_2 (polynomialInProof_16 (relInProof δ) T c) ≤ 2 ^ δ ^ 1351 := (polynomialLeFactorial _ _ _).trans
    (transcendentalAlgebraMap h2 realInProof_81 coeffInProof_53 (by norm_num) (by norm_num))
  have hPb : P ≤ 2 ^ δ ^ 1353 :=
    addLePow_7 h2 (transcendentalAlgebraMap (e := 1352) h2 hb hMulEqOne_2 (by norm_num) (by norm_num)) (show 1 ≤ 2 ^ δ ^ 0 by simp) (by norm_num) (by norm_num)
  have coneInProof_46 : P ^ PpImpl.natDegree ≤ 2 ^ δ ^ 1396 := powBoundInProof_80 h1 hPb hk (by norm_num)
  have ncardInProof_5 : T.factorial ^ PpImpl.natDegree ≤ 2 ^ δ ^ 1391 := powBoundInProof_80 h1 supportInProof_11 hk (by norm_num)
  have hN := powBoundInProof_668 δ hδ N hNdImpl hNi
  have f1 : T.factorial ^ PpImpl.natDegree * l1InProof_2 α ≤ 2 ^ δ ^ 1531 := transcendentalAlgebraMap h2 ncardInProof_5 hPowBound_88 (by norm_num) (by norm_num)
  have f2 : T.factorial ^ PpImpl.natDegree * l1InProof_2 α * existsIsUnitFactorial_2 N ≤ 2 ^ δ ^ 1532 :=
    transcendentalAlgebraMap h2 f1 hN (by norm_num) (by norm_num)
  have g1 : (∑ n ∈ Finset.range (PpImpl.natDegree + 1), l1InProof_2 (PpImpl.coeff n)) * T.factorial ^ PpImpl.natDegree ≤
      2 ^ δ ^ 1392 := transcendentalAlgebraMap h2 hSumMemRange ncardInProof_5 (by norm_num) (by norm_num)
  have g2 : (∑ n ∈ Finset.range (PpImpl.natDegree + 1), l1InProof_2 (PpImpl.coeff n)) * T.factorial ^ PpImpl.natDegree *
      P ^ PpImpl.natDegree ≤ 2 ^ δ ^ 1397 := transcendentalAlgebraMap h2 g1 coneInProof_46 (by norm_num) (by norm_num)
  have continuousLinearMapInProof := transcendentalAlgebraMap h2 hPowBound_87 g2 (show 1530 < 1531 by norm_num) (by norm_num)
  exact addLePow_7 h2 f2 continuousLinearMapInProof (by norm_num) (by norm_num)

theorem coreBound {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
    (finiteIndexInProof_36 : Fin 10 → F) (coreInProof_98 : ∀ i, Core.numberFieldHeightOneSpectrum p (finiteIndexInProof_36 i) ≤ 1) (t : F) (ht : Core.numberFieldHeightOneSpectrum p t ≤ 1) (T' : ℕ)
    (relInProof_20 : MvPolynomialCarrier_2) (Rel A : Fin 10 → Polynomial MvPolynomialCarrier_2) (s : Finset (Fin 10))
    (hcong : ∀ i < T', (Polynomial.C relInProof_20 - ∑ j ∈ s, A j * Rel j).coeff i = 0)
    (hrel : ∀ j ∈ s, Core.numberFieldHeightOneSpectrum p (((Rel j).map (ev finiteIndexInProof_36)).eval t) ≤ Core.numberFieldHeightOneSpectrum p t ^ T') :
    Core.numberFieldHeightOneSpectrum p (aeval finiteIndexInProof_36 relInProof_20) ≤ Core.numberFieldHeightOneSpectrum p t ^ T' := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hcong
  have h := congrArg (fun P => (P.map (ev finiteIndexInProof_36)).eval t) hQ
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : aeval finiteIndexInProof_36 relInProof_20 = ∑ j ∈ s, ((A j).map (ev finiteIndexInProof_36)).eval t * ((Rel j).map (ev finiteIndexInProof_36)).eval t +
      t ^ T' * (Q.map (ev finiteIndexInProof_36)).eval t := by
    rw [← h]; simp [ev]
  have hpos : 0 ≤ Core.numberFieldHeightOneSpectrum p t ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
  rw [e]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F p _ _).trans (max_le ?_ ?_)
  · refine coreLeB p _ _ _ hpos fun j hj => ?_
    rw [coreIdentity_4]
    have ha : Core.numberFieldHeightOneSpectrum p (((A j).map (ev finiteIndexInProof_36)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact coreLeOne_3 p finiteIndexInProof_36 coreInProof_98 _ t ht
    calc _ ≤ 1 * Core.numberFieldHeightOneSpectrum p t ^ T' := mul_le_mul ha (hrel j hj) (AbsoluteValue.nonneg _ _) zero_le_one
      _ = _ := one_mul _
  · show Core.numberFieldHeightOneSpectrum p _ ≤ _
    rw [coreIdentity_4, coreIdentity_7]
    have hq : Core.numberFieldHeightOneSpectrum p ((Q.map (ev finiteIndexInProof_36)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact coreLeOne_3 p finiteIndexInProof_36 coreInProof_98 _ t ht
    calc _ ≤ Core.numberFieldHeightOneSpectrum p t ^ T' * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = _ := mul_one _

def nonnegativeNotForallNotGt (z D1 : ℕ) (ι : Fin z → Fin D1) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if h : k.val < z then (ι ⟨k.val, h⟩).val else 0

theorem relLt (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) :
    nonnegativeNotForallNotGt z D1 ι k = if h : k.val < z then (ι ⟨k.val, h⟩).val else 0 := by
  simp [nonnegativeNotForallNotGt]

theorem injectiveInProof_215 (z D1 : ℕ) (hz : z ≤ 10) : Function.Injective (nonnegativeNotForallNotGt z D1) := by
  intro a b h
  funext k
  have := DFunLike.congr_fun h ⟨k.val, by omega⟩
  simp only [relLt, k.isLt, dif_pos] at this
  exact Fin.ext this

theorem d1Bound (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) : nonnegativeNotForallNotGt z D1 ι k ≤ D1 := by
  rw [relLt]; split_ifs <;> omega

theorem monomialLeMul_2 (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc _ ≤ ∑ _k : Fin 10, D1 := Finset.sum_le_sum fun k _ => d1Bound z D1 ι k
    _ = 10 * D1 := by simp

theorem monomialSubsetUnivFilter_2 (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ)).vars ⊆ univFilter_4 z := by
  rw [vars_monomial one_ne_zero]
  intro k hk
  rw [Finsupp.mem_support_iff, relLt] at hk
  simp only [univFilter_4, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h; exact hk (dif_neg h)

theorem monomialLeOne (e : Fin 10 →₀ ℕ) : l1InProof_2 (monomial e (1 : ℤ)) ≤ 1 := by
  classical
  rw [l1InProof_2, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem monomialIdentity_41 (z D1 : ℕ) (hz : z ≤ 10) (v : (Fin z → Fin D1) → ℤ) (dualNumber_37 : Fin z → Fin D1) :
    (∑ ι, v ι • monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ)).coeff (nonnegativeNotForallNotGt z D1 dualNumber_37) = v dualNumber_37 := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single dualNumber_37 (fun b _ hb => by rw [if_neg ((injectiveInProof_215 z D1 hz).ne hb), mul_zero])
    (by simp)]
  simp

theorem monomialSubsetUnivFilter (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ)).vars ⊆ univFilter_4 z := by
  classical
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun ι _ => ?_)
  rw [smul_eq_C_mul]
  refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) (monomialSubsetUnivFilter_2 z D1 ι))

theorem monomialLeMul (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (monomialLeMul_2 z D1 ι))

theorem monomialLePow (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) (B : ℕ) (hvImpl : ∀ ι, (v ι).natAbs ≤ B) :
    l1InProof_2 (∑ ι, v ι • monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ)) ≤ D1 ^ z * B := by
  refine ((sumBoundTotalDegreeFinsetSum _ _ _ _).1).trans ?_
  calc _ ≤ ∑ _ι : Fin z → Fin D1, B := Finset.sum_le_sum fun ι _ => by
        rw [smul_eq_C_mul]
        refine (mulBoundInProof_22 _ _).trans ?_
        calc _ ≤ (v ι).natAbs * 1 := Nat.mul_le_mul (mvPolynomialBound_11 _) (monomialLeOne _)
          _ ≤ B := by rw [mul_one]; exact hvImpl ι
    _ = D1 ^ z * B := by simp

theorem mvPolynomialInclusion (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (mvPolynomialInProof_72 j c i).vars ⊆ {i, j} := by
  classical
  unfold mvPolynomialInProof_72
  split_ifs
  · refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_X]; simp
    · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) ?_)
      rw [vars_X]; simp
  · rw [vars_X]; simp

end
end IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory
