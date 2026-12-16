import P.NumberFieldHouses.IdealNormBounds.EvalIdentity
import P.NumberFieldHouses.IdealNormBounds.UnfoldFinrank
import P.NumberFieldHouses.IdealNormBounds.FinrankFinrankPos2
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial Module Arithmetic.D.NumberFieldDenMvPolynomialCofData

def arithmeticInProof_37 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem addLePow_121 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ arithmeticInProof_37 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ arithmeticInProof_37 a N d ∧
    (d : ℝ) + 2 ≤ arithmeticInProof_37 a N d ∧ (N : ℝ) + 1 ≤ arithmeticInProof_37 a N d ∧
    (2 : ℝ) ≤ arithmeticInProof_37 a N d := by
  have hK : (arithmeticInProof_37 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold arithmeticInProof_37; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have hCsubN : (N : ℝ) + 1 ≤ S := by linarith
  have frameInProof_2 : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem finsuppBound_17 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (hvImpl : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem addBound_523 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (hYBound_4 : Λ ≤ Y) (hNS : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have hY0Impl : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS hY0Impl
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem rangeConstFinrank : NumberFieldFinrankCondition_70 arithmeticInProof_37 := by
  intro a N d F _ _ hd matrixSubmoduleZMod s' t' Λ hΛ ha hN hSubMemIdeal rangeConst h01Impl h1t hptImpl ht2Impl
  subst hd
  have hd1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hLogIdentity_44 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hLogBound_48 : Arithmetic.modularFormCard.logDiscr F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold Arithmetic.modularFormCard.logDiscr; linarith
  have hYBound_4 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize hAlgebraMapEqAeval : 1 + Λ + Real.log |(discr F : ℝ)| = Y at hLogBound_48 hLogIdentity_44 hYBound_4 ⊢
  have hHahnSeriesIdentity : 1 ≤ Y := by rw [← hAlgebraMapEqAeval]; linarith
  have hY0Impl : 0 ≤ Y := by linarith
  obtain ⟨codRestrictDual, detBound, hDetBoundFinrank, hDelIdentity, k2Impl⟩ := addLePow_121 a N (finrank ℚ F) ha
  generalize hLogIdentity_4 : (arithmeticInProof_37 a N (finrank ℚ F) : ℝ) = K at codRestrictDual detBound hDetBoundFinrank hDelIdentity k2Impl ⊢
  have hToCIdentity : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right k2Impl hY0Impl
  have hh : 0 ≤ AbcStatement.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogEqLogNonneg_9 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, hLogLeLx, hNormStrictBound, -, isIntegralInProof_183, hm⟩ :=
    Arithmetic.F.unfoldFinrank Arithmetic.F.finrankFinrankPos_7 Arithmetic.F.finrankCastPos_2 Arithmetic.F.finrankBoundFinrankNonneg F t' (Real.log 2)
      hLogEqLogNonneg_9 (fun w => by rw [Real.exp_log two_pos]; exact ht2Impl w)
  generalize hPInProof_3 : AbcStatement.ht t' = h at hh hLogLeLx hNormStrictBound isIntegralInProof_183 ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (houseLeExp x₀).trans (Real.exp_le_exp.2 (by linarith))
  have houseInProof_9 : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (houseLeExp z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with hIdef
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have hk1Impl : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with idealAbsNorm_19
  have hIdealIdentity_49 : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [idealAbsNorm_19]
  have hHouseEqIdeal_2 : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [hIdealIdentity_49]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have hDistBound_10 : (finrank ℚ F : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left hLogBound_48 hd0Impl
  have houseInProof_8 : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hHouseEqIdeal_2]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hk1Impl
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans hDistBound_10)
  have hHouse_10 : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [hIdealIdentity_49, map_zero] at this
    have hNeInProof : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact hNeInProof (by simpa using this)
  have hN1 := Arithmetic.F.NormEqProdEmbeddingsHxyTheory.absNormBound x₀ hx0
  have hExpEqBy_59 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ isIntegralInProof_183)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left hLogIdentity_3 hd0Impl
    linarith
  obtain ⟨u₁, lamSubmodule, hrel, hu₂, hu₁⟩ := lamSubmoduleEqHouse x₀ z₀ m₀ hx0 hh hLogIdentity_44 hxh houseInProof_9 houseInProof_8 hExpEqBy_59
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, nonnegativeGt, hy0, hyh⟩ := evalIdentity_90 hSubMemIdeal (by omega) rangeConst hptImpl x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) houseInProof_9
  have coreInProof : a * N ≤ primeWittVector_2 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (algebraMapNeZero a N)]
  have hAddBound_22 : primeWittVector_2 a N ≤ primeWittVector a N (finrank ℚ F) := by
    unfold primeWittVector
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hFinrankEqLeTrans : 2 ≤ primeWittVector a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have hlpImpl : Arithmetic.intLogHeight (Algebra.norm ℤ x₀) = Arithmetic.F.normFinrank x₀ := by
    unfold Arithmetic.intLogHeight Arithmetic.F.normFinrank
    rw [max_eq_right hN1]
  have realInProof_80 : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, lamSubmodule], fun i => ?_, ?_, fun l => ?_, ?_, ?_, hHouse_10, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(mvPolynomialLeMul ha hSubMemIdeal).trans (coreInProof.trans hAddBound_22), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := rangeConst i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := houseLeAdd hSubMemIdeal (Real.exp_pos Λ).le hc m
        have hb' : house (((mvPolynomialInProof_143 matrixSubmoduleZMod).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (logBound_21 _ (by positivity) hb').trans ?_
        have hNLePow_3 : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) hHahnSeriesIdentity
        have extInProof_15 : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right hDelIdentity hY0Impl
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (mvPolynomialInProof_143 matrixSubmoduleZMod) = 0
        rw [mvPolynomialEqEval_7]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have hHouseEqHouseIntCast : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have ecInProof_2 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using hHouseEqHouseIntCast.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have e3Impl : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have e4 : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right e3Impl (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (houseBound_4 _ _).trans ?_
                gcongr
                exact houseBound_4 _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, ecInProof_2 3 0, ecInProof_2 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show Arithmetic.modularFormCard.varLocalHeight _ ≤ _
        refine (logBound_21 _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right hDetBoundFinrank hY0Impl
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (logBound_21 _ (by positivity) houseInProof_8).trans ?_
    have := mul_le_mul_of_nonneg_right hDetBoundFinrank hY0Impl
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show Arithmetic.modularFormCard.varLocalHeight x₀ ≤ 1 * _
      linarith
    · show Arithmetic.modularFormCard.varLocalHeight y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have e3Impl : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [e3Impl]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (logBound_21 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact addBound_523 ha' hHahnSeriesIdentity hYBound_4 (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) codRestrictDual
    · show Arithmetic.modularFormCard.varLocalHeight z₀ ≤ 1 * _
      linarith
    · show Arithmetic.modularFormCard.varLocalHeight u₁ ≤ 1 * _
      exact finsuppBound_17 hY0Impl detBound (logBound_21 _ (by positivity) hu₁)
    · show Arithmetic.modularFormCard.varLocalHeight lamSubmodule ≤ 1 * _
      exact finsuppBound_17 hY0Impl (by linarith) (logBound_21 _ (by positivity) hu₂)
  · show _ ≤ Arithmetic.intLogHeight (Algebra.norm ℤ x₀)
    rw [hlpImpl]
    refine le_trans ?_ isIntegralInProof_183
    exact mul_le_mul_of_nonneg_left (by linarith) hd0Impl
  · show Arithmetic.intLogHeight (Algebra.norm ℤ x₀) ≤ _
    rw [hlpImpl]
    refine (Arithmetic.F.NormEqProdEmbeddingsHxyTheory.finrankNonneg_2 x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hd0Impl
  · have hΔ := mvPolynomialNeZero_12 (subringInProof_74 hSubMemIdeal) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end Arithmetic.D
