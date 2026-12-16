import P.AbcPolynomialMethod.CurveHouseBounds.EvalIdentity
import P.AbcPolynomialMethod.NumberFieldAbcTriples.CNeArithmetic
import P.AbcPolynomialMethod.PowerBasisCoordinates.ProdEqNorm
import P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D

def arithmeticInProof_37 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem addLePow_121 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ arithmeticInProof_37 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ arithmeticInProof_37 a N d ∧
    (d : ℝ) + 2 ≤ arithmeticInProof_37 a N d ∧ (N : ℝ) + 1 ≤ arithmeticInProof_37 a N d ∧
    (2 : ℝ) ≤ arithmeticInProof_37 a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have hdSImpl : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have hNS : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (arithmeticInProof_37 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [arithmeticInProof_37]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at hdSImpl hNS ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem vLeAdd {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (hvImpl : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem addBound_708 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (hYBound_4 : Λ ≤ Y)
    (hNS : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have hLeadingCoeffEqHcoef : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem mvPolynomialBound_43 {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem houseBound_41 {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have ecInProof_2 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (houseBound_4 _ _).trans ?_
  linarith [houseBound_4 (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    ecInProof_2 3 0, ecInProof_2 4 2]

theorem logNeMvPolynomial :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod →
      (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
      (subringInProof_40 matrixSubmoduleZMod).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).totalDegree ≤ explicitBoundsCurves_2 a N d ∧
          (∀ m, Real.log (max 1 (house (((mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤
            arithmeticInProof_37 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (mvPolynomialInProof_122 matrixSubmoduleZMod m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          arithmeticInProof_37 a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          explicitBoundsCurves_3 a l *
            (AbcStatement.ht t' + arithmeticInProof_37 a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (AbcStatement.ht t' - arithmeticInProof_37 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          Arithmetic.intLogHeight (Algebra.norm ℤ (z 0)) ∧
        Arithmetic.intLogHeight (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (AbcStatement.ht t' + arithmeticInProof_37 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 := by
  intro a N d F _ _ hd matrixSubmoduleZMod s' t' Λ hΛ ha hN hG hc _ h₁ hptImpl ht
  subst hd
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hLogBound_48 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hYBound_4 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hOneLeLogDiscr : modularFormCard.logDiscr F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold modularFormCard.logDiscr; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at hLogBound_48 hYBound_4 hOneLeLogDiscr ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨codRestrictDual, detBound, hDetBoundFinrank, hDelIdentity, k2Impl⟩ := addLePow_121 a N (finrank ℚ F) ha
  generalize (arithmeticInProof_37 a N (finrank ℚ F) : ℝ) = K at codRestrictDual detBound hDetBoundFinrank hDelIdentity k2Impl ⊢
  have hToCIdentity : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right k2Impl (by linarith)
  have hFinrankEqMulLeMulOfNonnegRight : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right hDetBoundFinrank (by linarith)
  have hh : 0 ≤ AbcStatement.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, hLogLeLx, hNormStrictBound, -, isIntegralInProof_183, hm⟩ :=
    AbsNormFinrankPosTheory.cNeArithmetic t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize AbcStatement.ht t' = h at hh hLogLeLx hNormStrictBound isIntegralInProof_183 ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (houseLeExp x).trans (Real.exp_le_exp.2 (by linarith))
  have houseInProof_9 : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (houseLeExp z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have houseInProof_8 : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left hOneLeLogDiscr hd0Impl))
  have hN1 := NormEmbeddingLeHousePowerBasisTheory.normBoundInProof_11 hx
  have hExpEqBy_59 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ isIntegralInProof_183)
    nlinarith [mul_le_mul_of_nonneg_left hLogIdentity_3 hd0Impl]
  obtain ⟨u₁, lamSubmodule, hrel, hu₂, hu₁⟩ :=
    lamSubmoduleEqHouse x z _ hx hh hLogBound_48 hxh houseInProof_9 houseInProof_8 hExpEqBy_59 (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := evalIdentity_90 hG (by omega) hc hptImpl x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) houseInProof_9
  have hAddBound_22 : a * N ≤ explicitBoundsCurves_2 a N (finrank ℚ F) := by
    have : a * N ≤ explicitBoundsCurves_4 a N := by
      unfold explicitBoundsCurves_4
      nlinarith [Nat.zero_le (explicitBoundsCurves a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hFinrankEqLeTrans : 2 ≤ explicitBoundsCurves_2 a N (finrank ℚ F) := le_trans (by nlinarith) hAddBound_22
  have hlpImpl : Arithmetic.intLogHeight (Algebra.norm ℤ x) = AbsNormFinrankPosTheory.normFinrank x := by
    rw [Arithmetic.intLogHeight, AbsNormFinrankPosTheory.normFinrank, max_eq_right hN1]
  have hValueNonneg_27 : ∀ i m, house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, lamSubmodule], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(mvPolynomialLeMul ha hG).trans hAddBound_22,
        fun m => ?_, by simpa [mvPolynomialInProof_122, mvPolynomialEqEval_7]⟩
      have hb : house (((mvPolynomialInProof_184 matrixSubmoduleZMod).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (houseLeAdd hG (Real.exp_pos Λ).le hValueNonneg_27 m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (logBound_21 _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right hDelIdentity (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(mvPolynomialBound_43 _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((mvPolynomialInProof_122 matrixSubmoduleZMod (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (houseBound_41 _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (logBound_21 _ (by positivity) hb).trans ?_
        linarith
      · simp [mvPolynomialInProof_122]
        linear_combination -hrel
  · refine (logBound_21 _ (by positivity) houseInProof_8).trans ?_
    linarith
  · fin_cases l
    · change modularFormCard.varLocalHeight x ≤ 1 * _
      linarith
    · change modularFormCard.varLocalHeight y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (logBound_21 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact addBound_708 ha' hY hYBound_4 (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) codRestrictDual
    · change modularFormCard.varLocalHeight z ≤ 1 * _
      linarith
    · exact vLeAdd (by linarith) detBound (logBound_21 _ (by positivity) hu₁)
    · exact vLeAdd (by linarith) (by linarith) (logBound_21 _ (by positivity) hu₂)
  · change _ ≤ Arithmetic.intLogHeight (Algebra.norm ℤ x)
    rw [hlpImpl]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hd0Impl) isIntegralInProof_183
  · change Arithmetic.intLogHeight (Algebra.norm ℤ x) ≤ _
    rw [hlpImpl]
    exact (AbsNormFinrankPosTheory.normFinrankNonneg x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) hd0Impl)
  · simpa [hzx, mul_comm] using mvPolynomialNeZero_12 (subringInProof_74 hG) (by exact_mod_cast hx) h₁

end ExplicitBounds.CurvesImpl
