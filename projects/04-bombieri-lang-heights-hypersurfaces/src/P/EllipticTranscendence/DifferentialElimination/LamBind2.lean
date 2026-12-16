import Mathlib
import P.EllipticTranscendence.DifferentialElimination.EvalIff
import P.EllipticTranscendence.DifferentialElimination.BindBound
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.TranscendenceMethod.UnusedSimpArgsSumUnivFourTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A IsogenyEstimates.G MvPolynomial NumberField

noncomputable section

lemma logLePosLog_6 (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma relLeValuationSubring {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := logLePosLog_6 (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma elimIdentity_107 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    elimInProof_31 (periodPair l1 r) = periodPair l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [elimInProof_31, periodPair]
  | some j => rfl

lemma heightLeTotalDegree {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (periodPair l1 r) G) ≤
      G.totalDegree * Height.logHeight (periodPair l1 r) + Module.finrank ℚ K1 * Real.log (l1InProof_2 G) := by
  have h := IsogenyEstimates.G.heightLogHeightEqLogMulHeight K1 (Fin 9) G (periodPair l1 r)
  have h2 : Height.logHeight (elimInProof_31 (periodPair l1 r)) ≤ Height.logHeight (periodPair l1 r) := by
    rw [elimIdentity_107]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma valuePos_7 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) : 1 ≤ Λ.N := by
  unfold PeriodPairMatrixPrimData.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hM0Impl, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hM0Impl, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have expSymSubmoduleEq : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have hMaxEqLeAntisymm : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.hM0Impl, expSymSubmoduleEq, hMaxEqLeAntisymm]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma affineHeightNonneg {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ IsogenyEstimates.affineHeightImpl x := by
  have h := IsogenyEstimates.G.heightEqFinrank_2 K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma addLtCard (L d h lamIdentity lL T : ℝ) (hd1Impl : 1 ≤ d) (hDenLeH : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (hGLeLamIdentity : 26 * lamIdentity ≤ h) (hLamIdentityNonneg_2 : 0 ≤ lamIdentity) (hAlgebraMapEqLL : lL ≤ L) (hLLNonneg : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * lamIdentity + 119 * T * lL) < L ^ 2 * T / 4 := by
  have hd0Impl : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have e3Impl : d * lamIdentity ≤ L / 26000 := by nlinarith
  have e4 : d * lL ≤ d * L := mul_le_mul_of_nonneg_left hAlgebraMapEqLL hd0Impl.le
  have e5 : d * L ≤ L * L / 26000 := by nlinarith
  have e6 : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have e7Impl : d * (T * lamIdentity + 119 * T * lL) = T * (d * lamIdentity) + 119 * T * (d * lL) := by ring
  have e8 : T * (d * lamIdentity) ≤ T * (L / 26000) := by nlinarith
  have intermediateFieldIndepConditionMap : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have subNeZero : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have hAddOrderOfEqN : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma mulLePow_113 (ℓ : ℕ) (hLe_16 : 46000 ≤ ℓ) :
    4 * endInProof_3 ℓ ≤ periodPair_4 ℓ ∧ periodPair_4 ℓ ≤ ℓ ^ 30 ∧ 1 ≤ periodPair_4 ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold periodPair_4 endInProof_3
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma evalIffLeMul {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (evalIff_4 Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (evalIff_4 Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [evalIff_4, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have b1Impl := Nat.mul_le_mul_left a (hM 0 1)
  have b2Impl := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have hNl : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ hNl
  nlinarith

lemma powBoundInProof_1043 (ℓ N T k S : ℕ) (hLe_16 : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * endInProof_3 ℓ ≤ T) (hTLePow_2 : T ≤ ℓ ^ 30) (coefficientNormInProof : 1 ≤ T) :
    endInProof_3 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * endInProof_3 ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have hLogEqLeTrans : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * endInProof_3 ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * endInProof_3 ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have s3Impl : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul hTLePow_2 hTLePow_2
    have s4Impl : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) s3Impl
    have cardGt : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * endInProof_3 ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : endInProof_3 ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold endInProof_3
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hLogEqLeTrans (by omega)
  have p3Impl : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc endInProof_3 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * endInProof_3 ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 p3Impl) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma oneLeLog_39 (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have h6Impl : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem lamBind_2 (h2g : NumberFieldOrderReductionCondition_3) : NumberFieldOrderReductionCondition_10 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hdegImpl hc a ha k hk finsuppSingle_53
  obtain ⟨lam, hl, hγ⟩ := mvPolynomialEqAeval_8 H F a k
  set G := bind₁ lam ((⇑(derivationSubring (evalIff_4 Λ a)))^[k] (rename inrInl_15 F)) with hG
  by_contra hNeInProof
  have hL := relLeValuationSubring ι (aeval (periodPair l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖gam Λ F a k‖ := norm_pos_iff.mpr hNeInProof
  have hupImpl : Real.log ‖gam Λ F a k‖ ≤ -(matrixZMod ℓ * periodPair_4 ℓ / 4) := by
    have := Real.log_le_log hpos finsuppSingle_53
    rwa [Real.log_exp] at this
  have hN := valuePos_7 Λ
  obtain ⟨hD, hTLePow_2, coefficientNormInProof⟩ := mulLePow_113 ℓ H.hLe_16
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := evalIffLeMul Λ ℓ a (periodPair_4 ℓ) hM ha coefficientNormInProof hN (by have := H.hLe_16; omega)
  obtain ⟨hNatDegreeIdentity_17, hNormIdentity_25⟩ := bindBound (endInProof_3 ℓ) (periodPair_4 ℓ) k F hdegImpl hc (evalIff_4 Λ a) lam hl
  have hB := powBoundInProof_1043 ℓ Λ.N (periodPair_4 ℓ) k _ H.hLe_16 hN hk.le hS hD hTLePow_2 coefficientNormInProof
  have hnorm : l1InProof_2 G ≤ Λ.N ^ periodPair_4 ℓ * ℓ ^ (119 * periodPair_4 ℓ) := hNormIdentity_25.trans hB
  have hFinrankIdentity := heightLeTotalDegree l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have hLogEqLeTrans : (1 : ℝ) ≤ ℓ := by have := H.hLe_16; exact_mod_cast (show 1 ≤ ℓ by omega)
  have hLamIdentityNonneg : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have hLLNonneg : 0 ≤ Real.log ℓ := Real.log_nonneg hLogEqLeTrans
  have differentiableOnEqExp : Real.log (l1InProof_2 G) ≤ periodPair_4 ℓ * Real.log Λ.N + 119 * periodPair_4 ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (l1InProof_2 G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (l1InProof_2 G : ℝ) ≤ (Λ.N : ℝ) ^ periodPair_4 ℓ * (ℓ : ℝ) ^ (119 * periodPair_4 ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have hd1Impl : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have hhv : Height.logHeight (periodPair l1 r) ≤ d * canonicalHeights_2 l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hHeightIdentity_8 := Height.logHeight_nonneg (periodPair l1 r)
  have hLogEqBy_213 : 26 * Real.log (6 * Λ.N) ≤ canonicalHeights_2 l1 Λ.N := by
    unfold canonicalHeights_2; have := affineHeightNonneg l1; linarith
  have hOneBound_36 := oneLeLog_39 Λ.N hN
  have hGLeLamIdentity : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have hAlgebraMapEqLL : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hFinrankIdentity_12 : (G.totalDegree : ℝ) ≤ 3 * periodPair_4 ℓ := by
    have : G.totalDegree ≤ 3 * periodPair_4 ℓ := hNatDegreeIdentity_17.trans (by omega)
    exact_mod_cast this
  have hT0Impl : (0 : ℝ) < periodPair_4 ℓ := by exact_mod_cast coefficientNormInProof
  have key := addLtCard (ℓ : ℝ) d (canonicalHeights_2 l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (periodPair_4 ℓ) hd1Impl H.hd
    (by linarith) (by linarith) hLamIdentityNonneg hAlgebraMapEqLL hLLNonneg hT0Impl (by exact_mod_cast H.hLe_16)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (periodPair l1 r) ≤ 3 * periodPair_4 ℓ * (d * canonicalHeights_2 l1 Λ.N) :=
    mul_le_mul hFinrankIdentity_12 hhv hHeightIdentity_8 (by positivity)
  have c2 : d * Real.log (l1InProof_2 G) ≤ d * (periodPair_4 ℓ * Real.log Λ.N + 119 * periodPair_4 ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left differentiableOnEqExp (by linarith)
  have e : matrixZMod ℓ * periodPair_4 ℓ / 4 = (ℓ : ℝ) ^ 2 * periodPair_4 ℓ / 4 := by simp [matrixZMod]
  linarith

end

end IsogenyEstimates.TranscendenceMethod.UnusedSimpArgsSumUnivFourTheory
