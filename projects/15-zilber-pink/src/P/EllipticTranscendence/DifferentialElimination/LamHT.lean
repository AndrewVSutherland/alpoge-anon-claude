import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AevalBindLogHeightNonnegTheory

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E Height

noncomputable section

theorem logLeHeight_7 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := IsogenyEstimates.G.absMulHeightInProof F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.numberFieldHeightOneSpectrum, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem logBound_635 (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.numberFieldHeightOneSpectrum w b ≤ Core.numberFieldHeightOneSpectrum w t ^ T) :
    (T : ℝ) * Real.log (Core.numberFieldHeightOneSpectrum w t)⁻¹ ≤ Real.log (Core.numberFieldHeightOneSpectrum w b)⁻¹ := by
  have hb0Impl : 0 < Core.numberFieldHeightOneSpectrum w b := AbsoluteValue.pos _ hb
  have ht0Impl : 0 < Core.numberFieldHeightOneSpectrum w t := by
    by_contra hc
    have h0 : Core.numberFieldHeightOneSpectrum w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log hb0Impl h


theorem coreEqFinSuccEquiv {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.coreInProof_22 y q = elimInProof_31 (appendInProof y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem logHeightBound_71 (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, l1InProof_2 (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (elimInProof_31 ξ) ≤ logHeight (elimInProof_31 x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hInfinitePlace_15 : ∀ v : InfinitePlace F,
      (⨆ o, v (elimInProof_31 ξ o)) ≤ (B : ℝ) * ⨆ o, v (elimInProof_31 x o) := by
    intro v
    have hM := FinprodInvDistribCiSupMonoTheory.oneBound_220 (fun z => v z) (map_one v) x
    refine FinprodInvDistribCiSupMonoTheory.bBound_16 (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (l1InProof_2 (L i) : ℝ) * (⨆ o, v (elimInProof_31 x o)) ^ (L i).totalDegree :=
          FinprodInvDistribCiSupMonoTheory.mvPolynomialLeTotalDegree_10 v.val (fun z => (FinprodInvDistribCiSupMonoTheory.infinitePlaceMapIntCastEq v z).le) x _ hM
            (fun i => FinprodInvDistribCiSupMonoTheory.leCiSupOfLeLeOfEqLe (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (elimInProof_31 x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have hByIdentity_223 : ∀ v : FinitePlace F, (⨆ o, v (elimInProof_31 ξ o)) ≤ ⨆ o, v (elimInProof_31 x o) := by
    intro v
    have hM := FinprodInvDistribCiSupMonoTheory.oneBound_220 (fun z => v z) (map_one v) x
    refine FinprodInvDistribCiSupMonoTheory.bBound_16 (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (elimInProof_31 x o)) ^ (L i).totalDegree :=
          FinprodInvDistribCiSupMonoTheory.mvPolynomialLeTotalDegree_11 v.val (FinprodInvDistribCiSupMonoTheory.isNonarchimedeanInProof_7 v) (fun z => FinprodInvDistribCiSupMonoTheory.oneBound_95 v z) x _ hM
            (fun i => FinprodInvDistribCiSupMonoTheory.leCiSupOfLeLeOfEqLe (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (elimInProof_31 x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have hToRealEqENNReal_2 : (0 : ℝ) < B := by linarith
  have hmainImpl : mulHeight (elimInProof_31 ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (elimInProof_31 x) := by
    rw [NumberField.mulHeight_eq (FinprodInvDistribCiSupMonoTheory.elimNeZero_2 ξ),
      NumberField.mulHeight_eq (FinprodInvDistribCiSupMonoTheory.elimNeZero_2 x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (elimInProof_31 ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (elimInProof_31 x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (elimInProof_31 x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (FinprodInvDistribCiSupMonoTheory.oneBound_220 (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (FinprodInvDistribCiSupMonoTheory.oneBound_220 (fun z => v z) (map_one v) ξ)) (hInfinitePlace_15 v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (elimInProof_31 ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (elimInProof_31 x o)) :=
      FinprodInvDistribCiSupMonoTheory.prodBound_7 (fun v => FinprodInvDistribCiSupMonoTheory.oneBound_220 (fun z => v z) (map_one v) ξ)
        hByIdentity_223 (FinprodInvDistribCiSupMonoTheory.hasFiniteMulSupportGt x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (elimInProof_31 ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (FinprodInvDistribCiSupMonoTheory.oneBound_220 (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (elimInProof_31 x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg hToRealEqENNReal_2.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (FinprodInvDistribCiSupMonoTheory.oneBound_220 (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (elimInProof_31 ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (elimInProof_31 x)) :=
        Real.log_le_log (mulHeight_pos _) hmainImpl
    _ = _ := by
        rw [Real.log_mul (pow_pos hToRealEqENNReal_2 _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem totalDegreeLeOne_2 (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem logLeN (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end IsogenyEstimates.X.AevalBindLogHeightNonnegTheory

namespace IsogenyEstimates.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E Height

theorem lamHT : NumberFieldLamCondition_8 := by
  intro F _ _ y q ξ δ lam mu hLP hlam K D0Impl T' subgroupRingAut S hK1 hSqrtIdentity_2 hD0 hT' hdegImpl hValueNonneg_34 hNeInProof hS
  have hDPos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have coefficientNormInProof : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hstalk : subgroupRingAut ≠ 0 := by
    rintro rfl
    exact hNeInProof (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ subgroupRingAut) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => AevalBindLogHeightNonnegTheory.logBound_635 F w _ _ T' coefficientNormInProof hNeInProof (hS w hw)).trans
      (AevalBindLogHeightNonnegTheory.logLeHeight_7 F S _)
  have h2 := IsogenyEstimates.G.heightLogHeightEqLogMulHeight F (Fin 10) subgroupRingAut ξ
  have hnorm : Real.log (l1InProof_2 subgroupRingAut) ≤ (AddSubmonoidIsFormCondition δ : ℝ) := by
    have h1Impl := FinprodInvDistribCiSupMonoTheory.mvPolynomialNeZeroIffLe subgroupRingAut hstalk
    calc Real.log (l1InProof_2 subgroupRingAut) ≤ Real.log ((2 ^ AddSubmonoidIsFormCondition δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hValueNonneg_34.2)
      _ ≤ _ := AevalBindLogHeightNonnegTheory.logLeN _
  have hξ : ∀ i, ξ i = aeval (appendInProof y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = appendInProof y q from funext hlam] at h
    exact h.symm
  have h3 := AevalBindLogHeightNonnegTheory.logHeightBound_71 F (appendInProof y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => AevalBindLogHeightNonnegTheory.totalDegreeLeOne_2 _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have hvImpl : Height.logHeight (Core.coreInProof_22 y q) = Height.logHeight (elimInProof_31 (appendInProof y q)) := by
    rw [AevalBindLogHeightNonnegTheory.coreEqFinSuccEquiv, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 hSqrtIdentity_2
  have hlowerEq : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (AddSubmonoidIsFormCondition δ : ℝ) := by
    refine (AevalBindLogHeightNonnegTheory.logLeN _).trans ?_
    have : δ ^ 2 ≤ AddSubmonoidIsFormCondition δ := by
      unfold AddSubmonoidIsFormCondition
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have hValuationNeInvNeZero := logHeight_nonneg (elimInProof_31 ξ)
  have hFinrankIdentity_12 : (subgroupRingAut.totalDegree : ℝ) ≤ D0Impl := by exact_mod_cast hdegImpl
  set expSymElim := ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.coreInProof_22 y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set carrierInProof_19 := (AddSubmonoidIsFormCondition δ : ℝ) with hΘ
  set hx := logHeight (elimInProof_31 ξ) with hhx
  set FrameCondition := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with hLbImpl
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hDr : (1 : ℝ) ≤ D0Impl := by exact_mod_cast hD0
  have hHTIdentity_4 : (T' : ℝ) = K * D0Impl := by rw [hT']; push_cast; ring
  have hFrameIdentity_4 : 0 ≤ carrierInProof_19 := Nat.cast_nonneg _
  have e1 : (subgroupRingAut.totalDegree : ℝ) * hx ≤ D0Impl * hx := mul_le_mul_of_nonneg_right hFinrankIdentity_12 hValuationNeInvNeZero
  have e2 : (D0Impl : ℝ) * hx ≤ D0Impl * (H + d * carrierInProof_19) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * FrameCondition ≤ d * carrierInProof_19 := mul_le_mul_of_nonneg_left hlowerEq hDPos.le
    linarith
  have e3Impl : d * Real.log (l1InProof_2 subgroupRingAut) ≤ d * carrierInProof_19 := mul_le_mul_of_nonneg_left hnorm hDPos.le
  have key : (K : ℝ) * D0Impl * expSymElim ≤ D0Impl * H + D0Impl * (d * carrierInProof_19) + d * carrierInProof_19 := by
    rw [← hHTIdentity_4]
    linarith
  have e4 : (D0Impl : ℝ) * (d * carrierInProof_19) ≤ K * D0Impl * (d * carrierInProof_19) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have e5 : d * carrierInProof_19 ≤ K * D0Impl * (d * carrierInProof_19) := by
    have : (1 : ℝ) ≤ K * D0Impl := by nlinarith
    nlinarith [mul_nonneg hDPos.le hFrameIdentity_4]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have hIntegralNonnegOfAeIdentity : (0 : ℝ) < D0Impl := by linarith
  have hdiff : expSymElim / d - (H / d / K + 2 * carrierInProof_19) =
      (K * D0Impl * expSymElim - (D0Impl * H + 2 * (K * D0Impl * (d * carrierInProof_19)))) / (d * K * D0Impl) := by
    field_simp
  have : (K * D0Impl * expSymElim - (D0Impl * H + 2 * (K * D0Impl * (d * carrierInProof_19)))) / (d * K * D0Impl) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end IsogenyEstimates.X
