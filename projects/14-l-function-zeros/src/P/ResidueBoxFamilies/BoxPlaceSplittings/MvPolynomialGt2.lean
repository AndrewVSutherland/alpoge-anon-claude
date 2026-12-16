module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries
public import P.ResidueBoxFamilies.BoxPlaceSplittings.BoxLoop
public import P.ResidueBoxFamilies.BoxPlaceSplittings.PowIdentityLogBoundLe

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

private theorem matrixLeMul_16 {σ Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) {a : ℕ} (ha : a ≤ 2) (Q : σ → ℕ) (α : σ) :
    e.matrixInProof_10 a Q α ≤ 2 * Q α := by
  unfold InjectiveElimCondition.matrixInProof_10
  rcases e.symm α with ⟨π, i⟩ | i
  · simp only
    split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · simp only
    omega

private theorem logLeCard_2 {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ → ℕ) [∀ α, NeZero (M α)] (C : ℝ)
    (hC : ∀ α, Real.log (M α) ≤ C) : Real.log (Fintype.card (Box M)) ≤ Fintype.card σ * C := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · calc ∑ α, Real.log (Fintype.card (ZMod (M α)) : ℕ) = ∑ α, Real.log (M α) := by simp [ZMod.card]
      _ ≤ ∑ _α : σ, C := Finset.sum_le_sum fun α _ => hC α
      _ = Fintype.card σ * C := by simp
  · intro α _
    simp [ZMod.card, NeZero.ne]

private theorem unfoldSqrtLeSqrtLe_5 {x x' T : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') (h' : x' ≤ 1 / 2) (hT : 0 ≤ T) :
    binEntropyBound x T ≤ binEntropyBound x' T := by
  unfold binEntropyBound
  apply Real.sqrt_le_sqrt
  have hb := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h
  nlinarith


theorem mvPolynomialGt_33 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn) (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J)
    (boxInProof_31 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) (Z : FamImpl w (Box q)) :
    Le (fun b c => mvPolynomialInProof_92 e 1 (fun π => -artinLSeries_35 e a b c π) b)
      (distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (distDistBound 1 e.boxInProof_4 (distDistBound 1 (e.boxInProof_6 a wi) (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) Z)))
      (ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  have ha1Impl : 1 ≤ a := ha.1
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hPowEqLeSelfPow_50 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ coefficientNormInProof (by norm_num)
  refine ⟨fun d => ?_, fun A X modInProof => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun b => mvPolynomialInProof_92 e 1 (fun π => artinLSeries_35 e a b d π) b, fun b => ?_, fun b => ?_⟩
    · simp only [mvPolynomialIdentity_193, HB'XStepTheory.mvPolynomialIdentity_52]
      convert HB'XStepTheory.bIdentity_3 e b using 2
      funext π
      simp
    · simp only [mvPolynomialIdentity_193, HB'XStepTheory.mvPolynomialIdentity_52]
      convert HB'XStepTheory.bIdentity_3 e b using 2
      funext π
      simp
  ·
    have hLogLePow_14 : ∀ π, sc.T ^ 10 ≤ (e.matrixInProof_10 a Q (e.lo π) : ℝ) := by
      intro π
      have hq : e.matrixInProof_10 a Q (e.lo π) = Q (e.lo π) / a := by simp [InjectiveElimCondition.matrixInProof_10, HB'XStepTheory.inlIdentity_55]
      have haq : a ≤ q (e.lo π) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (ha.2 π)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1Impl
      rw [hq, Nat.cast_div (fixInProof_2.2 π) ha0.ne', le_div_iff₀ ha0]
      have h1 := hQ (e.lo π)
      have h2 : (a : ℝ) ≤ q (e.lo π) := by exact_mod_cast haq
      nlinarith
    have varsX_2 : ∀ π, 4 ≤ e.matrixInProof_10 a Q (e.lo π) := by
      intro π
      have : (4 : ℝ) ≤ e.matrixInProof_10 a Q (e.lo π) := by linarith [hLogLePow_14 π]
      exact_mod_cast this
    have he0 : 0 ≤ sc.e := sc.valuePos.le
    have inlInProof_57 : 0 ≤ sc.τ := sc.valuePos_2.le
    have hx' : 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ ≤ 1 / 2 := by
      have hi : (sc.T ^ 10)⁻¹ ≤ 1 / 100 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hEBound : sc.e / sc.T ≤ 1 / 100 := by
        have h1 : sc.e ≤ 1 / sc.T := sc.addLeLog
        have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hTBound_2
        exact (div_le_self he0 coefficientNormInProof).trans (h1.trans h2)
      have hτ : sc.τ ≤ 1 / 100 :=
        sc.hPowBound_2.trans ((pow_le_of_le_one (by positivity) (hEBound.trans (by norm_num)) (by norm_num)).trans hEBound)
      linarith
    have hδ : ∀ π, 50 * sc.e + 20 * binEntropyBound (2 * (1 / (e.matrixInProof_10 a Q (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤
        50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
      intro π
      have hM0Impl : (0 : ℝ) < sc.T ^ 10 := by positivity
      have hinv : 1 / (e.matrixInProof_10 a Q (e.lo π) : ℝ) ≤ (sc.T ^ 10)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hM0Impl (hLogLePow_14 π)
      have := unfoldSqrtLeSqrtLe_5 (x := 2 * (1 / (e.matrixInProof_10 a Q (e.lo π) : ℝ)) + 2 * sc.τ) (by positivity)
        (by linarith) hx' hT0Impl.le (T := sc.T)
      linarith
    obtain ⟨y, hy0, hPowIdentity_984, hPowEqBy_35, hymImpl, -⟩ := powIdentity_165 sc hT
    have powersInProof : (Fintype.card σ : ℝ) ≤ y := hσ.trans hymImpl
    have hLogLePow_12 : ∀ α, Real.log (2 * Q α : ℕ) ≤ 1 + y := by
      intro α
      have hAevalGtElim : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      push_cast
      rw [Real.log_mul (by norm_num) hAevalGtElim.ne']
      have hl2Impl : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith [hLogLePow_11 α]
    have hqQ : ∀ α, q α ≤ Q α := by
      intro α
      have h1 := hQ α
      have h2 : (q α : ℝ) ≤ Q α := by nlinarith [(Nat.cast_nonneg (q α) : (0 : ℝ) ≤ q α)]
      exact_mod_cast h2
    have hMeasureLeAdd : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], (∀ α, P α ≤ 2 * Q α) → ∀ α, Real.log (P α) ≤ 1 + y := by
      intro P _ hP α
      refine le_trans (Real.log_le_log ?_ ?_) (hLogLePow_12 α)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      · exact_mod_cast hP α
    have hH : H (pairVariables (fun o => e.boxInProof_4 (A o)) (fun o => e.boxInProof_4 (X o))) ≤ sc.G := by
      have hloc : Loc (pairVariables (fun o => e.boxInProof_4 (A o)) (fun o => e.boxInProof_4 (X o))) :=
        AbsSubLeExpectEqSumDivCardTheory.locGt modInProof.1 modInProof.1 (fun c _ => (e.boxInProof_4 c.1, e.boxInProof_4 c.2))
      refine (logBound_3 hloc).trans ?_
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := logLeCard_2 (e.matrixInProof_10 a Q) (1 + y) (hMeasureLeAdd _ (fun α => matrixLeMul_16 e ha2Impl Q α))
      have h2 := logLeCard_2 (e.matrixInProof_10 a q) (1 + y)
        (hMeasureLeAdd _ (fun α => (matrixLeMul_16 e ha2Impl q α).trans (by have := hqQ α; omega)))
      have hyT : 4 * y ^ 2 ≤ sc.T := by
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have hPowEqOneLePow_15 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
        have hPowIdentity_581 : y ^ 9 = y ^ 2 * y ^ 7 := by ring
        rw [← hPowEqBy_35, hPowIdentity_581]
        have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
        nlinarith
      have hc0 : (0 : ℝ) ≤ Fintype.card σ := by positivity
      nlinarith [sc.maxBound]
    obtain ⟨-, hd⟩ := boxLeCard e J' (distDistBound 1 (e.boxInProof_6 a wi) (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) Z)) ha1Impl
      (A := A) (X := X) modInProof varsX_2 hδ hH Finset.univ
    have hfunImpl : (fun o => boxInProof_25 e a Finset.univ (A o) (X o)) =
        fun o => mvPolynomialInProof_92 e 1 (fun π => -artinLSeries_35 e a (A o) (X o) π) (A o) :=
      funext fun o => boxEqMvPolynomial e a (A o) (X o)
    rw [hfunImpl, Finset.card_univ] at hd
    have hPl : Fintype.card Pl ≤ Fintype.card σ :=
      Fintype.card_le_of_injective (fun π => e.lo π) (fun _ _ h => HB'XStepTheory.artinLSeriesEq_4 e h)
    exact hd.trans (powLeMul_18 sc hT hPl Fintype.card_pos hσ)

end ArtinLSeries.BoxShearEstimates.BoxStTheory
