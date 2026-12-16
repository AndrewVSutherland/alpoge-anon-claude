module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.FamLeCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace LogNegEqLogCeilZeroTheory

theorem matrixLog_3 {η : ℝ} {m : ℕ} {f : ℤ → ℕ} (hη : 0 < η) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (MatrixInProof.matrixInProof_42 f).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b hab
    show MatrixInProof.matrixInProof_42 f b k ≤ MatrixInProof.matrixInProof_42 f a k
    unfold MatrixInProof.matrixInProof_42
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  · intro j k
    unfold MatrixInProof.matrixInProof_42
    split_ifs <;> simp
  · intro j k hj
    have := hm k
    unfold MatrixInProof.matrixInProof_42
    rw [if_neg (by omega)]
  · intro j k hNeInProof
    have hf : f k ≠ 0 := by
      intro h0
      apply hNeInProof
      simp [MatrixInProof.matrixInProof_42, h0]
    obtain ⟨h1, h2⟩ := hs k hf
    have hk : (0 : ℝ) < k := by
      by_contra hc
      push_neg at hc
      have hMulEqMulNegOfNegOfPos : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.2 hMulEqMulNegOfNegOfPos
      linarith
    constructor
    · exact_mod_cast hk.le
    · unfold FilterExpCondition.logInProof_3
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [← Real.log_exp (((k : ℝ) + 1) * η)]
        exact Real.log_le_log (Real.exp_pos _) h2
      have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith

theorem ofApplyIdentity_20 {P : MatrixInProof} {m : ℕ} {k₁ : ℤ} (hP : P.SubringLamCondition m 0 k₁) (η : ℝ) :
    P.of_applyInProof 0 η = fun _ _ => 0 := by
  funext j μ
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · simp only [div_zero, Real.log_zero, zero_div, Int.ceil_zero, zero_sub]
    by_contra hNeInProof
    have := (hP.2.2.2 j (-1) hNeInProof).1
    omega
  · rfl

theorem ofApplyIdentity_23 (P : MatrixInProof) (h η : ℝ) : P.of_applyInProof h η = P.of_applyInProof (-h) η := by
  funext j μ
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · rw [div_neg, Real.log_neg_eq_log]
  · rfl

theorem rangeIoiLeM_2 {P : MatrixInProof} {m n : ℕ} {h η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 50)
    (hP : P.SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) : rangeIoi n (P.of_applyInProof h η) (P.of_applyInProof h η) ≤ m := by
  have pos : ∀ h' : ℝ, 0 < h' → rangeIoi n (P.of_applyInProof h' η) (P.of_applyInProof h' η) ≤ m := by
    intro h' hh'
    have hmono : rangeIoi n (P.of_applyInProof h' η) (P.of_applyInProof h' η) ≤
        rangeIoi (max n m) (P.of_applyInProof h' η) (P.of_applyInProof h' η) := by
      unfold rangeIoi
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n m)) fun j _ _ => ?_
      refine setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Set.mem_Ioi.1 hμ).le
    exact hmono.trans (CeilToNatSelfLeToNatTheory.rangeIoiLeM hh' hη hOneBound_22 (le_max_right n m) hP)
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [ofApplyIdentity_23 P h η]
    exact pos (-h) (neg_pos.2 hn)
  · subst h0
    rw [ofApplyIdentity_20 hP η]
    simp [rangeIoi]
  · exact pos h hp

theorem famLeCard_4 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → MatrixInProof} {m : ℕ} (hT : 1 ≤ sc.T) (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 50)
    (ha : ∀ α, (a α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) (ζ : ∀ α, NeZeroFamZModCellData w sc q ((a α).of_applyInProof h η))
    (hζ : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) (X : MixedSampleSpace → ∀ _ : σ, ZMod q) (hX : IsUniformLocal X) :
    radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
  have prodApply : ∀ α, (ζ α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ^ 2 = ∑ α, radius ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 hBc.2 prodApply prodApply
  have coefficientNormInProof : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have powNeZero : ∀ α, radius ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).powEqFinrank _ (hBc.1 α))).2
    have e2 := rangeIoiLeM_2 (n := sc.n) (h := h) hη hOneBound_22 (ha α)
    linarith
  rw [P]
  calc ∑ α, radius ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => powNeZero α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end LogNegEqLogCeilZeroTheory

theorem submoduleLeSqrt_2 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} {m : ℕ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) (hT : 1 ≤ sc.T)
    (hg : ExpCondition_2 η m g) (hε : 0 ≤ ε) (S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε lo U δ) :
    submoduleInProof_46 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card σ₀) := by
  have hLe_62 : η ≤ 1 / 50 := by linarith
  have ha : ∀ α, (MatrixInProof.matrixInProof_42 (g α)).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η) := fun α =>
    LogNegEqLogCeilZeroTheory.matrixLog_3 hη (fun k => hg.1 α k) (fun k => hg.2 α k)
  have hc : 0 ≤ Real.sqrt (Fintype.card σ₀) := Real.sqrt_nonneg _
  by_cases hX : ∃ X : MixedSampleSpace → Box (fun _ : σ₀ => q), IsUniformLocal X
  · obtain ⟨X, hX⟩ := hX
    rw [submoduleIdentity_5 _ X hX]
    have hn := S.st.isOpenMemTarget X hX
    have hp := LogNegEqLogCeilZeroTheory.famLeCard_4 hT hη hLe_62 ha S.st.ζ S.st.good X hX
    have hp' : radius ((FamImpl.productSubmodules fun α => (S.st.ζ α).toFamImpl).Y X) ≤
        Real.sqrt (m + 1) * Real.sqrt (Fintype.card σ₀) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hp)
    have triImpl : radius (S.st.y.Y X) ≤ dist (S.st.y.Y X) ((FamImpl.productSubmodules fun α => (S.st.ζ α).toFamImpl).Y X) +
        radius ((FamImpl.productSubmodules fun α => (S.st.ζ α).toFamImpl).Y X) := by
      unfold radius
      exact dist_triangle _ _ _
    nlinarith
  · have h0 : submoduleInProof_46 S.st.y = 0 := by
      unfold submoduleInProof_46
      rw [dif_neg hX]
    rw [h0]
    exact mul_nonneg (by positivity) hc

end ArtinLSeries.RampProfiles.NSideTheory
