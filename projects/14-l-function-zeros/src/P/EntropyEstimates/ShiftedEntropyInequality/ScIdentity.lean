module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.EntropyEstimates.ShiftedEntropyInequality.ExpMulPos
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroBound
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionGe
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam
public import P.EntropyEstimates.ShiftedEntropyInequality.CardLeIcc
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeScTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem powBoundInProof_718 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (h : Θ ^ 10000 ≤ T) : Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ 10000 := by positivity
  have e : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
    rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul (by linarith),
      show ((10000 : ℕ) : ℝ) * (1 / 2000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow h0 h (by norm_num)

theorem powBoundInProof_1268 {Θ : ℝ} (hΘ : 4 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have b1Impl : Θ + 1 ≤ 2 * Θ := by linarith
  have b2Impl : 1 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  calc Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
    _ = 4 * Θ ^ 4 := by ring
    _ ≤ Θ * Θ ^ 4 := by gcongr
    _ = Θ ^ 5 := by ring

theorem rpowNonnegLe (v : SpecAlgebraicClosureCarrier) : (padicIntDistinct v : ℝ) ≤ 4 := by
  cases v with
  | none => simp [padicIntDistinct]
  | some a => simp [padicIntDistinct]; norm_num

theorem finCasesEq_28 (i : Fin 3) :
    artinLSeriesFilter_2 i = some (-1) ∨ artinLSeriesFilter_2 i = some (-2) ∨ artinLSeriesFilter_2 i = none := by
  fin_cases i <;> simp [artinLSeriesFilter_2]

theorem logLeCard_5 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    {qInProof Θ : ℝ} (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (differentiableOnEqExp : Real.log qInProof ≤ Θ ^ 2) (hΘ : 4 ≤ Θ)
    (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) :
    Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (2 * Θ ^ 2) ^ 2 := by
  set subringPadicAlgCl : ℝ := max qInProof 1 with hRLeG
  have h1 : (1 : ℝ) ≤ subringPadicAlgCl := le_max_right _ _
  have hc := ArtinLSeries.FloorNonnegCardIccTheory_2.cardLeIcc 𝓔 hinj (qInProof := subringPadicAlgCl) (fun x α => (matrixInProof_955 x α).trans (le_max_left _ _))
    (by linarith)
  have hLogEqBy_191 : Real.log subringPadicAlgCl ≤ Θ ^ 2 := by
    rcases le_total qInProof 1 with h | h
    · rw [hRLeG, max_eq_right h, Real.log_one]; positivity
    · rw [hRLeG, max_eq_left h]; exact differentiableOnEqExp
  have realInProof_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLogIdentity_5 : Real.log (2 * subringPadicAlgCl + 1) ≤ 2 + Θ ^ 2 := by
    have a : Real.log (2 * subringPadicAlgCl + 1) ≤ Real.log (3 * subringPadicAlgCl) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith
  have hpos : 0 ≤ Real.log (2 * subringPadicAlgCl + 1) := Real.log_nonneg (by linarith)
  have realInProof_62 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hbig : Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ (2 * Θ ^ 2) ^ 2 := by
    have b1Impl : Θ + 1 ≤ 2 * Θ := by linarith
    have b2Impl : 2 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
      _ = (2 * Θ ^ 2) ^ 2 := by ring
  have hlc : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * subringPadicAlgCl + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (CoeffEvalCondition 𝓔 N)) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have := Real.log_le_log (by exact_mod_cast h0) hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
  calc Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * subringPadicAlgCl + 1) := hlc
    _ ≤ Θ * (Θ + 1) * (2 + Θ ^ 2) := mul_le_mul realInProof_62 hLogIdentity_5 hpos (by positivity)
    _ ≤ (2 * Θ ^ 2) ^ 2 := hbig

theorem artinLSeriesLog {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ))
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) {qInProof Θ : ℝ} (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof)
    (differentiableOnEqExp : Real.log qInProof ≤ Θ ^ 2) (hΘ : 4 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (v : SpecAlgebraicClosureCarrier)
    (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (hX : IsUniformLocal X) :
    radius ((famInProof (w := w) m v (matrixInProof_47 𝓔 N)).Y X) ≤ 2 * Θ ^ 3 := by
  refine (ArtinLSeries.FloorNonnegCardIccTheory_2.logCard_9 v (matrixInProof_47 𝓔 N) X hX).trans ?_
  have hs : √(Real.log (Fintype.card (CoeffEvalCondition 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Θ ^ 2 by positivity)]
    exact Real.sqrt_le_sqrt (logLeCard_5 𝓔 hinj matrixInProof_955 differentiableOnEqExp hΘ hκ hm)
  calc (m : ℝ) * √(Real.log (Fintype.card (CoeffEvalCondition 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
        mul_le_mul hm hs (Real.sqrt_nonneg _) (by linarith)
    _ = 2 * Θ ^ 3 := by ring

theorem submoduleLeAdd_11 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 1 ≤ (ϖ : ℝ)) (R : ℕ) (θ : ℝ≥0)
    (z : SpecAlgebraicClosureCarrier → FamImpl w Γ) {F : ℝ} (hF : 0 ≤ F) (hz : ∀ v (X : MixedSampleSpace → Γ), IsUniformLocal X → radius ((z v).Y X) ≤ F) :
    FamilyOperations.submoduleInProof_46 (FamilyOperations.univCard θ (famInProof_3 ϖ R z)) ≤ 12 * F + 72 := by
  by_cases hX : ∃ X : MixedSampleSpace → Γ, IsUniformLocal X
  · obtain ⟨X, hXLeExp⟩ := hX
    rw [FamilyOperations.submoduleIdentity_5 _ X hXLeExp]
    have hValueNeZero_16 : 0 < ϖ := by rw [← NNReal.coe_pos]; linarith
    have h1 := ArtinLSeries.FloorNonnegCardIccTheory_2.distBoundImpMonoLe (w := w) θ hXLeExp.1 ((famInProof_3 ϖ R z).fix X hXLeExp)
    have h2 := ArtinLSeries.FloorNonnegCardIccTheory_2.addBound_202 hValueNeZero_16 R z hz X hXLeExp
    have h3 : 2 / (ϖ : ℝ) ≤ 2 := div_le_self (by norm_num) hϖ
    have h4 : 22 / (ϖ : ℝ) ≤ 22 := div_le_self (by norm_num) hϖ
    exact h1.trans (by linarith)
  · unfold FamilyOperations.submoduleInProof_46
    rw [dif_neg hX]
    linarith

end ArtinLSeries.Filter.RLeScTheory_2

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem scIdentity_4 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : UltrafilterTendstoAtTopRepData, padicAlgCl c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, qInProof * (g.β * sc.T) ^ c ≤ Q' i) →
    ∀ K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))),
      Le (zMod_19 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (famInProof_10 (κ := κ) ϖ R' K) (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C * ResidueFamilyEstimates.oneInProof sc 5) ∧
        FamilyOperations.submoduleInProof_46 (famInProof_10 (κ := κ) ϖ R' K) ≤ Θ ^ C ∧ FamilyOperations.submoduleInProof_46 (mulNotMemNonunits (w := w) 𝓔 N ϖ R) ≤ Θ ^ C := by
  obtain ⟨c0, h0⟩ := neZeroLeLast
  obtain ⟨ch, hh⟩ := ArtinLSeries.Filter.GtIffLtRevTheory.coeffConditionGe
  refine ⟨8, c0 + ch + 10000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 R hR1 hR2Impl R' hPowEqLeCeil hHRIdentity sc' hEImpl hω hT hG hn
    Q' _ dirInProof_10 hLogEqMulLeMulOfNonnegLeft scInProof_17 K
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_6
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hPowBound_3 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hS.hPowBound_7
  have hPowEqLeTrans_73 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hS.hPowBound_7
  have logInProof_164 : (250 : ℝ) ≤ sc.T := by nlinarith
  have hβ : sc.T ^ (c0 + ch + 10000) ≤ g.β := hE.logBound.2.2.2.1
  have hT2Impl : sc.T ^ 2 ≤ sc.T ^ (c0 + ch + 10000) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hScEqBy_2 : (2 / 5 : ℝ) * g.β ≤ ϖ := by
    rw [hS.hExpIdentity]
    have := le_mul_of_one_le_right g.hValuePos.le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.hValuePos_2.le))
    linarith
  have hLe_57 : 100 * sc.T ≤ (ϖ : ℝ) := by
    have : 250 * sc.T ≤ sc.T ^ 2 := by rw [sq]; nlinarith
    linarith
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hNNRealIdentity_2 : 0 < ϖ := by rw [← NNReal.coe_pos]; exact hValueNeZero_16
  have hOneStrictBound_5 : (1 : ℝ) ≤ ϖ := by linarith
  have hErrBound : ∀ k, ResidueFamilyEstimates.oneInProof sc' k = ResidueFamilyEstimates.oneInProof sc k := fun k => by unfold ResidueFamilyEstimates.oneInProof; rw [hT]
  have logInProof_149 : 1 ≤ g.β * sc.T := hE.oneLeMul
  have realInProof_62 : (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
    rw [hT]
    have a0 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
    have a2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
    calc (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ κ * (m + 1) * (1 + Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ Θ ^ 5 := RLeScTheory_2.powBoundInProof_1268 (by linarith)
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := RLeScTheory_2.powBoundInProof_718 hOneStrictBound_2 hPowBound_3
  have hScEqBy_19 : UnivFilterCondition_2 ((g.β * sc'.T) ^ c0) Q' := by
    rw [hT]; exact dirInProof_10.mono (pow_le_pow_right₀ logInProof_149 (by omega))
  have hLogNonneg : ∀ i, Real.log (Q' i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by rw [hT]; exact hLogEqMulLeMulOfNonnegLeft i
  have hb : |((1 : ℤ) : ℝ)| * qInProof * (g.β * sc'.T) ^ c0 ≤ Q' (Fin.last m) := by
    rw [hT, Int.cast_one, abs_one, one_mul]
    have hq := scInProof_17 (Fin.last m)
    rcases le_total 0 qInProof with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 (by omega)) h) hq
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ g.β * sc.T by linarith) c0,
        (Nat.cast_nonneg (Q' (Fin.last m)) : (0 : ℝ) ≤ (Q' (Fin.last m) : ℝ))]
  have hLe : ∀ i : Fin 3, Le (zMod_19 (𝓔 := 𝓔) (N := N) (Q := Q') 1)
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) K (artinLSeriesFilter_2 i)))
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N))) (4 * ResidueFamilyEstimates.oneInProof sc 5) := by
    intro i
    have h := h0 w sc' g (hEImpl.mono (by omega)) 𝓔 qInProof matrixInProof_955 realInProof_62 Q' hScEqBy_19 hLogNonneg 1 hb sc'.n
      (iocExp g i₀ kl hMap) K (artinLSeriesFilter_2 i) (RLeScTheory_2.finCasesEq_28 i)
    rw [hErrBound] at h
    exact Le.lamInProof_2 (FamilyOperations.actSmul h _)
      (mul_le_mul_of_nonneg_right (RLeScTheory_2.rpowNonnegLe _) (valueNonneg_13 sc 5))
  have hξ : ∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) K (artinLSeriesFilter_2 i))) (R' / ϖ)
      (ResidueFamilyEstimates.oneInProof sc 2) := by
    intro i
    have h := hh w sc' g (hEImpl.mono (by omega)) Θ hΘ
      (by rw [hT]; exact le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hS.hPowBound_7)
      κ m hS.hOneLeM hm hκ ϖ R' (by rw [hT]; linarith) (by rw [hG]; exact hPowEqLeCeil) Q' _ K (artinLSeriesFilter_2 i)
    rwa [hErrBound] at h
  have hy : ∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N)))
      (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 2) := by
    intro i
    have h := ArtinLSeries.BelowInProof.coeffConditionFam_3 (w := w) (by omega) hS hinj matrixInProof_955 hLogLePow_15 hR1 hValueNeZero_16 hT (artinLSeriesFilter_2 i)
    rwa [hErrBound] at h
  have hPolynomialMembership := FamilyOperations.actInProof_7 injectiveInProof_2 ArtinLSeries.FloorNonnegCardIccTheory_2.finCasesMap (by norm_num) hNNRealIdentity_2
    (ξ := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) K (artinLSeriesFilter_2 i)))
    (y := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N))) hLe hξ hy
  have hfin := FamilyOperations.actUnivCard (FamilyOperations.actSmul hPolynomialMembership 3) (5 * m)
  have hδ : ((3 : ℝ≥0) : ℝ) * (4 * ResidueFamilyEstimates.oneInProof sc 5 + 20 * ResidueFamilyEstimates.oneInProof sc 2 + 100 / (ϖ : ℝ)) ≤
      Θ ^ 8 * ResidueFamilyEstimates.oneInProof sc 5 := by
    have e2 : ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 5 :=
      ((analyticAtBound sc 2).trans (analyticAtBound sc 3)).trans (analyticAtBound sc 4)
    have e0 := valueNonneg_13 sc 5
    have einv : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hMulEqDivDiv : 100 / (ϖ : ℝ) ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ hValueNeZero_16 hT0Impl]; linarith
    have hLogIdentity_60 : (75 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ hOneStrictBound_2 (by norm_num))
    push_cast
    nlinarith
  have hZModEqFam : Le (zMod_19 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (famInProof_10 (κ := κ) ϖ R' K) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
      (Θ ^ 8 * ResidueFamilyEstimates.oneInProof sc 5) := Le.lamInProof_2 hfin hδ
  have hSqrtBound_4 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ hOneStrictBound_2
  have hPowEqLeTrans : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have hPowLeT_4 : Θ ^ 8 = Θ ^ 3 * Θ ^ 5 := by ring
  have hPowEqPowLePowRight_169 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hk := mul_le_mul_of_nonneg_right hPowEqLeTrans (by positivity : (0 : ℝ) ≤ Θ ^ 5)
  have hLtOfLtOfLeIdentity_8 : FamilyOperations.submoduleInProof_46 (famInProof_10 (κ := κ) ϖ R' K) ≤ Θ ^ 8 := by
    refine (RLeScTheory_2.submoduleLeAdd_11 hOneStrictBound_5 R' (5 * m) (fun v => famInProof_7 (κ := κ) K v) (F := Θ ^ 5)
      (by positivity) (fun v X hX => RLeScTheory_2.famBijective hS hEImpl.subfieldIdentity_2 hn K v X hX)).trans ?_
    rw [hPowLeT_4]; norm_num at hk; linarith
  have hnuImpl : FamilyOperations.submoduleInProof_46 (mulNotMemNonunits (w := w) 𝓔 N ϖ R) ≤ Θ ^ 8 := by
    refine (RLeScTheory_2.submoduleLeAdd_11 hOneStrictBound_5 R (5 * m) (fun v => famInProof (w := w) m v (matrixInProof_47 𝓔 N))
      (F := 2 * Θ ^ 3) (by positivity)
      (fun v X hX => RLeScTheory_2.artinLSeriesLog 𝓔 hinj matrixInProof_955 hLogLePow_15 (by linarith) hκ hm v X hX)).trans ?_
    rw [hPowLeT_4]; norm_num at hk; linarith
  exact ⟨hZModEqFam, hLtOfLtOfLeIdentity_8, hnuImpl⟩

end ArtinLSeries.Filter
