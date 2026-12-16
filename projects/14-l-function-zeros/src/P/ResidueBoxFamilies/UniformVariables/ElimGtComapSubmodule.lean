module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.ResidueBoxFamilies.UniformVariables.ActGt
import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound6
import P.ResidueBoxFamilies.FamilyOperations.MonomialSplitting
import P.ResidueBoxFamilies.UniformVariables.ZModGt
import P.ResidueBoxFamilies.FamilyOperations.ZModGt
import P.ResidueBoxFamilies.UniformVariables.ZModGtCard
import P.ResidueBoxFamilies.UniformVariables.PowLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.MulNonnegIffOfPosRightSumPiEquivTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem addBound_683 (hT : TendstoNhdsCondition sc) : 4 * oneInProof sc 1 + 2 * oneInProof sc 3 ≤ oneInProof sc 4 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  set u : ℝ := sc.T ^ (1 / 81 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hpowImpl : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 81) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    congr 1
    ring
  have e1 : oneInProof sc 1 = (u ^ 27)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold oneInProof
    norm_num
  have e3Impl : oneInProof sc 3 = (u ^ 3)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold oneInProof
    norm_num
  have e4 : oneInProof sc 4 = (u ^ 1)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold oneInProof
    norm_num
  have hTuImpl : sc.T = u ^ 81 := by
    rw [← hpowImpl]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 81 ≤ 3 ^ 81 := pow_le_pow_left₀ (by linarith) hlt.le 81
    have h3 : (3 : ℝ) ^ 81 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hTT : sc.T < sc.T :=
      calc sc.T = u ^ 81 := hTuImpl
        _ ≤ 3 ^ 81 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := hT0Impl
    exact lt_irrefl _ hTT
  rw [e1, e3Impl, e4, ← inv_pow, ← inv_pow, ← inv_pow]
  set v : ℝ := u⁻¹ with hvImpl
  have hv0Impl : 0 ≤ v := by positivity
  have hOneIdentity_14 : v ≤ 1 / 3 := by
    rw [hvImpl]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hv1 : v ≤ 1 := by linarith
  have memComplSingletonIff_3 : v ^ 27 ≤ v ^ 3 := pow_le_pow_of_le_one hv0Impl hv1 (by norm_num)
  have hv2Impl : v ^ 2 ≤ 1 / 9 := by nlinarith
  have hPowEqBy_696 : v ^ 3 ≤ v / 9 := by
    have := mul_le_mul_of_nonneg_right hv2Impl hv0Impl
    rw [pow_succ]
    linarith
  rw [pow_one]
  linarith

theorem sqrtLePow_5 (hT : TendstoNhdsCondition sc) {δ : ℝ}
    (h0 : 0 ≤ (δ + (oneInProof sc 1 + 2 * oneInProof sc 3)) / √2 + 2 * oneInProof sc 1) :
    (δ + (oneInProof sc 1 + 2 * oneInProof sc 3)) / √2 + 2 * oneInProof sc 1 ≤ δ + oneInProof sc 4 := by
  have hk := addBound_683 hT
  have hs2Impl : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := by nlinarith
  have hPowEqPowLePowRight_59 : √2 ≤ 3 / 2 := by nlinarith
  set x : ℝ := δ + (oneInProof sc 1 + 2 * oneInProof sc 3) with hx
  set z : ℝ := x / √2 with hz
  have hxz : x = z * √2 := by rw [hz]; field_simp
  have hzlImpl : -(2 * oneInProof sc 1) ≤ z := by linarith
  have hm : -(2 * oneInProof sc 1) * (√2 - 1) ≤ z * (√2 - 1) := mul_le_mul_of_nonneg_right hzlImpl (by linarith)
  have he1 : 0 ≤ oneInProof sc 1 := by
    unfold oneInProof
    exact Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hm' : -(oneInProof sc 1) ≤ -(2 * oneInProof sc 1) * (√2 - 1) := by nlinarith
  have hδ : δ = z * √2 - (oneInProof sc 1 + 2 * oneInProof sc 3) := by linarith
  rw [hδ]
  nlinarith

instance instNeZeroElim {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem elimGtComapSubmodule {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (hValuePos_26 : (sc.T)⁻¹ ≤ θ) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : FamImpl w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (h : AlgebraMapCondition_2 sc p y lo U δ) :
    AlgebraMapCondition_2 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ)
      (comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (ResidueGeometry.uniqueApplySymmApply _)
        (univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y))))) lo
      (U - 10 * Real.log sc.T) (δ + oneInProof sc 4) := by
  intro intermediateFieldInProof_8 _ elimInProof_170 hLoLeLog_3 J
  classical
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hPowEqPowLePowRight_46 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hExpIdentity_2 : 0 ≤ oneInProof sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT0Impl) _
  obtain ⟨K, hK0, hOneLeMul_2, hLogEqBy_48⟩ := SubOneLtFloorCeilPosTheory.factorialBound_5 hT
  obtain ⟨Q₀, Q', hAevalNeMapZero, hPolynomialIdentity_5, hM⟩ := SubOneLtFloorCeilPosTheory.powLeLog_14 hT hq hLogLeU intermediateFieldInProof_8 elimInProof_170 hLoLeLog_3
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hAevalNeMapZero α).ne'⟩
  haveI : ∀ α, NeZero (Q' α) := fun α => ⟨(hPolynomialIdentity_5 α).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K) := fun α => ⟨(Nat.mul_pos (hAevalNeMapZero α) hK0).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K * K) := fun α => ⟨(Nat.mul_pos (Nat.mul_pos (hAevalNeMapZero α) hK0) hK0).ne'⟩
  have hlm : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by
      push_cast
      exact Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'
  have hK1 : (1 : ℝ) ≤ K := le_trans hExpBound_10 hOneLeMul_2
  have hValueNonneg_38 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.1.trans hUT
  have hLogLePow_22 : ∀ α, Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.2.2.2.1.trans hUT
  have hlc : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K := fun α => hlm _ _ (hAevalNeMapZero α) hK0
  have hLogIdentity_328 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K + Real.log K := fun α => by
    rw [hlm _ _ (Nat.mul_pos (hAevalNeMapZero α) hK0) hK0, hlc]
  have hLogIdentity_313 : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hlc]
    linarith [(hM α).2.2.1]
  have hLogLePow_18 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hLogIdentity_328]
    linarith [(hM α).2.2.1]
  have hPowIdentity_885 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left hOneLeMul_2 (Nat.cast_nonneg _)
  have hPowIdentity_681 : ∀ α, ((Q₀ α * K : ℕ) : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left hOneLeMul_2 (by positivity)
  have hPowIdentity_739 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α =>
    (hM α).1.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) (hPowIdentity_885 α))
  have hDvdMulLeftIdentity : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α =>
    (hPowIdentity_739 α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) (hPowIdentity_681 α))
  have hRpowNeg_3 := hex Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, by linarith [(hM α).2.2.1]⟩)
  have hRpowNeg_4 := hex Q' (fun α => (hM α).2.2.2.1) (fun α => ⟨(hM α).2.2.2.2.1, by linarith [(hM α).2.2.2.2.2.1]⟩)
  have hMulIdentity_437 := hex (fun α => Q₀ α * K) hPowIdentity_739 (fun α => ⟨by rw [hlc]; linarith [(hM α).2.1],
    by rw [hlc]; linarith [(hM α).2.2.1]⟩)
  have hMulIdentity_266 := hex (fun α => Q₀ α * K * K) hDvdMulLeftIdentity (fun α => ⟨by rw [hLogIdentity_328]; linarith [(hM α).2.1],
    by rw [hLogIdentity_328]; linarith [(hM α).2.2.1]⟩)
  choose ζ hPowEqYIdentity hζ using fun α => existsOneDivInvAnti hT (logInProof_167 α) (hRpowNeg_3 α).1.some
  choose hMinGt rpowNeg_3 hPowEqOne using fun α => existsOneDivInvAnti hT (logInProof_167 α) (hRpowNeg_3 α).2.1.some
  choose minInProof_12 rpowNeg minInProof_13 using fun α => existsOneDivInvAnti hT (hLogLePow_22 α) (hRpowNeg_4 α).2.2.1.some
  choose minInProof_14 _ minInProof_15 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (hRpowNeg_3 α).2.2.1.some
  choose minInProof_17 _ minInProof_16 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (hRpowNeg_3 α).2.2.2.1.some
  choose minInProof_18 _ minInProof_19 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (hRpowNeg_3 α).2.2.2.2.1.some
  choose minInProof_20 _ minInProof_21 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (hRpowNeg_3 α).2.2.2.2.2.some
  have h1 := h Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, (hM α).2.2.1⟩) fun α => (hRpowNeg_3 α).1.some
  have hLeMulOfOneLeRightIdentity_2 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α =>
    (hq α).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10).trans (hM α).2.2.2.1)
  have h2 := MeanFixTheory.zModGt_68 hT hσ logInProof_167 hq hLeMulOfOneLeRightIdentity_2 θ (fun α => (hRpowNeg_3 α).1.some) y h1
  have h3 : CondSuccCondition (univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd
      (famZMod_7 θ Q' (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))))
      (FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl)) (√(∑ _α : σ, oneInProof sc 3 ^ 2)) :=
    MeanFixTheory.univCardFamZMod θ (e := fun _ => oneInProof sc 3) (fun _ => hExpIdentity_2) fun α Z X' setoidInProof_19 =>
      MeanFixTheory.distBound_179 hValuePos_26 hθ hT (hPowIdentity_885 α) (hLogIdentity_313 α) (hM α).2.2.2.2.2.2.1 (hMulIdentity_437 α).1.some
        (hMulIdentity_437 α).2.1.some (hMulIdentity_437 α).2.2.1.some (hMulIdentity_437 α).2.2.2.1.some (hMulIdentity_437 α).2.2.2.2.1.some
        (hMulIdentity_437 α).2.2.2.2.2.some (hPowIdentity_681 α) (hLogLePow_18 α) (hMulIdentity_266 α).2.1.some (hζ α) (hPowEqOne α) (minInProof_13 α) (minInProof_15 α)
        (minInProof_16 α) (minInProof_19 α) (minInProof_21 α) setoidInProof_19
  simp only [hPowEqYIdentity, rpowNeg_3, rpowNeg] at h3
  have h4 := actInProof_3 h2 h3
  let mvPolynomialWittVector_2 : ∀ s : σ ⊕ σ, w.AtTopMeasureCondition sc (Sum.elim Q₀ Q' s)
      (Sum.elim (fun α m μ => min (p α m μ) θ) (fun α m μ => p α m μ - θ) s) := fun s =>
    match s with
    | .inl α => (hRpowNeg_3 α).2.1.some
    | .inr α => (hRpowNeg_4 α).2.2.1.some
  have h5 := MeanFixTheory.zModGt_47 (Q := Sum.elim Q₀ Q') (fun s => (mvPolynomialWittVector_2 s).toNeZeroSubmoduleZModDigitsData.toFamImpl)
    (univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y)))) h4
  have hsum : √(∑ _α : σ, oneInProof sc 3 ^ 2) = oneInProof sc 3 * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hExpIdentity_2, mul_comm]
  have hcard : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  set rpowNeg_2 : ℝ := (δ + (oneInProof sc 1 + 2 * oneInProof sc 3)) / √2 with rpowNeg_4
  have hB : δ * √(Fintype.card σ) + oneInProof sc 1 * √(Fintype.card σ) + 2 * √(∑ _α : σ, oneInProof sc 3 ^ 2) =
      rpowNeg_2 * √(Fintype.card (σ ⊕ σ)) := by
    rw [hsum, hcard, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), rpowNeg_4]
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  have h6Impl := actInProof h5 (le_of_eq hB)
  have hσ2 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have hLogIdentity_232 : ∀ s, Real.log ((Sum.elim Q₀ Q' s : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun s => by
    cases s with
    | inl α => exact logInProof_167 α
    | inr α => exact hLogLePow_22 α
  have hElimIdentity_34 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 4 ≤ intermediateFieldInProof_8 s := fun s =>
    (mul_le_mul_of_nonneg_left hPowEqPowLePowRight_46 (Nat.cast_nonneg _)).trans (elimInProof_170 s)
  have hIntermediateFieldIdentity_27 : ∀ s, (intermediateFieldInProof_8 s : ℝ) * sc.T ^ 4 ≤ ((Sum.elim Q₀ Q' s : ℕ) : ℝ) := fun s => by
    cases s with
    | inl α => exact (hM α).2.2.2.2.2.2.2.1
    | inr α => exact (hM α).2.2.2.2.2.2.2.2
  have h7 := ProdEqMulProdSdiffSingletonOfMemTheory_2.zModGtCard hT hσ2 _ hLogIdentity_232 mvPolynomialWittVector_2 h6Impl hElimIdentity_34 hIntermediateFieldIdentity_27 J
  refine ⟨h7.1, fun A X modInProof => ?_⟩
  have d := h7.2 A X modInProof
  have d0 := dist_nonneg.trans d
  rcases (Real.sqrt_nonneg (Fintype.card (σ ⊕ σ) : ℝ)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at d ⊢
    exact d
  · have hnn : 0 ≤ rpowNeg_2 + 2 * oneInProof sc 1 := (mul_nonneg_iff_of_pos_right hpos).mp d0
    exact d.trans (mul_le_mul_of_nonneg_right (sqrtLePow_5 hT hnn) hpos.le)

end ArtinLSeries.ResidueFamilyEstimates.MulNonnegIffOfPosRightSumPiEquivTheory
