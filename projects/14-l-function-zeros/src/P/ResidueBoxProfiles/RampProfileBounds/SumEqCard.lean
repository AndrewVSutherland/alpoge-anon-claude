module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.SumIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.RpowNegOneStopTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArtinLSeries.FamilyOperations

theorem zMod_180 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    (ξ : FamImpl w (∀ α, ZMod (Q α))) (y : FamImpl w (∀ α, ZMod (q α))) : Le zMod_2 ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

theorem hrAntitoneNatOfSuccLe {r : ℕ} {k₀ k₁ : ℤ} {ω P : MatrixInProof} (hr : 1 ≤ r) (hP : P.SubringLamCondition r k₀ k₁)
    (hs : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ P j k) :
    ω.SubringLamCondition r k₀ k₁ := by
  obtain ⟨_, h1, h2, h3⟩ := hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => (hle j k).trans (h1 j k),
    fun j k hj => le_antisymm ((hle j k).trans (h2 j k hj).le) (by positivity), fun j k hNeInProof => h3 j k ?_⟩
  · have h := hs j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have key : ((ω (j + 1) k : ℝ≥0) : ℝ) ≤ ω j k := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (by linarith : (0 : ℝ) < r) (sub_pos.mpr hlt)]
    exact_mod_cast key
  · intro hz
    apply hNeInProof
    exact le_antisymm (hz ▸ hle j k) (by positivity)

theorem coeffCondition_16 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R o o' : ℝ} (h : CoeffCondition_3 y R o)
    (ho : o ≤ o') : CoeffCondition_3 y R o' := fun X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans ho⟩

theorem analyticAtBound {sc : UltrafilterTendstoAtTopRepData} (hT : 1 ≤ sc.T) {k k' : ℕ} (hk : k ≤ k') : ResidueFamilyEstimates.oneInProof sc k ≤ ResidueFamilyEstimates.oneInProof sc k' := by
  unfold ResidueFamilyEstimates.oneInProof
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 / 3 : ℝ)) ^ k' ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem unfoldRpowNegOneLe {sc : UltrafilterTendstoAtTopRepData} (hT : 1 ≤ sc.T) : sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
  unfold ResidueFamilyEstimates.oneInProof
  rw [← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hT
  norm_num

theorem envExpBound {c : ℕ} {Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U envInProof US zc δ δ₁ o e Λ : ℝ}
    (hR : ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ) :
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 :=
  ⟨hR.env, hR.realInProof_8, hR.mulLeDim, hR.expBound_4, hR.hLe_21, hR.r_le, hR.logInProof_10, hR.hLoBound, hR.hPowBound_36,
    hR.hPowLeSide, hR.hUSLePow, hR.arithmeticAllDegreesFormLe, hR.logBound_63, hR.hLogLeUS, hR.card_le, hR.hPowBound_37, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩


theorem sumEqCard {s δ e1 e5 e6 e7Impl κ u v submatrixInProof_10 submatrixInProof o realInProof_39 hHrr_3 C1 : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (he1 : 0 ≤ e1) (hE1Bound : e1 ≤ e7Impl) (hExpIdentity_6 : 0 ≤ e5) (hLe_119 : e5 ≤ e7Impl) (hValueNonneg_40 : 0 ≤ e6) (hLe_109 : e6 ≤ e7Impl)
    (hκ : κ ≤ 2 * e7Impl) (hu : u ≤ e7Impl) (hv0Impl : 0 ≤ v) (hvImpl : v ≤ e7Impl) (hPowBound_101 : 0 ≤ submatrixInProof_10) (hrx : 0 ≤ submatrixInProof) (ho : 0 ≤ o)
    (hδr : 0 ≤ realInProof_39) (hcomapImpl : 0 ≤ C1) :
    δ * s + e1 * s + 8 * κ + e5 + 20 * (e6 + C1 * (submatrixInProof * o + realInProof_39)) + u
        + 2 * ((hHrr_3 * e7Impl + hHrr_3 * submatrixInProof_10) * s + hHrr_3 * e7Impl + hHrr_3 * v) ≤
      (δ + (100 + 10 * |hHrr_3| + 20 * C1) * e7Impl + (100 + 10 * |hHrr_3| + 20 * C1) * submatrixInProof_10
        + (100 + 10 * |hHrr_3| + 20 * C1) * submatrixInProof * o + (100 + 10 * |hHrr_3| + 20 * C1) * realInProof_39 - 2 * e1) * s := by
  have hs0 : 0 ≤ s := by linarith
  have hValueNonneg_56 : 0 ≤ e7Impl := he1.trans hE1Bound
  have hA := abs_nonneg hHrr_3
  have hCIImpl := le_abs_self hHrr_3
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ x * s := fun x hx => le_mul_of_one_le_right hx hs
  have f1 : hHrr_3 * e7Impl * s ≤ |hHrr_3| * e7Impl * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCIImpl hValueNonneg_56) hs0
  have f2 : hHrr_3 * submatrixInProof_10 * s ≤ |hHrr_3| * submatrixInProof_10 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCIImpl hPowBound_101) hs0
  have f3Impl : hHrr_3 * e7Impl ≤ |hHrr_3| * e7Impl * s :=
    (mul_le_mul_of_nonneg_right hCIImpl hValueNonneg_56).trans (up _ (mul_nonneg hA hValueNonneg_56))
  have f4 : hHrr_3 * v ≤ |hHrr_3| * e7Impl * s :=
    ((mul_le_mul_of_nonneg_right hCIImpl hv0Impl).trans (mul_le_mul_of_nonneg_left hvImpl hA)).trans (up _ (mul_nonneg hA hValueNonneg_56))
  have f5 : e7Impl ≤ e7Impl * s := up _ hValueNonneg_56
  have pairIdentity_2 : C1 * submatrixInProof * o ≤ C1 * submatrixInProof * o * s := up _ (mul_nonneg (mul_nonneg hcomapImpl hrx) ho)
  have valueEqZero_24 : C1 * realInProof_39 ≤ C1 * realInProof_39 * s := up _ (mul_nonneg hcomapImpl hδr)
  have subgroupRelFderivIdentity : e1 * s ≤ e7Impl * s := mul_le_mul_of_nonneg_right hE1Bound hs0
  have g1 : 0 ≤ C1 * e7Impl * s := mul_nonneg (mul_nonneg hcomapImpl hValueNonneg_56) hs0
  have g2 : 0 ≤ |hHrr_3| * e7Impl * s := mul_nonneg (mul_nonneg hA hValueNonneg_56) hs0
  have continuousLinearMapInProof : 0 ≤ submatrixInProof_10 * s := mul_nonneg hPowBound_101 hs0
  have subgroupInProof_2 : 0 ≤ |hHrr_3| * submatrixInProof_10 * s := mul_nonneg (mul_nonneg hA hPowBound_101) hs0
  have decayLog : 0 ≤ C1 * submatrixInProof_10 * s := mul_nonneg (mul_nonneg hcomapImpl hPowBound_101) hs0
  have liftExistsNatGe : 0 ≤ submatrixInProof * o * s := mul_nonneg (mul_nonneg hrx ho) hs0
  have impLieMem : 0 ≤ |hHrr_3| * submatrixInProof * o * s := mul_nonneg (mul_nonneg (mul_nonneg hA hrx) ho) hs0
  have subDep_3 : 0 ≤ realInProof_39 * s := mul_nonneg hδr hs0
  have finrankPosTransLe : 0 ≤ |hHrr_3| * realInProof_39 * s := mul_nonneg (mul_nonneg hA hδr) hs0
  have hGBound : 0 ≤ e7Impl * s := mul_nonneg hValueNonneg_56 hs0
  nlinarith only [f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe, hGBound, hLe_119, hLe_109, hκ, hu, hδ]

end ArtinLSeries.CutOutInWeightImpl.RpowNegOneStopTheory
