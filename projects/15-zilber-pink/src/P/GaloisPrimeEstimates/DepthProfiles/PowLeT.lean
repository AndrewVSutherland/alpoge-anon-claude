module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.DepthProfiles.ExistsPowNonneg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FloorNatCastDivInvEqMulTheory

theorem powLeT {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)
    (ω : TotalDegreeRegularCondition) {PosDefCondition m : ℕ} {T η : ℝ} {K SubgroupTopCondition_3 hPowEqBy_3 KerIsOfFinAddOrderRangeKerData W hDepthLe_9 : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ SubgroupTopCondition_3)
    (hAB : 4 * (SubgroupTopCondition_3 + 1) ≤ hPowEqBy_3) (hAZ : SubgroupTopCondition_3 ≤ hDepthLe_9) (hBg : 1 ≤ KerIsOfFinAddOrderRangeKerData) (hm : 1 ≤ m)
    (floorNatCast : ω.LowStepFtopData PosDefCondition (2 * PosDefCondition)) (naturalInProof_40 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (PosDefCondition : ℝ)) ≤ T)
    (logInProof_152 : Real.log (2 * (PosDefCondition : ℝ)) ≤ T) (hΛ : T ^ ((KerIsOfFinAddOrderRangeKerData + SubgroupTopCondition_3) * 20) ≤ ω.Λ) (hValueNonneg_21 : 0 < η)
    (hLe_62 : η ≤ 1 / 50) (hOneLeMul_2 : (K : ℝ) ≤ T) (expInProof_157 : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (PosDefCondition : ℝ))
    (hPowBound_107 : T ^ W ≤ ω.Λ) (consValFinOne : w.SubalgebraIdealCondition ω PosDefCondition (T ^ hDepthLe_9)⁻¹) (hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ T) :
    ∃ (sc sc₁ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ SubgroupTopCondition_3)⁻¹ ∧
      sc.τ = (T ^ hPowEqBy_3)⁻¹ ∧ sc.G = T ^ KerIsOfFinAddOrderRangeKerData ∧ sc.lo = PosDefCondition ∧ sc.Y = 2 * PosDefCondition ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ SubgroupTopCondition_3)⁻¹ ∧ sc₁.τ = (T ^ hPowEqBy_3)⁻¹ ∧ sc₁.G = T ^ KerIsOfFinAddOrderRangeKerData ∧
      sc₁.lo = PosDefCondition ∧ sc₁.Y = 2 * PosDefCondition ∧ g.β = T ^ hPowEqBy_3 ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ hPowEqBy_3 → (T ^ hPowEqBy_3 * T₀) ^ j ≤ T ^ W →
        (T ^ hDepthLe_9)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.AlgebraMapCondition_4 j sc g T₀) ∧
      ∀ j : ℕ, j ≤ SubgroupTopCondition_3 → (T ^ hPowEqBy_3 * T) ^ j ≤ T ^ W → w.RpowNonnegCondition j sc g := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hTleImpl : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ coefficientNormInProof h
  have hLtOfLtOfLeIdentity : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos hT0Impl n
  have hLogEqLeTrans_5 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := hTleImpl 1 n h; rwa [pow_one] at this
  have hIndepGt : T ≤ T ^ KerIsOfFinAddOrderRangeKerData := hLogEqLeTrans_5 KerIsOfFinAddOrderRangeKerData hBg
  have hEBound : (T ^ SubgroupTopCondition_3)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hT0Impl (hLogEqLeTrans_5 SubgroupTopCondition_3 hA1)
  have hAddEqLeTrans : (T ^ hPowEqBy_3)⁻¹ ≤ ((T ^ SubgroupTopCondition_3)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (hLtOfLtOfLeIdentity _) (hTleImpl _ _ (by omega))
  have hPowEqBy_46 : (T ^ KerIsOfFinAddOrderRangeKerData / (T ^ SubgroupTopCondition_3)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, hDepthLe_8, hMulIdentity_26, hSubalgebraIdentity_9, hPowEqBy_5, hDepthLe_7, hMvPolynomialIdentity_26, hDepthLe_5, hDepthLe_6⟩ := existsPowNonneg ω floorNatCast (by omega)
    naturalInProof_40 (by linarith) hIndepGt (inv_pos.2 (hLtOfLtOfLeIdentity SubgroupTopCondition_3)) hEBound (inv_pos.2 (hLtOfLtOfLeIdentity hPowEqBy_3)) hAddEqLeTrans hPowEqBy_46
  obtain ⟨sc₁, hSubNeSubNeZero_2, hH1NeZero, hEncardEqLtOfLeOfLt, lamInProof_79, hFderivLeP, hLeTransIdentity_5, depthLe_4, hByIdentity_4⟩ := existsPowNonneg ω floorNatCast le_rfl
    (by rw [Nat.cast_one, one_mul]; exact logInProof_152) (by linarith) hIndepGt (inv_pos.2 (hLtOfLtOfLeIdentity SubgroupTopCondition_3)) hEBound
    (inv_pos.2 (hLtOfLtOfLeIdentity hPowEqBy_3)) hAddEqLeTrans hPowEqBy_46
  obtain ⟨g, hHIdentity, hEqInProof_45, hToNatIdentity⟩ : ∃ g : TendstoFinsetSumCondition, g.β = T ^ hPowEqBy_3 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ hPowEqBy_3, η, K, hLtOfLtOfLeIdentity hPowEqBy_3, hValueNonneg_21, hLe_62⟩, rfl, rfl, rfl⟩
  have hCardEqBy_6 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ hPowEqBy_3 → (T ^ hPowEqBy_3 * T₀) ^ j ≤ T ^ W →
      (T ^ hDepthLe_9)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.AlgebraMapCondition_4 j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have intermediateFieldAdjoin_53 := PairMemDomUpperData.SubalgebraIdealCondition.mono w h4 consValFinOne
    refine ⟨?_, ?_, hAlgebraMapLeT.trans h1⟩
    · unfold SubringOrderExponentTestData
      rw [hToNatIdentity, hEqInProof_45, hHIdentity, hDepthLe_5, hDepthLe_8, hDepthLe_6, Nat.floor_natCast]
      exact ⟨hOneLeMul_2.trans h1, expInProof_157.trans h1, h2, h3.trans hYW, h3.trans hPowBound_107, rfl, intermediateFieldAdjoin_53.1, le_rfl⟩
    · rw [hDepthLe_8, hDepthLe_5, Nat.floor_natCast]; exact intermediateFieldAdjoin_53
  refine ⟨sc, sc₁, g, hDepthLe_8, hMulIdentity_26, hSubalgebraIdentity_9, hPowEqBy_5, hDepthLe_7, hMvPolynomialIdentity_26, hDepthLe_5, hDepthLe_6, hSubNeSubNeZero_2, hH1NeZero, hEncardEqLtOfLeOfLt, lamInProof_79, hFderivLeP, hLeTransIdentity_5,
    depthLe_4, hByIdentity_4, hHIdentity, hEqInProof_45, hToNatIdentity, hCardEqBy_6, fun j hj h3 => ?_⟩
  have hwl : w.AlgebraMapCondition_4 j sc g sc.T := by
    rw [hSubalgebraIdentity_9]
    exact hCardEqBy_6 j T le_rfl (hTleImpl _ _ (by omega)) h3 (inv_anti₀ (hLtOfLtOfLeIdentity j) (hTleImpl _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [hPowEqBy_5, hSubalgebraIdentity_9]; exact inv_anti₀ (hLtOfLtOfLeIdentity j) (hTleImpl _ _ hj)
  · rw [hHIdentity, hDepthLe_7]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FloorNatCastDivInvEqMulTheory
