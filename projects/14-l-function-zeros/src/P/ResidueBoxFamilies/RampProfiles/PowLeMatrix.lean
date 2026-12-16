module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.BoxTileEstimates.SaturatedSystems.AdjugateEqPerm
public import P.ResidueBoxFamilies.RationalPointProperty.LogIdentity
public import P.ResidueBoxFamilies.RampProfiles.ILtBase
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.OneAddMulLePowLtCeilTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

set_option maxHeartbeats 800000 in
theorem powLeMatrix_28 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r M : ℕ) (g : ℤ → ℕ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η M → r + 1 ≤ M → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m (fun _ : Unit => g) → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : w.AtTopMeasureCondition sc Q₁ ((MatrixInProof.matrixInProof_42 g).of_applyInProof h η))
      (J₀ : ∀ l : Fin (r + 1), w.AtTopMeasureCondition sc Q₀ ((matrixInProof_103 r g l).of_applyInProof h η)),
    ∀ R : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
      CondSuccCondition (FullImpl.famZMod_6 r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun β : Unit × Fin (r + 1) => (J₀ β.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-A)) := by
  obtain ⟨hHfull, hfull⟩ := FullImpl.submoduleMembership_2 hT hH
  refine ⟨hHfull, fun ce hce A => ?_⟩
  obtain ⟨C, cF, hF⟩ := hfull ce hce ⌈A⌉₊
  obtain ⟨c', hD⟩ := RampProfiles.logIdentity_48 hHfull (max cF C)
  refine ⟨c' + cF + C + 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r M g hSet hSt hrM hr1 hrm hmn hDepPos_3 hByIdentity Q₁ Q₀ _ _ hQ hLogLePow_12 hMulLeAlgebraicNumbers J J₀ R hR1 hR2Impl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hByIdentity.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hLe_50
  have hPowLeT : Θ ^ c ≤ sc.T := hSt.pow_le
  have hPowEqPowLePowRight_121 : Θ ^ c' ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowLeT
  have hPowEqPowLePowRight_98 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowLeT
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hSet.hPowLeH
  have hh : 0 < h := by linarith
  have hη : 0 < η := hSt.subringMembershipIdentity
  have existsCongr : η ≤ 1 / 50 := hSt.arithmeticPos.trans (by norm_num)
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hSt.hNBound hSet.addBound_6)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have hCutOutInWeightIdentity := CutOutInWeightImpl.PostCarrier.leTransMaxBound hx (show c' ≤ c by omega) hSet
  have hLogBound_55 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
  have hi₀ : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) < (C : ℝ) * Real.log Θ / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hLogBound_55) hη.le)
    have h2 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ (C : ℝ) * Real.log Θ + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have h3 : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have h4 := mul_le_mul_of_nonneg_right h3 hLogBound_55
    have h5 : η ≤ 1 := by linarith [hSt.arithmeticPos]
    linarith
  obtain ⟨invLeInv, hStepIdentity_2, hExpLeMul_5⟩ := hD ce B x sc h η Θ hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊ hCutOutInWeightIdentity hce hByIdentity hLe_50 hPowEqPowLePowRight_121
    hSt.eta hi₀ rfl
  have hAddBound_15 : (1 : ℝ) ≤ (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β := (one_le_pow₀ coefficientNormInProof).trans hStepIdentity_2.2.2.1
  have formHeightInProof_10 : (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β ≤ h := by
    show h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      linarith))
  have hBaseIdentity_4 : (1 : ℝ) ≤ (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T := by nlinarith
  have hBaseEqPowLePowRight : ((Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hBaseIdentity_4 (le_max_left cF C)).trans hExpLeMul_5
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe).trans hSet.hPowBound_5
  have hPowEqPowLePowRight : sc.G ^ cF ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl (by omega)).trans hSet.hPowBound_15
  have hrn : r ≤ sc.n := hrm.trans (by exact_mod_cast hmn)
  have realInProof_61 : (r : ℝ) ≤ Θ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hrM
    push_cast at h1
    linarith [hSt.names]
  have hLogIdentity_32 : Real.log ((Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ≤ Θ :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right formHeightInProof_10 hT0Impl.le)).trans hSt.hT
  have hϖ : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) = 2 / 5 * ((Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * Real.exp ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) * (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).η)) := by
    rw [Real.coe_toNNReal _ (by linarith)]
    show 2 / 5 * h = 2 / 5 * (h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) * Real.exp (((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η))
    rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hfnImpl : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≤ sc.n := fun i => (hDepPos_3.1 () _).trans (by exact_mod_cast hmn)
  have hILtBase : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≠ 0 → i < (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).K ∧
      (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).tendstoGtElimDistinct i ⊆ Set.Icc (3 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) (4 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) := by
    intro i hi
    rw [Real.coe_toNNReal _ (by linarith)]
    exact ToEmbeddingMeanTheory.iLtBase hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ (hDepPos_3.2 ()) i hi
  have hToNNRealEqBy_2 : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) * sc.G ^ 2 ≤ R := by
    rw [Real.coe_toNNReal _ (by linarith)]
    exact hR1
  have hAddEqAbsNonneg : (C : ℝ) ≤ sc.Y := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) C
    have h2C : (1 + 1 : ℝ) ^ C ≤ Θ ^ C := pow_le_pow_left₀ (by norm_num) (by linarith) C
    have h3 : Θ ^ C ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    have h4 : sc.T ≤ h * sc.T := le_mul_of_one_le_left hT0Impl.le hh1Impl
    have h5 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
    have h6Impl : (h * sc.T) ^ c ≤ sc.Y := hSet.mulBoundInProof_2.trans sc.logLe_2
    linarith
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe).trans hSet.mulBoundInProof_2).trans sc.logLe_2
  have hY0Impl : (0 : ℝ) ≤ sc.Y := by linarith
  have hCr : (C : ℝ) ^ r ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hAddEqAbsNonneg r).trans (pow_le_pow_right₀ hHahnSeriesIdentity hrn)
  have hBaseIdentity_6 : ((Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right formHeightInProof_10 hT0Impl.le) cF).trans
      (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega))
  have hLamIdentity_3 : sc.Y ^ sc.n * sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hHahnSeriesIdentity (by omega)
  have placeInProof_29 : (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ Q₀ := by
    calc (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * (h * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCr (pow_nonneg hY0Impl _)) hBaseIdentity_6 (pow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg hY0Impl _) (pow_nonneg hY0Impl _))
      _ ≤ sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c := mul_le_mul_of_nonneg_right hLamIdentity_3 (pow_nonneg (by linarith) _)
      _ ≤ Q₀ := hMulLeAlgebraicNumbers
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = FullImpl.rangeIndicator_2 (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) →
      ∀ (a' : Fin (r + 1) → ℕ → ℝ → ℝ≥0), (∀ l, a' l = FullImpl.rangeIndicator_3 (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l) →
      ∀ (J : w.AtTopMeasureCondition sc Q₁ a) (J₀ : ∀ l, w.AtTopMeasureCondition sc Q₀ (a' l)),
      CondSuccCondition (FullImpl.famZMod_6 r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun β : Unit × Fin (r + 1) => (J₀ β.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-((⌈A⌉₊ : ℕ) : ℝ))) := by
    intro a ha a' ha' J J₀
    obtain rfl : a' = fun l : Fin (r + 1) => FullImpl.rangeIndicator_3 (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l := funext ha'
    subst ha
    exact hF w sc (Base.expMulPos h η hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) invLeInv (ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hStepIdentity_2 (le_max_left cF C)) hBaseEqPowLePowRight hByIdentity hPowEqPowLePowRight hSet.fderivEqElim
      Θ r hr1 hrn realInProof_61 hLe_50 hPowEqPowLePowRight_98 hSt.oneLeMulOfOneLeOfOneLe hLogIdentity_32 (show η ≤ 1 / 10 by linarith [hSt.arithmeticPos]) _ ⌈(C : ℝ) * Real.log Θ / η⌉₊ le_rfl le_rfl
      hϖ (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) hfnImpl hILtBase R hToNNRealEqBy_2 hR2Impl Q₁ Q₀ hQ hLogLePow_12 placeInProof_29 J J₀
  have hmainImpl := key _ (by rw [Base.rangeIndicatorEqMatrix, ToEmbeddingMeanTheory.matrixEqBase hη ⌈(C : ℝ) * Real.log Θ / η⌉₊ (hDepPos_3.2 ())]) _
    (fun l => (ToEmbeddingMeanTheory.baseEqOfApply hh hη existsCongr ⌈(C : ℝ) * Real.log Θ / η⌉₊ (hDepPos_3.2 ()) r l).symm) J J₀
  intro X hX
  refine (hmainImpl X hX).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (neg_le_neg (Nat.le_ceil A))

end ArtinLSeries.RampProfiles.OneAddMulLePowLtCeilTheory
