module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.ResidueBoxFamilies.CoefficientNets.TopBound
public import P.GaloisReductionEstimates.PrimeDigitCones.FamSmul
public import P.ResidueBoxFamilies.CoefficientNets.SingleNegZMod
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

namespace SqrtMulMulNegOfNegOfPosTheory

theorem rpowNonnegLe (v : SpecAlgebraicClosureCarrier) : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by
  rcases v with _ | _ <;> norm_num [padicIntDistinct]

theorem maxLePow_27 {T τ S Λ : ℝ} (hT : 100 ≤ T) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ 2 / T)
    (hS : S ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) :
    4 * max Λ 0 * toFunToLex τ S ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have hT0Impl : 0 ≤ T := by linarith
  have hLtOfLtOfLeIdentity : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt hT0Impl
  have hs2Impl : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSqrtPosIdentity : 0 < √T := by linarith
  have hPowEqLeTrans_3 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hT0Impl, ← Real.sqrt_eq_rpow, div_le_iff₀ hLtOfLtOfLeIdentity]
    calc (2 : ℝ) ≤ √T := hs2Impl
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hSqrtPosIdentity.ne', hsq]
  have hLogCard_2 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans hPowEqLeTrans_3
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hLogCard_2 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul hT0Impl]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS inlInProof_57
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hLogCard_2 (Real.rpow_nonneg hT0Impl _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add hLtOfLtOfLeIdentity _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hpowImpl : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
  have hk : toFunToLex τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold toFunToLex
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, hpowImpl]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (by positivity [Real.rpow_nonneg hT0Impl (-(3 / 16 : ℝ))])
  have hValueNonneg_27 : max Λ 0 ≤ T ^ (1 / 100 : ℝ) := max_le hΛ (Real.rpow_nonneg hT0Impl _)
  have hk0Impl : 0 ≤ toFunToLex τ S := Real.sqrt_nonneg _
  calc 4 * max Λ 0 * toFunToLex τ S ≤ 4 * T ^ (1 / 100 : ℝ) * (2 * T ^ (-(3 / 16 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hValueNonneg_27 (by norm_num)) hk hk0Impl
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hT0Impl _))
    _ = 8 * T ^ ((1 / 100 : ℝ) + -(3 / 16 : ℝ)) := by rw [Real.rpow_add hLtOfLtOfLeIdentity]; ring
    _ ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)) (by norm_num)

theorem valuePos_290 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {ϖ : ℝ} (i₀ : ℕ)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hArithmeticActionMemSubmodule : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 2 / ϖ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hβ := g.hValuePos
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have valuationAlgebraMap_7 : 2 / 5 * g.β ≤ ϖ := by rw [hϖ]; nlinarith
  have hNNRealIdentity_2 : 0 < ϖ := lt_of_lt_of_le (by positivity) valuationAlgebraMap_7
  refine ⟨hNNRealIdentity_2, ?_⟩
  have h1 : 2 / ϖ ≤ 5 * g.β⁻¹ := by
    calc 2 / ϖ ≤ 2 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) valuationAlgebraMap_7
      _ = 5 * g.β⁻¹ := by field_simp
  have he := sc.addLeLog
  have hEPos := sc.valuePos
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right he hT0Impl
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : 5 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos hLtOfLtOfLeIdentity 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    nlinarith
  have h5 : (sc.T ^ 7)⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg hT0Impl, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h6Impl := sc.hPowBound_2
  linarith

end SqrtMulMulNegOfNegOfPosTheory

open SqrtMulMulNegOfNegOfPosTheory in
theorem logIdentity_82 : ∀ c₀ ce : ℕ, ∃ C₀ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 2 ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl hMap : ℕ), kl ≤ i₀ → i₀ + hMap ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (matrixInProof_47 𝓔 N) →
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (FamilyOperations.distDistBound (5 * m : ℝ≥0) id (mulNotMemNonunits 𝓔 N ϖ R)) (ResidueFamilyEstimates.oneInProof sc 6) →
      FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
              (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
              (C * m ^ 3 * √(ε * κ) + ResidueFamilyEstimates.oneInProof sc 7)) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : ArtinLSeriesCarrier_2 G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : SpecAlgebraicClosureCarrier → FamImpl w (∀ α, ZMod (q α))) (ρ : SpecAlgebraicClosureCarrier → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, FamilyOperations.distLeAdd (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (zMod_51 𝓔 N) (x v)
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound (ρ v : ℝ≥0) id (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (δ' * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m)))) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
      ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : ArtinLSeriesCarrier_2 G κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 g i₀ kl hMap (α.1.2, α.2)), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le (zMod_2 (q := fun _ => N₁)) (famInProof_3 ϖ Rx x)
    (FamilyOperations.add (FamImpl.filterLocal (5 * m + sumInProof_4 fun v => (ρ v : ℝ≥0))) (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
    (C₀ * (C * m ^ 3 * √ε + δ' + e + o + ResidueFamilyEstimates.oneInProof sc 7) * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m))) := by
  intro c₀ ce
  obtain ⟨C₁, hC₁⟩ := topBound_6 c₀ ce
  refine ⟨2 * C₁ + 100, ?_⟩
  intro C c hC hc w sc g invLeInv hStepIdentity_2 hExpLeMul_5 hPowEqPowLePowRight he hByIdentity ε Θ m κ hε hSubMemPow hη hκ hm hmn hMBound_6 hLe_51 hLe_78 rpowNonneg_5 hΘ realInProof_72 hPowBound_3
    ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ rpowNonneg_17 rpowNonneg_7 N _ hCorollariesEqBy_2 hLogBound_64 𝓔 toNatInProof_18 hinj hbdImpl R hR1 hR2Impl valuationAlgebraMap_5 hmodImpl finiteIndexInProof_17 G _ _ _ q _ x ρ δ' S Λ e
    hG hS hΛ hρ hq rpowNonneg_11 Rx o hCoeffConditionFam hx N₁ _ hN₁ hN₁' ζ hζ
  classical
  have h1 := hC₁ C c hC (by omega) w sc g invLeInv hStepIdentity_2 he.ge hExpLeMul_5 hPowEqPowLePowRight hByIdentity ε Θ m κ hε hSubMemPow hη hκ hm hmn hMBound_6 hLe_51
    hLe_78 rpowNonneg_5 hΘ realInProof_72 hPowBound_3 ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ rpowNonneg_17 rpowNonneg_7 N hCorollariesEqBy_2 hLogBound_64 𝓔 toNatInProof_18 hinj hbdImpl R hR1 hR2Impl valuationAlgebraMap_5 hmodImpl G q x ρ
    δ' S Λ e hG hS hΛ hρ hq rpowNonneg_11 Rx o hCoeffConditionFam hx
  have h2 := famSmul_2 (w := w) (N₁ := N₁) 𝓔 (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (fun α => (ζ α).toFamImpl) (5 * m : ℝ≥0)
    ((5 * m : ℝ≥0) + sumInProof_4 fun v => (ρ v : ℝ≥0)) (C * m ^ 3 * √(ε * κ) + ResidueFamilyEstimates.oneInProof sc 7)
    (fun g' => finiteIndexInProof_17 N₁ hN₁ hN₁' (fun β => ζ ((g', β.1), β.2)) (fun β => hζ _))
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hOneStrictBound_3 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hLeMaxRightIdentity : (1 : ℝ) ≤ κ := by exact_mod_cast hOneStrictBound_3
  have hG1Impl : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hENNRealIdentity : (Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ) = Fintype.card G * κ * (m + 1) := by
    simp only [ArtinLSeriesCarrier_2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at h1 ⊢
  have hAStrictBound : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have realInProof_62 : (1 : ℝ) ≤ κ * (m + 1) := one_le_mul_of_one_le_of_one_le hLeMaxRightIdentity hAStrictBound
  have hM1 : (1 : ℝ) ≤ Fintype.card (ArtinLSeriesCarrier_2 G κ m) := by
    rw [hENNRealIdentity]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hG1Impl hLeMaxRightIdentity) hAStrictBound
  have hP1 : 1 ≤ P := by
    rw [hP, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hM1
  have hP0 : 0 ≤ P := by linarith
  have hB2 : √(Fintype.card G : ℝ) ≤ P := by
    rw [hP]; apply Real.sqrt_le_sqrt; rw [hENNRealIdentity, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) realInProof_62
  have hB1' : √(Fintype.card G : ℝ) * √(ε * κ) ≤ √ε * P := by
    rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul hε.le]
    apply Real.sqrt_le_sqrt
    rw [hENNRealIdentity]
    have h0 : 0 ≤ ε * (Fintype.card G * κ) := by positivity
    calc (Fintype.card G : ℝ) * (ε * κ) = ε * (Fintype.card G * κ) * 1 := by ring
      _ ≤ ε * (Fintype.card G * κ) * (m + 1) := mul_le_mul_of_nonneg_left hAStrictBound h0
      _ = ε * (Fintype.card G * κ * (m + 1)) := by ring
  have hA0Impl : 0 ≤ (C : ℝ) * m ^ 3 := by positivity
  have hB1 : √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ)) ≤ (C : ℝ) * m ^ 3 * √ε * P := by
    calc √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ))
        = (C : ℝ) * m ^ 3 * (√(Fintype.card G : ℝ) * √(ε * κ)) := by ring
      _ ≤ (C : ℝ) * m ^ 3 * (√ε * P) := mul_le_mul_of_nonneg_left hB1' hA0Impl
      _ = (C : ℝ) * m ^ 3 * √ε * P := by ring
  have : Nonempty ↥𝓔 := toNatInProof_18.to_subtype
  obtain ⟨E1Impl, -, -, hE1, -⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity (∀ α, ZMod (q α)) ∅
  obtain ⟨E2, -, -, hE2Impl, -⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity ((∀ α, ZMod (q α)) × (G → CoeffEvalCondition 𝓔 N)) ∅
  have hXRep_3 : toFunToLex 0 S = 0 := by
    simp [toFunToLex, Real.zero_rpow (show (3 : ℝ) / 4 ≠ 0 by norm_num)]
  have he0 : 0 ≤ e := by
    have := rpowNonneg_11 none E1Impl E1Impl hE1 hE1 0 le_rfl zero_le_one
      (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.valueEqZero_26 fun o h => h rfl).le
    rw [hXRep_3, dist_self, mul_zero, add_zero] at this
    exact this
  have hONonneg_2 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hCoeffConditionFam none E1Impl hE1
    exact dist_nonneg.trans hu
  have hValueNonneg : 0 ≤ δ' := by
    have := (hx none).2 (fun o => (E2 o).1) (fun o => (E2 o).2) hE2Impl
    have h0 : 0 ≤ δ' * P := by rw [hP]; exact dist_nonneg.trans this
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (lt_of_lt_of_le one_pos hP1)))
  have hUnfoldIdentity_13 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 := Real.rpow_nonneg hT0Impl _
  obtain ⟨hNNRealIdentity_2, frameInProof_8⟩ := valuePos_290 sc g i₀ hϖ invLeInv.1.2
  have hRpowNonneg_2 : 0 < ϖ := by exact_mod_cast hNNRealIdentity_2
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hz : ∀ i : Fin 3, FamilyOperations.distLeAdd (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (x (artinLSeriesFilter_2 i))) S (4 * max Λ 0) (4 * e) := by
    intro i
    refine FamilyOperations.hXValueNonneg (FamilyOperations.smulInProof _ (rpowNonneg_11 _)) ?_ ?_
    · have h4 := rpowNonnegLe (artinLSeriesFilter_2 i)
      have hc0 : (0 : ℝ) ≤ (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) := NNReal.coe_nonneg _
      calc ((padicIntDistinct (artinLSeriesFilter_2 i) : ℝ≥0) : ℝ) * Λ ≤ (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * max Λ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
        _ ≤ 4 * max Λ 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right (rpowNonnegLe _) he0
  have hPolynomialMembership := FamilyOperations.hXSub injectiveInProof_2 hptImpl (by norm_num) hRpowNonneg_2 Rx
    (z := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (x (artinLSeriesFilter_2 i))) hz
  have hM := FamilyOperations.smulInProof 3 hPolynomialMembership
  have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨hSmulLe, hInrEqLog⟩ : ∃ hSmulLe : ℝ, hSmulLe = ((Fintype.card (ArtinLSeriesCarrier_2 G κ m) * N₁ : ℕ) : ℝ) / N := ⟨_, rfl⟩
  have hRpowNonneg_3 : 0 ≤ hSmulLe := by rw [hInrEqLog]; positivity
  have hCardEqDivMulCancel : ((Fintype.card (ArtinLSeriesCarrier_2 G κ m) * N₁ : ℕ) : ℝ) ≤ hSmulLe * N := by rw [hInrEqLog]; exact (div_mul_cancel₀ _ inlInr.ne').ge
  have hByIdentity_627 : hSmulLe ≤ 2 / sc.T := by
    rw [hInrEqLog, div_le_div_iff₀ inlInr hLtOfLtOfLeIdentity]
    push_cast
    rw [hENNRealIdentity]
    have a1 : (κ : ℝ) * m ≤ ((κ : ℝ) * m) ^ C := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hLeMaxRightIdentity hm1) (by omega)
    have a2 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C by omega))
    have a3 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    have a4Impl : (N₁ : ℝ) * (κ * m) * sc.T ^ 2 ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
      calc (N₁ : ℝ) * (κ * m) * sc.T ^ 2 = N₁ * 1 * (κ * m) * sc.T ^ 2 := by ring
        _ ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by gcongr
    have ackBound_2 : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc (Fintype.card G : ℝ) * κ * (m + 1) * N₁ * sc.T ≤ sc.T * κ * (2 * m) * N₁ * sc.T := by gcongr
      _ = 2 * ((N₁ : ℝ) * (κ * m) * sc.T ^ 2) := by ring
      _ ≤ 2 * N := by linarith
  have hDivLeOneIdentity_9 : hSmulLe ≤ 1 := hByIdentity_627.trans (by rw [div_le_one hLtOfLtOfLeIdentity]; linarith)
  have hInrGt_2 := univLeCard_3 (N := N) (N₁ := N₁) 𝓔 q hCardEqDivMulCancel
  have hact : ∀ d : ArtinLSeriesCarrier_2 G κ m → ZMod N₁,
      Function.Bijective fun a : (∀ α, ZMod (q α)) => zMod_2 (q := fun _ => N₁) a d := by
    intro d
    have : (fun a : (∀ α, ZMod (q α)) => zMod_2 (q := fun _ => N₁) a d) =
        fun a => a + fun α => (((d α).val : ℕ) : ZMod (q α)) := by
      funext a α; rfl
    rw [this]; exact (Equiv.addRight _).bijective
  have h3 := FamilyOperations.actMemRange (hMap_295 := zMod_2 (q := fun _ => N₁)) h1 h2 hact hRpowNonneg_3 hDivLeOneIdentity_9
    (by convert hInrGt_2 using 4) hM
  have hMap_12 : 4 * max Λ 0 * toFunToLex hSmulLe S ≤ 8 * ResidueFamilyEstimates.oneInProof sc 7 := maxLePow_27 hT hRpowNonneg_3 hByIdentity_627 hS hΛ
  refine FamilyOperations.actInProof h3 ?_
  have hk0Impl : 0 ≤ toFunToLex hSmulLe S := Real.sqrt_nonneg _
  have f2 : √(Fintype.card G : ℝ) * ResidueFamilyEstimates.oneInProof sc 7 ≤ ResidueFamilyEstimates.oneInProof sc 7 * P :=
    (mul_le_mul_of_nonneg_right hB2 hUnfoldIdentity_13).trans_eq (mul_comm _ _)
  have f3Impl : e ≤ e * P := le_mul_of_one_le_right he0 hP1
  have f4 : ResidueFamilyEstimates.oneInProof sc 7 ≤ ResidueFamilyEstimates.oneInProof sc 7 * P := le_mul_of_one_le_right hUnfoldIdentity_13 hP1
  have hPolynomialIdentity_3 : 0 ≤ √ε := Real.sqrt_nonneg _
  have g1 : 0 ≤ (C₁ : ℝ) * ((C : ℝ) * m ^ 3 * √ε) * P := by positivity
  have g2 : 0 ≤ (C₁ : ℝ) * e * P := by positivity
  have continuousLinearMapInProof : 0 ≤ δ' * P := mul_nonneg hValueNonneg hP0
  have subgroupInProof_2 : 0 ≤ o * P := mul_nonneg hONonneg_2 hP0
  have decayLog : 0 ≤ (C : ℝ) * m ^ 3 * √ε * P := by positivity
  have liftExistsNatGe : 0 ≤ e * P := mul_nonneg he0 hP0
  have impLieMem : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 * P := mul_nonneg hUnfoldIdentity_13 hP0
  push_cast
  linarith only [hB1, f2, f3Impl, f4, frameInProof_8, hMap_12, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem]

end ArtinLSeries.CoefficientNets
