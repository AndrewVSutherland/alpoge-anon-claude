module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroUnpairPair
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixGt
public import P.ResidueBoxFamilies.FamilyOperations.ActAct
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.FamilyOperations.ArtinLSeriesComapSubmodule
public import P.BoxTileEstimates.SaturatedSystems.PowLeExp
public import P.ResidueBoxFamilies.FamilyOperations.LogBound
public import P.BoxTileEstimates.TiledBoxFamilies.EtaleCoordinatesBound
public import P.ResidueBoxFamilies.CoefficientNets.RangeBound3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem existsLogExp_4 (hTS : CoefficientNets.ArtinLSeriesCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ (q q' N₁ R : ℕ) [NeZero q] [NeZero q'] [NeZero N₁],
      Θ ^ ((c : ℝ) * Θ) ≤ N₁ → (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q' → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q ^ c ≤ sc.T → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ →
      (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 3 →
    ∀ (J : w.AtTopMeasureCondition sc q (rangeIndicator_2 g f))
      (IsWeightedHomogeneousSingleCondition_2 : ∀ α : Unit × Fin (m + 1),
        w.AtTopMeasureCondition sc N₁ (CoefficientNets.icoIndicator_3 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Le zMod_2 (famZMod_6 m k J q' ϖ R)
        (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal ((5 * r - k : ℕ) : ℝ≥0))
          (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (IsWeightedHomogeneousSingleCondition_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl))) (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hE⟩ := CoefficientNets.existsNeZeroUnpairPair hTS
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C₀, etaleCoordinates, subalgebraMatrixOfReal, hE⟩ := hE ce hce
  let C : ℕ := 2 * (A + C₀ + etaleCoordinates + 10)
  let c : ℕ := 10 ^ 5 * (A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10) ^ 2
  refine ⟨C, c, ?_⟩
  intro w sc g invLeInv hStepIdentity_2 hExpLeMul_5 hByIdentity hPowEqPowLePowRight he Θ r m k hm hcellInProof_5 hrn realInProof_61 hΘ hPowBound_3 logInProof_151 logInProof_149 hη ϖ i₀ hi₀ hLeTransIdentity_34 hϖ f hfnImpl hf
    q q' N₁ R _ _ _ hN₁ hq' hq logInProof_150 hPowEqBy_51 hqInProof_2 hR isOfFinAddOrderInProof_5 J IsWeightedHomogeneousSingleCondition_2
  let ε : ℝ := Θ ^ (-(C : ℝ))
  let κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊
  let carrierInProof : ℝ := max (Real.log q) (Θ ^ (2 * C + 2 + etaleCoordinates))
  let ρ : SpecAlgebraicClosureCarrier → ℕ := fun v => match v with
    | none => k
    | some _ => 0
  have hρ : ∀ v, ((ρ v : ℕ) : ℝ≥0) = artinLSeriesFull k v := by
    intro v; cases v <;> simp [ρ, artinLSeriesFull]
  let kl : ℕ := ⌈(C : ℝ) * Real.log Θ / g.η⌉₊
  let hMap : ℕ := ⌈Real.log 2 / g.η⌉₊
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hByIdentity.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hX1 : 1 ≤ A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10 := by omega
  have hcXImpl : 10 ^ 5 * (A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10) ≤ c := by
    show _ ≤ 10 ^ 5 * (A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10) ^ 2
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have hcsq : c = 10 ^ 5 * (A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10) ^ 2 := rfl
  have ecInProof_2 : ∀ a b : ℕ, a ≤ 10 ^ 4 * (A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10) → b ≤ A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10 → a * b ≤ c := by
    intro a b ha hb
    calc a * b ≤ (10 ^ 4 * (A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10)) * (A + C₀ + C + etaleCoordinates + subalgebraMatrixOfReal + 10) := Nat.mul_le_mul ha hb
      _ ≤ c := by
        rw [hcsq, sq, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hEtaleCoordinatesIdentity_2 : (2 * C + 2 + etaleCoordinates) * subalgebraMatrixOfReal ≤ c := ecInProof_2 _ _ (by omega) (by omega)
  have hEtaleCoordinatesEqBy : (4 * C + 6) * etaleCoordinates + 2 * C + 2 * subalgebraMatrixOfReal ≤ c := by
    have e1 : (4 * C + 6) * etaleCoordinates ≤ (6 * C + 2 * subalgebraMatrixOfReal + 6) * etaleCoordinates := Nat.mul_le_mul_right _ (by omega)
    have e2 : (6 * C + 2 * subalgebraMatrixOfReal + 6) * (etaleCoordinates + 1) = (6 * C + 2 * subalgebraMatrixOfReal + 6) * etaleCoordinates + (6 * C + 2 * subalgebraMatrixOfReal + 6) := by ring
    have e3Impl := ecInProof_2 (6 * C + 2 * subalgebraMatrixOfReal + 6) (etaleCoordinates + 1) (by omega) (by omega)
    omega
  have hcl1 : 3 ^ 8 * (A + C₀ + 10) ≤ c := by omega
  have hcl2 : 1000 * (2 * C + 2) ≤ c := by omega
  have hHcell_2 : subalgebraMatrixOfReal ≤ c := by omega
  have hHcell : 2000 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hPowLeT : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg hFrameIdentity_4.le c) hPowBound_3 (inv_nonneg.mpr hc0.le)
    rwa [Real.pow_rpow_inv_natCast hFrameIdentity_4.le (by omega : c ≠ 0)] at h
  have hPowEqHc_2 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    intro a ha
    have h1 : Θ ^ a ≤ (sc.T ^ ((c : ℝ)⁻¹)) ^ a := pow_le_pow_left₀ hFrameIdentity_4.le hPowLeT a
    rw [← Real.rpow_natCast (sc.T ^ _) a, ← Real.rpow_mul hT0Impl.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof ?_)
    rw [inv_mul_le_iff₀ hc0]
    have : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast ha
    push_cast at this; linarith
  have hPowIdentity_43 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b h => pow_le_pow_right₀ hOneStrictBound_2 h
  have hMulEqMulInvCancel : ε⁻¹ = Θ ^ C := by
    simp only [ε]; rw [Real.rpow_neg hFrameIdentity_4.le, inv_inv, Real.rpow_natCast]
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hFrameIdentity_4 _
  have hSubMemPow : ε ≤ 1 / 10 := by
    have h1 : (1 : ℝ) ≤ Θ ^ C := one_le_pow₀ hOneStrictBound_2
    have h2 : (100 : ℝ) ≤ Θ ^ C := le_trans hΘ (by simpa using hPowIdentity_43 1 C (by omega))
    have : ε = (Θ ^ C)⁻¹ := by rw [← hMulEqMulInvCancel, inv_inv]
    rw [this]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hOneStrictBound_3 : 1 ≤ κ := by
    have : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have hLogFactorial : (κ : ℝ) ≤ 2 * Θ ^ (2 * C) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε⁻¹ ^ 2 by positivity)
    have h2 : ε⁻¹ ^ 2 = Θ ^ (2 * C) := by rw [hMulEqMulInvCancel, ← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ hOneStrictBound_2
    simp only [κ]; rw [h2] at h1 ⊢; linarith
  have hMaxEqLeMaxLeft_5 : Θ ^ (2 * C + 2 + etaleCoordinates) ≤ carrierInProof := le_max_right _ _
  have hPowIdentity_566 : ∀ a : ℕ, a ≤ 2 * C + 2 + etaleCoordinates → Θ ^ a ≤ carrierInProof := fun a h => (hPowIdentity_43 a _ h).trans hMaxEqLeMaxLeft_5
  have hCarrierIdentity_6 : Θ ≤ carrierInProof := by simpa using hPowIdentity_566 1 (by omega)
  have hMLeR_2 : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
  have hmn : m ≤ sc.n := by omega
  have hCarrierIdentity_5 : (m : ℝ) ≤ carrierInProof := by linarith
  have hCardEqAdd_2 : (Fintype.card (CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m) : ℝ) = κ * (m + 1) := by
    simp [CoefficientNets.ArtinLSeriesCarrier_2]
  have hRangeEqBy_3 : (κ : ℝ) * (m + 1) ≤ Θ ^ (2 * C + 2) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
    have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    calc (κ : ℝ) * (m + 1) ≤ (2 * Θ ^ (2 * C)) * (2 * Θ) := by gcongr
      _ = 4 * Θ * Θ ^ (2 * C) := by ring
      _ ≤ Θ * Θ * Θ ^ (2 * C) := by gcongr; linarith
      _ = Θ ^ (2 * C + 2) := by ring
  have hCarrierEqBy : (κ : ℝ) ≤ carrierInProof := by
    have : (κ : ℝ) ≤ κ * (m + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith [hPowIdentity_566 (2 * C + 2) (by omega)]
  have hCardEqBy_129 : (Fintype.card (CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m) : ℝ) ≤ carrierInProof := by
    rw [hCardEqAdd_2]; linarith [hPowIdentity_566 (2 * C + 2) (by omega)]
  have hCarrierIdentity_2 : ε⁻¹ ≤ carrierInProof := by rw [hMulEqMulInvCancel]; exact hPowIdentity_566 C (by omega)
  have hLogIdentity_350 : sc.n * Real.log sc.Y ≤ carrierInProof := by linarith
  have hCarrierIdentity_4 : 100 ≤ carrierInProof := by linarith
  have hEtaleCoordinatesEqBy_3 : (etaleCoordinates : ℝ) ≤ carrierInProof := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) etaleCoordinates
    have h2 : (etaleCoordinates : ℝ) ≤ 1 + etaleCoordinates * (Θ - 1) := by
      have h0 : (0 : ℝ) ≤ etaleCoordinates := Nat.cast_nonneg _
      have h4 : (etaleCoordinates : ℝ) * 1 ≤ etaleCoordinates * (Θ - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have h3 : (1 + (Θ - 1)) ^ etaleCoordinates = Θ ^ etaleCoordinates := by ring_nf
    linarith [hPowIdentity_566 etaleCoordinates (by omega)]
  have hKlEqLog_2 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊ := by
    rw [hMulEqMulInvCancel, Real.log_pow]
  have hGT : (Fintype.card Unit : ℝ) ≤ sc.T := by simpa using coefficientNormInProof
  have hCarrierEqBy_3 : ∀ v, (ρ v : ℝ) ≤ carrierInProof := by
    intro v; cases v
    · show (k : ℝ) ≤ carrierInProof
      have : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      linarith
    · show ((0 : ℕ) : ℝ) ≤ carrierInProof
      simp; linarith
  have hMBound_6 : (m : ℝ) ≤ Θ := by linarith
  obtain ⟨realInProof_54, hQ, differentiableOnEqExp, hLogIdentity_194, hHcell_10, hTDistinct_2⟩ :=
    PowRpowInvNatCastOneLeRpowTheory.logBound_341 hByIdentity hHcell hOneStrictBound_2 (show m ≤ r by omega) hq' hq logInProof_150
  obtain ⟨hHcell_8, hHcell_9, hHcell_7⟩ := InvLeInvPowLePowOfLeOneTheory.tInProof_2 hHcell_2 invLeInv hByIdentity hStepIdentity_2 hExpLeMul_5 hPowEqPowLePowRight
  obtain ⟨hLe_57, realInProof_86⟩ := InvLeInvPowLePowOfLeOneTheory.powBoundExpLe invLeInv hByIdentity hϖ hR isOfFinAddOrderInProof_5
  have hTe := InvLeInvPowLePowOfLeOneTheory.powLeExp_16 invLeInv hByIdentity logInProof_149
  obtain ⟨hHq_13, hHq_5⟩ := RpowDefOfPosDivInvEqMulTheory.etaleCoordinatesBound (κ := κ) hEtaleCoordinatesEqBy hΘ rfl hMBound_6 hLogFactorial hTe hN₁ hq'
  have hCarrierEqBy_2 : carrierInProof ^ subalgebraMatrixOfReal ≤ sc.T := by
    simp only [carrierInProof]
    rcases max_choice (Real.log q) (Θ ^ (2 * C + 2 + etaleCoordinates)) with h | h <;> rw [h]
    · exact hTDistinct_2 subalgebraMatrixOfReal hHcell_2
    · rw [← pow_mul]; exact (hPowIdentity_43 _ c hEtaleCoordinatesIdentity_2).trans hPowBound_3
  have hPowEqBy_496 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (m : ℝ) + k = r := by exact_mod_cast hcellInProof_5
    have h2 : Θ + 4 ≤ Θ ^ 2 := by
      have h4 : Θ * 100 ≤ Θ * Θ := mul_le_mul_of_nonneg_left hΘ hFrameIdentity_4.le
      rw [sq]; linarith
    have h3 := hPowEqHc_2 2 (by omega)
    linarith
  have hnm : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) = κ * (m + 1) := by simp
    rw [h1]; exact hRangeEqBy_3.trans (hPowEqHc_2 _ hcl2)
  have hLogEqLeMaxLeft_2 : Real.log q ≤ carrierInProof := le_max_left _ _
  have hR₁ : Fintype.card (Unit × Fin κ) * R ≤ κ * R := by simp
  haveI : Nonempty (Unit × Fin κ) := ⟨((), ⟨0, hOneStrictBound_3⟩)⟩
  have hcell : ∀ α : CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m, ∃ z : NeZeroFamZModCellData w sc N₁ (CoefficientNets.icoIndicator_3 g i₀ kl hMap (α.1.2, α.2)),
      z.toFamImpl = (IsWeightedHomogeneousSingleCondition_2 ((), α.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl ∧ ResidueFamilyEstimates.NeZeroSubmoduleZModData z := fun α =>
    ResidueFamilyEstimates.existsOneDivInvAnti hByIdentity hLogIdentity_194 (IsWeightedHomogeneousSingleCondition_2 ((), α.2))
  choose ζ hζ using hcell
  have expIdentityBound := FullImpl.matrixGt_22 (w := w) hByIdentity (Φ := Unit × Fin κ) (m := m) (k := k) (q := q) (q' := q')
    (a := fun _ => rangeIndicator_2 g f) (fun _ => J.of_applyInProof) (fun _ => J.le_one) (fun _ => J) hPowEqBy_496 hnm hQ differentiableOnEqExp hPowEqBy_51 hLe_57 realInProof_86
    (R' := R) (R₁ := κ * R) hR hR₁
  let Y : SpecAlgebraicClosureCarrier → FamImpl w (CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m → ZMod q) := fun v =>
    ShiftedCoefficientFamilies.famZMod (Q := fun _ : CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m => q) (artinLSeriesFull k v) fun _ => J
  have hCoeffConditionFam : ∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m => q') (artinLSeriesFilter_2 i) (ρ (artinLSeriesFilter_2 i) : ℝ≥0) (Y (artinLSeriesFilter_2 i))))
      ((κ * R : ℕ) / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := by
    intro i
    rw [hρ]
    refine expIdentityBound.2 (artinLSeriesFilter_2 i) ?_
    intro u hu
    fin_cases i <;> simp [artinLSeriesFilter_2] at hu <;> subst hu <;> norm_num
  have hcoeffInProof_3 := hE w sc g invLeInv hHcell_8 hHcell_9 hHcell_7 he hByIdentity ε carrierInProof m κ hε0 hSubMemPow hη rfl hm hmn hCarrierIdentity_5 hCarrierEqBy hCarrierIdentity_2
    hLogIdentity_350 hCarrierIdentity_4 hEtaleCoordinatesEqBy_3 hCarrierEqBy_2 ϖ i₀ kl hMap hi₀ hLeTransIdentity_34 hϖ rfl hKlEqLog_2 Unit q q' Y ρ hGT hCarrierEqBy_3 realInProof_54 hLogEqLeMaxLeft_2 hCardEqBy_129
    (κ * R) (ResidueFamilyEstimates.oneInProof sc 5) hCoeffConditionFam N₁ hHq_5 hHq_13 ζ (fun α => (hζ α).2)
  have hpc : (5 * m : ℝ≥0) + CoefficientNets.sumInProof_4 (artinLSeriesFull k) = ((5 * r - k : ℕ) : ℝ≥0) := by
    have h5 : 5 * r - k = 5 * m + 4 * k := by omega
    rw [h5]
    simp [CoefficientNets.sumInProof_4, Fin.sum_univ_three, artinLSeriesFilter_2, padicIntDistinct, artinLSeriesFull]
  have hζ1 : ∀ α, (ζ α).toFamImpl = (IsWeightedHomogeneousSingleCondition_2 ((), α.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl := fun α => (hζ α).1
  simp only [hρ, hζ1] at hcoeffInProof_3
  have h1 := FamilyOperations.actInProof_3 hcoeffInProof_3 expIdentityBound.1
  rw [hpc] at h1
  have h2 := SumUniqueHITheory.artinLSeriesComapSubmodule (famZMod_6 m k J q' ϖ R) (fun β => (IsWeightedHomogeneousSingleCondition_2 β).toNeZeroSubmoduleZModDigitsData.toFamImpl) _ _ h1
  have h3 := FullImpl.actInProof_19 zMod_2 _ _ hOneStrictBound_3 h2
  refine FamilyOperations.actInProof h3 ?_
  exact RpowLeRpowOfNonposSqrtLeLeftTheory.rangeBound_5 (C := C) rfl hcl1 hΘ hPowBound_3 rfl hMBound_6 hOneStrictBound_3

end ArtinLSeries.FullImpl.SysMeasurableSumTheory

end
