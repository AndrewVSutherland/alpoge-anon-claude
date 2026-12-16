module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.ZModSetoid
public import P.ResidueBoxProfiles.RationalPointProperty.ExistsNeZeroLog
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModEvalIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxProfiles.RationalPointProperty.OneLeSqrt
public import P.ResidueBoxProfiles.RampProfileBounds.ValuationSubring
public import P.ResidueBoxProfiles.RampProfileBounds.PowLeMul
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArtinLSeries.PowTwoNonnegLeSqrtTheory

def ElimNeZeroCondition_13 : Prop :=
  ∃ c : ℕ, ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {q q₁ q' q₁' elimInProof_9 : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] [NeZero q₁'] [NeZero elimInProof_9]
    {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ} {R₀ R' : ℕ}
    {Θ envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → Real.log q ≤ z → 1 ≤ z →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ → artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 →
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ →
    (elimInProof_9 : ℝ) * sc.T ^ 4 ≤ q' → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁' → (q₁' : ℝ) ≤ q →
    Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sideMatrix : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁' ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (sideMatrix x)) →
    ∀ ε : ℝ, Le zMod_2 (valuationSubringInProof_9 (β := β) s.y) (FamImpl.productSubmodules fun x => (sideMatrix x).toFamImpl) ε →
      Le zMod_2 (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (famBox_3 h elimInProof_9 R' (FamImpl.productSubmodules fun x => (sideMatrix x).toFamImpl))
        (ε + (C₀ * ResidueFamilyEstimates.oneInProof sc 8 + C₀ * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C₀ * realInProof_39 +
          C₀ * (artinLSeriesCutOutInWeight β r + 1) * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

set_option maxHeartbeats 800000 in
theorem setoidMembership : ElimNeZeroCondition_13 := by
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := existsNeZeroLog_12
  obtain ⟨IsDomainHenselianLocalRingCondition, hAddNonneg_6, extInProof_5⟩ := BoxOneLeSqrtTheory.oneLeSqrt_2
  refine ⟨max isAdicCompleteIdeal_2 2, 20 * IsDomainHenselianLocalRingCondition + 200, ?_⟩
  intro C hC w sc h η β r Φ _ _ q q₁ q' q₁' elimInProof_9 _ _ _ _ _ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z R₀ R'
    Θ envInProof US zc hN hT s hq hPowEqLeTrans_14 hCardLeR hz hz1Impl hR₀ hMulBound_38 hS₁ hD isLtInProof_6 hQMembership_3 realInProof_85 hLeTransIdentity_101 hSqImpl hLogEqBy_53 hAddEqBy_7 hAddEqBy_8 sideMatrix hSubfieldIdentity
    ε hε
  have env := isLtInProof_6.env
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  by_cases hM0Impl : Fintype.card (SubringOrderExponentTestData Φ β r) = 0
  · have hE : IsEmpty (SubringOrderExponentTestData Φ β r) := Fintype.card_eq_zero_iff.mp hM0Impl
    rw [hM0Impl, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    have hsub : ∀ {m : ℕ} (a b : BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => m), a = b := fun a b =>
      funext fun x => hE.elim x
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X modInProof => ?_⟩
    have hA' : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => hsub _ _
    rw [hA', dist_self]
    let E : (BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => q') × BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)) ≃
        (BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => q) × BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => q₁')) :=
      { toFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        invFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        left_inv := fun p => Prod.ext (hsub _ _) (hsub _ _)
        right_inv := fun p => Prod.ext (hsub _ _) (hsub _ _) }
    have hU := submoduleIndep modInProof E
    have h0 := hε.2 (fun o => (E (A o, X o)).1) (fun o => (E (A o, X o)).2) hU
    exact le_trans dist_nonneg h0
  have hM1 : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0Impl
  have hc2Impl : 2 ≤ max isAdicCompleteIdeal_2 2 := le_max_right _ _
  have filterInProof_54 := hN.hValuePos
  have hAddBound_15 : β ≤ 1 := by linarith [hN.hLe_12]
  have hValueNonneg_67 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ filterInProof_54]; linarith [hN.hLe_12]
    linarith [isLtInProof_6.hLe_21]
  have hPowEqPowLePowRight_17 : Θ ^ 2 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) hc2Impl) env.hPowBound_10
  have hPowEqMulNonneg : Θ ≤ Θ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hStarEqBy : 2 * Θ ≤ Θ ^ 2 := by
    have h1 : 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Θ ^ 2 = Θ * Θ := by ring
    linarith
  have intermediateFieldInProof_131 : sc.T ≤ h := le_trans (le_self_pow₀ coefficientNormInProof (by omega)) env.maxBound
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hAddNeZero : 2 * (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (artinLSeriesCutOutInWeight β r : ℝ) := by unfold artinLSeriesCutOutInWeight; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ filterInProof_54]
      have := mul_le_mul_of_nonneg_left hAddBound_15 (by linarith : (0 : ℝ) ≤ 60 * r)
      linarith
    linarith
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hρ]; linarith
  have realInProof_71 : (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r ≤ sc.T := by linarith [isLtInProof_6.realInProof_8]
  have hValueNonneg_55 : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) := Nat.cast_nonneg _
  have integerInProof_19 : artinLSeriesCutOutInWeight_3 h = 7 / 5 * h := rfl
  have hA0Impl : 0 < artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    rw [integerInProof_19]; have := hN.h_pos; positivity
  have ht := Real.coe_toNNReal (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) hA0Impl.le
  obtain ⟨t, htdef⟩ : ∃ t : ℝ≥0, t = Real.toNNReal (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) := ⟨_, rfl⟩
  rw [← htdef] at ht
  have tendstoFilter_6 : sc.T ≤ (t : ℝ) := by
    rw [ht, integerInProof_19]
    have h1 := mul_le_mul_of_nonneg_left algebraMapInProof_148 hN.h_pos.le
    have h2 : 0 ≤ h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := mul_nonneg hN.h_pos.le (by linarith)
    linarith
  have ht0Impl : (0 : ℝ) < (t : ℝ) := by linarith
  have hSubtypeDistinct_3 : 0 < t := by exact_mod_cast ht0Impl
  have hCastPosIdentity_2 : (0 : ℝ) < q' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q'))
  have hCastPosIdentity_9 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have realInProof_54 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith)) (one_le_pow₀ coefficientNormInProof)
    have h2 := mul_le_mul_of_nonneg_right h1 hCastPosIdentity_2.le
    linarith
  have hq3 : 3 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (elimInProof_9 : ℝ) * sc.T ^ 4 ≤ q₁' := by
    have ltTransPolynomialIdentityLt : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r ≤ 4 ^ artinLSeriesCutOutInWeight β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hPowEqPowLePowRight_46 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have hElimEqCastPos : (0 : ℝ) ≤ elimInProof_9 := Nat.cast_nonneg _
    calc 3 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (elimInProof_9 : ℝ) * sc.T ^ 4
        ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (elimInProof_9 : ℝ) * sc.T ^ 10 := by gcongr
      _ = 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * elimInProof_9 := by ring
      _ ≤ q₁' := realInProof_85
  have hLogLeS : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q' : ℝ)) ≤ Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) :=
    Real.log_le_log (by simp only [Finset.prod_const]; positivity)
      (by simp only [Finset.prod_const]; exact pow_le_pow_left₀ hCastPosIdentity_2.le realInProof_54 _)
  have differentiableOnEqExp := addLePow_92 hT hLogLeS hLogEqBy_53
  have logInProof_150 : Real.log q ≤ sc.T := by linarith [isLtInProof_6.mulLeDim]
  have hLogEqLeTrans_7 : Real.log q₁' ≤ sc.T := le_trans (Real.log_le_log hCastPosIdentity_9 hLeTransIdentity_101) logInProof_150
  have hMod := valuationSubringInProof_50 (β := β) isLtInProof_6.hValueNonneg_13 isLtInProof_6.eNonneg s.mod
  have hvImpl : ∀ i : Fin 3, ∀ u : ℤ, some (onePointZMod_3 i) = some u → |u| ≤ 2 := by
    intro i u hu
    cases Option.some.inj hu
    fin_cases i <;> simp [onePointZMod_3]
  have hZModEqValuationSubring : ∀ i : Fin 3, Le zMod_2 (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) s.y))
      (setoidInProof (β := β) (some (onePointZMod_3 i)) elimInProof_9 (FamImpl.productSubmodules fun x => (sideMatrix x).toFamImpl))
      (ε + ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * e + ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S +
        ResidueFamilyEstimates.oneInProof sc 5) := fun i =>
    zModSetoid hT hN.hOneLeR realInProof_71 _ _ hε hMod hSqImpl hQMembership_3 hq3 differentiableOnEqExp env.hCardLePow _ (hvImpl i)
  have hEnv_5 : IsDomainHenselianLocalRingCondition ≤ C := by linarith
  have hONonneg_2 := isLtInProof_6.hONonneg
  have hMulNonnegIdentity : (0 : ℝ) ≤ S₁ := by linarith [hCardLeR.hPowBound_6]
  have hLogEqMulLeMulOfNonnegRight := mulBoundInProof_254 hAddNonneg_6 hEnv_5 (by linarith) (by linarith) hMulNonnegIdentity hS₁
  have hy0 : 0 ≤ C * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + 1) := by
    have : 0 ≤ C := by linarith
    positivity
  have hPowBound_89 : artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) *
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
        ((artinLSeriesCutOutInWeight β r : ℝ) + 1) + C * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + 1)) + 2 ≤ R₀ := hR₀
  have hCastNonnegIdentity_34 := mulBoundInProof_214 hAddNonneg_6 hEnv_5 hA0Impl (by linarith) hy0 (Nat.cast_nonneg R₀) hPowBound_89
  rw [← ht] at hCastNonnegIdentity_34
  have hLtOfLtOfLeIdentity_21 : 0 ≤ realInProof_39 := le_trans (by have := hCardLeR.hPowBound_6; positivity) hCardLeR.hLe_9
  have hSqrtIdentity_37 : 0 ≤ IsDomainHenselianLocalRingCondition * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + realInProof_39)) := by positivity
  have hRpowNonnegIdentity_9 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
  have rationalPoint_11 : ∀ i : Fin 3, CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) s.y))
      ((R₀ : ℝ) / (t : ℝ)) (IsDomainHenselianLocalRingCondition * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + realInProof_39)) + ResidueFamilyEstimates.oneInProof sc 6) := fun i =>
    coeffCondition_35 (extInProof_5 hN s.rat hONonneg_2 hCardLeR hz hz1Impl hLogEqMulLeMulOfNonnegRight hD hCastNonnegIdentity_34 i) (le_add_of_nonneg_right hRpowNonnegIdentity_9)
  have hG2Impl : sc.G ^ 2 ≤ (R' : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ ht0Impl, ht]
    have h1 : sc.G ^ 2 * (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) = artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * sc.G ^ 2 := by ring
    linarith
  have hyR : ∀ i : Fin 3, CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) elimInProof_9 (FamImpl.productSubmodules fun x => (sideMatrix x).toFamImpl))
      ((R' : ℝ) / (t : ℝ)) (IsDomainHenselianLocalRingCondition * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + realInProof_39)) + ResidueFamilyEstimates.oneInProof sc 6) := fun i =>
    coeffCondition_35 (MeasureTheoryMonoTheory.coeffCondition_4 (hA hN (isLtInProof_6.mono (le_max_left _ _)) hLogEqLeTrans_7 sideMatrix hSubfieldIdentity i) hG2Impl)
      (le_add_of_nonneg_left hSqrtIdentity_37)
  have hPolynomialMembership := FamilyOperations.actInProof_7 injectiveInProof_13 gcdCondition (by norm_num) hSubtypeDistinct_3 hZModEqValuationSubring rationalPoint_11 hyR
  have hcard : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    simp [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hΦ : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by
    have h0 : Fintype.card (Φ × Fin (r + 1)) ≠ 0 := by
      intro h0
      have : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = 0 := by rw [hcard, h0]; simp
      exact hM0Impl (by exact_mod_cast this)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hMLeR_2 : Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hΦ (by linarith : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1)
    linarith
  have hLe_93 : ∀ k, k ≤ 8 → ResidueFamilyEstimates.oneInProof sc k ≤ ResidueFamilyEstimates.oneInProof sc 8 := by
    intro k hk
    unfold ResidueFamilyEstimates.oneInProof
    apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
    have : ((1 : ℝ) / 3) ^ 8 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have hExpIdentity_15 : 1 / (t : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 8 := by
    have h1 := powLeMul_22 hT (le_refl (1 : ℝ)) (Real.one_le_rpow coefficientNormInProof (by norm_num)) tendstoFilter_6
    have h2 : 0 ≤ ZeroFreeHalfPlane.toFunToLex (1 * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
    linarith
  have hfin := fullConditionLeAdd (ε := ε) (κ := ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S) (r₁ := (artinLSeriesCutOutInWeight β r : ℝ) + 1)
    (sq := Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1)) (m := Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) (o := o) (realInProof_39 := realInProof_39)
    (t := (t : ℝ)) hAddNonneg_6 isLtInProof_6.eNonneg isLtInProof_6.hValueNonneg_13
    (Real.sqrt_nonneg _) (hLe_93 5 (by norm_num)) (hLe_93 6 (by norm_num)) hExpIdentity_15
    (Real.rpow_nonneg hT0Impl.le _) (by linarith) (Real.sqrt_nonneg _) hONonneg_2 hLtOfLtOfLeIdentity_21 hm1 hMLeR_2
  subst htdef
  unfold famBox_3
  exact FamilyOperations.actInProof hPolynomialMembership hfin

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3
