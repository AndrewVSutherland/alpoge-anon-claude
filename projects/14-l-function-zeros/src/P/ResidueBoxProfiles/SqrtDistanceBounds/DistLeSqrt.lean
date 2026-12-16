module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModEvalIdentity
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ArtinLSeries3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.FamilyOperations ArtinLSeries.CutOutInWeightImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem sumBound_32 {ι : Type} [Fintype ι] (E : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i, E i ω) ≤ ∑ i, eventProbability (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold eventProbability
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem addGt_25 {Δ : Type} [Fintype Δ] {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {A : MixedSampleSpace → ∀ α, ZMod (q α)} {V : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, V o))
    (g : Δ → ∀ α, ZMod (q α)) : IsUniformLocal fun o => A o + g (V o) := by
  let e : (∀ α, ZMod (q α)) × Δ ≃ (∀ α, ZMod (q α)) × Δ :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : IsUniformLocal fun o => (A o + g (V o), V o) := IsUniformLocal.comp h (ResidueGeometry.uniqueApplySymmApply e)
  exact ((indepIff (E := fun o => A o + g (V o)) (E' := V)).1 h2).1

theorem powBoundInProof_1078 (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (8 / 1000 : ℝ) := by
    have h10Impl : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) ≤ sc.T ^ (8 / 1000 : ℝ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by norm_num)
    have : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) = 10 ^ (40 : ℝ) := by norm_num
    rw [this] at h10Impl
    have hOrderBound : (2 : ℝ) ≤ 10 ^ (40 : ℝ) := by
      have : (10 : ℝ) ^ (40 : ℝ) = 10 ^ (40 : ℕ) := by norm_cast
      rw [this]; norm_num
    linarith
  have e1 : sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) = 2 * sc.T ^ (2 / 1000 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hT0Impl]; norm_num
  have e2 : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (8 / 1000 : ℝ) * sc.T ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hT0Impl.le _)

theorem distLeSqrt_10 (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hr : 1 ≤ r)
    (realInProof_71 : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hM : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : SubringOrderExponentTestData Φ β r → ℕ → ℝ → ℝ≥0} {realInProof_114 Q₃ Q₂ Q q₁ elimInProof_9 : ℕ} [NeZero realInProof_114] [NeZero Q₃] [NeZero Q₂] [NeZero Q]
    [NeZero q₁] [NeZero elimInProof_9]
    (J₂ : ∀ x, w.AtTopMeasureCondition sc realInProof_114 (a x)) (submoduleMvPolynomial : ∀ x, w.AtTopMeasureCondition sc Q₃ (a x))
    (ζ : ∀ x, NeZeroFamZModCellData w sc q₁ (a x)) (hζ : ∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x))
    (h23 : (realInProof_114 : ℝ) * sc.T ^ 10 ≤ Q₃) (hLogLePow_24 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h12 : (q₁ : ℝ) * sc.T ^ 10 ≤ realInProof_114) (hLogLePow_25 : Real.log realInProof_114 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLogLePow_20 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQMembership_3 : 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁) (hQ₂ : (Q : ℝ) * sc.T ^ 4 ≤ Q₂)
    (elimInProof_174 : (elimInProof_9 : ℝ) ≤ Q) (hqQ : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * elimInProof_9 ≤ Q) (v : Fin 3)
    (A : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)
    (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) (hU : IsUniformLocal fun o => (A o, (B' o, Z o))) :
    dist ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A ⊞₂
        ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B'))
      ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
          (fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o))) ⊞₂
        ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) ≤
      2 * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) +
        8 * toFunToLex (sc.T ^ (-3 : ℝ)) ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * Real.log realInProof_114) +
        2 * ResidueFamilyEstimates.oneInProof sc 5 / (artinLSeriesCutOutInWeight_2 β r : ℝ) +
        2 * toFunToLex ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * elimInProof_9 / Q)
          ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * Real.log realInProof_114) := by
  classical
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  set ρ : ℝ≥0 := (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) with hMaxSqrtEqMax
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have submoduleZMod_127 : ∀ x, Le (ResidueFamilyEstimates.zMod_29 realInProof_114 q₁) (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl (ζ x).toFamImpl (ResidueFamilyEstimates.oneInProof sc 1) := fun x =>
    ResidueFamilyEstimates.zMod_52 (fun _ _ => le_rfl) (J₂ x) (J₂ x) h23 hLogLePow_24 (submoduleMvPolynomial x) (hζ x) h12 hLogLePow_25 hscImpl
  have hpi := actGt_2 (act := fun _ => ResidueFamilyEstimates.zMod_29 realInProof_114 q₁) submoduleZMod_127
  have he1 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg (by linarith) _
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _x : SubringOrderExponentTestData Φ β r, ResidueFamilyEstimates.oneInProof sc 1 ^ 2) = ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he1, mul_comm]
  rw [hsq] at hpi
  have hbase : Le zMod_2 (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)
      (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M) := hpi
  set S : ℝ := M * Real.log realInProof_114 with hSdef
  have hS : ∑ _x : SubringOrderExponentTestData Φ β r, Real.log (realInProof_114 : ℝ) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmodImpl := smulInProof ρ (ResidueFamilyEstimates.famGtCard hscImpl hM (fun _ => hLogLePow_25) J₂ hS)
  have hActSmulIdentity_2 := actSmul hbase ρ
  have hLogBound_86 : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (realInProof_114 : ℝ)) ≤ S := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
  have hvImpl : ∀ u : ℤ, some (onePointZMod_3 v) = some u → |u| ≤ 2 := by
    intro u hu
    rw [Option.some_inj] at hu
    subst hu
    fin_cases v <;> simp [onePointZMod_3]
  have hTr : (artinLSeriesCutOutInWeight β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have h1 : (artinLSeriesCutOutInWeight β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = artinLSeriesCutOutInWeight_2 β r := by
      push_cast [artinLSeriesCutOutInWeight_2]; ring
    rw [h1]
    exact realInProof_71.trans (Real.rpow_le_self_of_one_le coefficientNormInProof (by norm_num))
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hExpBound_10 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hElimEqCastPos : (0 : ℝ) ≤ elimInProof_9 := Nat.cast_nonneg _
  have hAevalDistinct_6 : ∀ _α : SubringOrderExponentTestData Φ β r, (elimInProof_9 : ℝ) * sc.T ^ 4 ≤ Q₂ := fun _ =>
    (mul_le_mul_of_nonneg_right elimInProof_174 (by positivity)).trans hQ₂
  have hq'' : ∀ _α _β : SubringOrderExponentTestData Φ β r, 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (elimInProof_9 : ℝ) * sc.T ^ 4 ≤ q₁ := by
    intro _ _
    refine le_trans ?_ hQMembership_3
    have ltTransPolynomialIdentityLt : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r ≤ 4 ^ artinLSeriesCutOutInWeight β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r + 1 := by positivity
    calc 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (elimInProof_9 : ℝ) * sc.T ^ 4
        = 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (sc.T ^ 4 * elimInProof_9) := by ring
      _ ≤ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (sc.T ^ 10 * elimInProof_9) := by
          gcongr
      _ = 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 := by ring
  have hM0Impl : 0 ≤ M := Nat.cast_nonneg _
  have hLogBound_82 : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (Q₂ : ℝ)) + Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (realInProof_114 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ]
    have hl : Real.log Q₂ + Real.log realInProof_114 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℕ) : ℝ) * Real.log Q₂ + ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℕ) : ℝ) * Real.log realInProof_114
        = M * (Real.log Q₂ + Real.log realInProof_114) := by rw [hMdefImpl]; ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) := by
          have hAlgebraMapNeZero : 0 ≤ Real.log Q₂ + Real.log realInProof_114 := by
            have a1 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have a2 : (1 : ℝ) ≤ realInProof_114 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have := Real.log_nonneg a1; have := Real.log_nonneg a2; linarith
          exact mul_le_mul hM hl hAlgebraMapNeZero hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := powBoundInProof_1078 hscImpl
  have hMap_3 := ShiftedCoefficientFamilies.zModEvalIdentity (Q' := fun _ => Q₂) (q' := fun _ => elimInProof_9) hscImpl (some (onePointZMod_3 v)) hvImpl
    (2 * r : ℝ≥0) hTr _ _ hActSmulIdentity_2 hmodImpl hLogBound_86 hAevalDistinct_6 hq'' hLogBound_82 hM
  have hd1Impl := actSmul hMap_3 (ρ⁻¹)
  have hLeTransIdentity_31 : (Q : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hcoordEach_2) hQ₂
  have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)) hLeTransIdentity_31).trans hLogLePow_20
  have hBox_13 : ∀ (γ : BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (α : SubringOrderExponentTestData Φ β r),
      (|ShiftedCoefficientFamilies.lift γ α| : ℝ) * sc.T ^ 4 ≤ ((fun _ => Q₂) α : ℕ) := by
    intro γ α
    have hv0Impl : (|ShiftedCoefficientFamilies.lift γ α| : ℝ) ≤ Q := by
      simp only [ShiftedCoefficientFamilies.lift, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (γ α)).le
    exact (mul_le_mul_of_nonneg_right hv0Impl (by positivity)).trans hQ₂
  have hq2Impl : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (realInProof_114 : ℝ)) + Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (Q₂ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by linarith [hLogBound_82]
  have hΓ : Real.log (Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hc : Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) = Q ^ Fintype.card (SubringOrderExponentTestData Φ β r) := by
      simp [BoxShearEstimates.Box, Fintype.card_pi, ZMod.card]
    rw [hc]
    push_cast
    rw [Real.log_pow]
    have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℕ) : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hM (by linarith) h0 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := powBoundInProof_1078 hscImpl
  have hE2Impl := ShiftedCoefficientFamilies.zModGt_26 (q' := fun _ => Q₂) hscImpl (some (onePointZMod_3 v)) (2 * r : ℝ≥0) hTr
    (FamImpl.smul ρ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (fun γ => ShiftedCoefficientFamilies.lift γ) hBox_13 hq2Impl hΓ hM
  have hd2Impl := actSmul hE2Impl (ρ⁻¹)
  set x₂ := setoidInProof (β := β) (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl) with hx₂
  set sigInProof := setoidInProof (β := β) (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl) with hxo
  set pa : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) :=
    FamImpl.smul ρ⁻¹ (ShiftedCoefficientFamilies.famInProof_14 ((artinLSeriesCutOutInWeight β r : ℝ≥0) + (2 * r : ℝ≥0)) fun γ => ShiftedCoefficientFamilies.lift γ) with hpa
  have hFinrankEqFinrankPos : Le zMod_2 x₂ sigInProof _ := hd1Impl
  have hAevalNeRightNeZeroOfMul : Le (fun Z γ => ShiftedCoefficientFamilies.zMod_23 Z (ShiftedCoefficientFamilies.lift γ)) x₂ pa _ := hd2Impl
  have hc1 := actInProof_6
    (actGt hFinrankEqFinrankPos (toFunInvFunMap (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)))
    (comapSubmodule Prod.fst (toFunInvFunMap_2 (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)) pa)
  have valuationAlgebraMap_5 : CondSuccCondition (add (comapSubmodule Prod.fst (toFunInvFunMap_2 (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)) pa)
      (comapSubmodule Prod.snd (toFunInvFunMap (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)) sigInProof))
      (add (comapSubmodule Prod.snd (toFunInvFunMap (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)) sigInProof)
      (comapSubmodule Prod.fst (toFunInvFunMap_2 (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)) pa)) 0 := by
    intro X _
    show dist (_ ⊞₂ _) (_ ⊞₂ _) ≤ 0
    rw [boxMidIdentityEq, dist_self]
  have hc2Impl := actInProof_2 (actInProof_6
    (actGt hAevalNeRightNeZeroOfMul (toFunInvFunMap_2 (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)))
    (comapSubmodule Prod.snd (toFunInvFunMap (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)) sigInProof)) valuationAlgebraMap_5
  have hcomp := actGt_4 hc1 hc2Impl
  have logHeightLeFinrank := hcomp.2 A (fun o => (B' o, Z o)) hU
  have hlift : entropyFiltration w.A.toGaussianGeometry (fun o => ShiftedCoefficientFamilies.lift (B' o)) = entropyFiltration w.A.toGaussianGeometry B' := by
    refine leAntisymmSetoidBoundEq (fun ω ω' h => by simp only [h]) (fun ω ω' h => ?_)
    funext α
    have h1 := congrFun h α
    simp only [ShiftedCoefficientFamilies.lift, Nat.cast_inj] at h1
    exact ZMod.val_injective _ h1
  have kInProof : (ρ : ℝ≥0) ≠ 0 := by
    rw [hMaxSqrtEqMax]; unfold artinLSeriesCutOutInWeight_2; positivity
  have hptImpl : (add (comapSubmodule Prod.snd (toFunInvFunMap (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)) sigInProof)
      (comapSubmodule Prod.fst (toFunInvFunMap_2 (Φ := BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)) pa)).Y
        (fun o => (B' o, Z o)) = sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B' := by
    show sigInProof.Y (fun o => Z o) ⊞₂ pa.Y (fun o => B' o) = _
    congr 1
    show ρ⁻¹ • (((artinLSeriesCutOutInWeight β r : ℝ≥0) + (2 * r : ℝ≥0)) • entropyFiltration w.A.toGaussianGeometry fun o => ShiftedCoefficientFamilies.lift (B' o)) = _
    have hsum : (artinLSeriesCutOutInWeight β r : ℝ≥0) + (2 * r : ℝ≥0) = ρ := by rw [hMaxSqrtEqMax]; push_cast [artinLSeriesCutOutInWeight_2]; ring
    rw [hsum, smul_smul, inv_mul_cancel₀ kInProof, one_smul, hlift]
  rw [hptImpl] at logHeightLeFinrank
  set V : MixedSampleSpace → (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) × (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) :=
    fun o => (B' o, Z o) with hV
  set X₁ : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂ :=
    fun o => ShiftedCoefficientFamilies.zMod_23 (zMod_2 (A o) (Z o)) (ShiftedCoefficientFamilies.lift (B' o)) with hX₁
  set X₂ : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂ := fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o)) with hX₂
  have hSubmoduleConditionIdentity_5 : IsUniformLocal X₁ := by
    have := addGt_25 (A := A) (V := V) hU
      (fun d α => (((d.2 α).val : ℕ) : ZMod Q₂) + (((d.1 α).val : ℤ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    simp only [X₁, V, ShiftedCoefficientFamilies.zMod_23, zMod_2, ShiftedCoefficientFamilies.lift, Pi.add_apply]
    ring
  have hSubmoduleConditionIdentity_6 : IsUniformLocal X₂ := by
    have := addGt_25 (A := A) (V := V) hU (fun d α => (((zMod_2 d.1 d.2 α).val : ℕ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    rfl
  have hOneIdentity_15 : IsUniformLocal V := ((indepIff (E := A) (E' := V)).1 hU).2.1
  have hcoord : ∀ α : SubringOrderExponentTestData Φ β r, IsUniformLocal fun o => (B' o α, Z o α) := by
    let e : (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) × (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) ≃
        (∀ _ : SubringOrderExponentTestData Φ β r, ZMod Q × ZMod elimInProof_9) :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun p => rfl
        right_inv := fun f => rfl }
    have h1 : IsUniformLocal fun o α => (B' o α, Z o α) := IsUniformLocal.comp hOneIdentity_15 (ResidueGeometry.uniqueApplySymmApply e)
    exact ((iffCardSubmoduleIndep (E := fun α o => (B' o α, Z o α))).1 h1).1
  have hsub : ∀ o, X₁ o ≠ X₂ o → ∃ α, Q ≤ (B' o α).val + (Z o α).val := by
    intro o ho
    by_contra hn
    simp only [not_exists, not_le] at hn
    apply ho
    funext α
    have hz : (Z o α).val < Q := lt_of_lt_of_le (ZMod.val_lt _) (by exact_mod_cast elimInProof_174)
    have hzzImpl : (((Z o α).val : ZMod Q)).val = (Z o α).val := ZMod.val_natCast_of_lt hz
    have haddImpl : (B' o α + ((Z o α).val : ZMod Q)).val = (B' o α).val + (Z o α).val := by
      rw [ZMod.val_add_of_lt (by rw [hzzImpl]; exact hn α), hzzImpl]
    simp only [X₁, X₂, ShiftedCoefficientFamilies.zMod_23, zMod_2, ShiftedCoefficientFamilies.lift, haddImpl]
    push_cast
    ring
  have hInrGt_2 : eventProbability (fun o => X₁ o ≠ X₂ o) ≤ M * elimInProof_9 / Q := by
    calc eventProbability (fun o => X₁ o ≠ X₂ o) ≤ eventProbability (fun o => ∃ α, Q ≤ (B' o α).val + (Z o α).val) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ α, eventProbability (fun o => Q ≤ (B' o α).val + (Z o α).val) := sumBound_32 _
      _ ≤ ∑ _α : SubringOrderExponentTestData Φ β r, (elimInProof_9 : ℝ) / Q :=
          Finset.sum_le_sum fun α _ => BoxShearEstimates.InjectiveElimCondition.addBound_128 _ _ (hcoord α)
      _ = M * elimInProof_9 / Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hSmulIdentity_13 := smulInProof ρ⁻¹ (ShiftedCoefficientFamilies.evalIdentity_53 (q' := fun _ => Q₂) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
    (FamImpl.smul ρ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) hLogBound_86)
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have inlInProof_57 : 0 ≤ M * elimInProof_9 / Q := by positivity
  have hτ1 : M * elimInProof_9 / Q ≤ 1 := (div_le_one hAevalGtElim).2 hqQ
  have hm := hSmulIdentity_13 X₁ X₂ hSubmoduleConditionIdentity_5 hSubmoduleConditionIdentity_6 _ inlInProof_57 hτ1 hInrGt_2
  have hRStrictBound : ((ρ : ℝ≥0) : ℝ) = (artinLSeriesCutOutInWeight_2 β r : ℝ) := by rw [hMaxSqrtEqMax]; rfl
  have hIdealEqPosOfNeZero : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    have : (0 : ℝ) < ((ρ : ℝ≥0) : ℝ) := by positivity
    rwa [hRStrictBound] at this
  have hinv : ((ρ⁻¹ : ℝ≥0) : ℝ) = (artinLSeriesCutOutInWeight_2 β r : ℝ)⁻¹ := by rw [NNReal.coe_inv, hRStrictBound]
  have hsum : ((artinLSeriesCutOutInWeight β r : ℝ) + ((2 * (r : ℝ≥0) : ℝ≥0) : ℝ)) = (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    push_cast [artinLSeriesCutOutInWeight_2]; ring
  rw [← hMdefImpl] at logHeightLeFinrank
  have hm' : dist (x₂.Y X₁) (x₂.Y X₂) ≤ 2 * toFunToLex (M * elimInProof_9 / Q) S := by
    refine hm.trans (le_of_eq ?_)
    rw [hinv, hsum]
    field_simp
    ring
  have hMvPolynomialIdentity_3 : dist (x₂.Y A ⊞₂ (sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B'))
      (x₂.Y X₁ ⊞₂ (sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) ≤
      2 * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M + 8 * toFunToLex (sc.T ^ (-3 : ℝ)) S + 2 * ResidueFamilyEstimates.oneInProof sc 5 / (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    refine logHeightLeFinrank.trans (le_of_eq ?_)
    rw [hinv, hRStrictBound]
    field_simp
    ring
  have prodMulDistribHprod := distBound (x₂.Y X₁) (sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') (x₂.Y X₂)
    (sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
  rw [dist_self, add_zero] at prodMulDistribHprod
  have htriImpl := dist_triangle (x₂.Y A ⊞₂ (sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B'))
    (x₂.Y X₁ ⊞₂ (sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) (x₂.Y X₂ ⊞₂ (sigInProof.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B'))
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
