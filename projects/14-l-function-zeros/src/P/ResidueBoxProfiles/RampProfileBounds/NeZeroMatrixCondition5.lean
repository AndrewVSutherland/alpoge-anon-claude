module
public import P.ResidueBoxProfiles.RampProfileBounds.ElimNeZeroCondition5
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxProfiles.RampProfileBounds.ElimNeZeroCondition
public import P.ResidueBoxProfiles.RampProfileBounds.PowBound
public import P.ResidueBoxProfiles.RampProfileBounds.UnivLeCard2
public import P.ResidueBoxProfiles.RampProfileBounds.PowLeMul
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroMatrixCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def NeZeroMatrixCondition_4 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ} {R₀ : ℕ} {Θ envInProof US zc : ℝ} {q₂ : ℕ} [NeZero q₂],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → Real.log q ≤ z → 1 ≤ z →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ → artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 →
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ →
    zc ≤ Real.log q₂ → 4 ^ artinLSeriesCutOutInWeight β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₂ ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
      Le zMod_2 (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)
        ((8 * δ₁ + C * ResidueFamilyEstimates.oneInProof sc 8 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C * realInProof_39 +
          C * (artinLSeriesCutOutInWeight β r + 1) * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

theorem maxAlgebraMap : NeZeroMatrixCondition_4 := by
  obtain ⟨cW, maxInProof_13, hW⟩ := EnvBoxTheory_3.envSubfieldIdentity_3
  obtain ⟨algebraMapInProof, IsDomainHenselianLocalRingCondition, hL⟩ := EnvBoxTheory_3.setoidMembership
  obtain ⟨cUImpl, prodMapInProof, hU⟩ := etaleCoordinatesCardHMdef
  obtain ⟨c, hc₀, hOrderOfEqP⟩ := EnvBoxTheory_3.powBoundInProof_558 (max 1 (max cW (max algebraMapInProof cUImpl)))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |maxInProof_13| + |IsDomainHenselianLocalRingCondition| + |prodMapInProof| + 1 := ⟨_, rfl⟩
  have hKW : maxInProof_13 ≤ K := by linarith [le_abs_self maxInProof_13, abs_nonneg IsDomainHenselianLocalRingCondition, abs_nonneg prodMapInProof]
  have hKL : IsDomainHenselianLocalRingCondition ≤ K := by linarith [le_abs_self IsDomainHenselianLocalRingCondition, abs_nonneg maxInProof_13, abs_nonneg prodMapInProof]
  have hKU : prodMapInProof ≤ K := by linarith [le_abs_self prodMapInProof, abs_nonneg IsDomainHenselianLocalRingCondition, abs_nonneg maxInProof_13]
  have hK1 : 1 ≤ K := by linarith [abs_nonneg prodMapInProof, abs_nonneg IsDomainHenselianLocalRingCondition, abs_nonneg maxInProof_13]
  refine ⟨c, max IsDomainHenselianLocalRingCondition (8 * K), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z R₀ Θ envInProof US zc q₂ _
    hN hT s hq hPowEqLeTrans_14 hCardLeR hz hz1Impl hR₀ hMulBound_38 hS₁ hD isLtInProof_6 hzcImpl hq₂ hGrpOverIdentity_8 hSqImpl hLogEqBy_53 ζ hζ
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hcWImpl : cW ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have hAlgebraMapLeT : algebraMapInProof ≤ c :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hcU : cUImpl ≤ c :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc₀
  obtain ⟨elimInProof_9, q₁', R', hElimEqCastPos, hCastPosIdentity_9, hElim_14, hElim_13, hElim_6, hLeTransIdentity_65, hElim_15, hAddEqBy_7, hAddEqBy_8⟩ :=
    hOrderOfEqP hN isLtInProof_6 (Nat.pos_of_ne_zero (NeZero.ne q₂)) hq₂ hGrpOverIdentity_8
  haveI : NeZero elimInProof_9 := ⟨hElimEqCastPos.ne'⟩
  haveI : NeZero q₁' := ⟨hCastPosIdentity_9.ne'⟩
  have schemeInProof_21 := isLtInProof_6.mono hcWImpl
  have injectiveAlgebraMap_25 := isLtInProof_6.mono hAlgebraMapLeT
  have hMonoIdentity_62 := isLtInProof_6.mono hcU
  have hSubmoduleIndepIdentity : ParWidthFactorialBoundTestData cUImpl Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 :=
    { env := hMonoIdentity_62.env, realInProof_8 := hMonoIdentity_62.realInProof_8, mulLeDim := hMonoIdentity_62.mulLeDim, expBound_4 := hMonoIdentity_62.expBound_4,
      hLe_21 := hMonoIdentity_62.hLe_21, r_le := hMonoIdentity_62.r_le, logInProof_10 := hMonoIdentity_62.logInProof_10, hLoBound := hMonoIdentity_62.hLoBound,
      hPowBound_36 := hMonoIdentity_62.hPowBound_36, hPowLeSide := hMonoIdentity_62.hPowLeSide, hUSLePow := hMonoIdentity_62.hUSLePow, arithmeticAllDegreesFormLe := hMonoIdentity_62.arithmeticAllDegreesFormLe,
      logBound_63 := hMonoIdentity_62.logBound_63, hLogLeUS := hMonoIdentity_62.hLogLeUS, card_le := hMonoIdentity_62.card_le, hPowBound_37 := hMonoIdentity_62.hPowBound_37,
      hValueNonneg_8 := le_rfl, hValueNonneg_10 := le_rfl, hONonneg := le_rfl, eNonneg := le_rfl, hValueNonneg_13 := le_rfl }
  have hCastPosIdentity_7 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have hCastPosIdentity_10 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr hCastPosIdentity_9
  have hElimEqPosOfNeZero : (0 : ℝ) < elimInProof_9 := Nat.cast_pos.mpr hElimEqCastPos
  have hEnv_2 : (q₁' : ℝ) ≤ q₁ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) hLeTransIdentity_65
  have hLeTransIdentity_10 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) s.hPowLeQ
  have hLeTransIdentity_101 : (q₁' : ℝ) ≤ q := le_trans hEnv_2 hLeTransIdentity_10
  have hPowIdentity_800 : (q₁' : ℝ) * sc.T ^ cW ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof
      (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.cast_nonneg _)) hLeTransIdentity_65
  have hLogEqLeTrans_13 : zc ≤ Real.log q₁' := le_trans hzcImpl (Real.log_le_log hCastPosIdentity_7 hElim_15)
  have hLogEqLeTrans_7 : Real.log q₁' ≤ z := le_trans (Real.log_le_log hCastPosIdentity_10 hLeTransIdentity_101) hz
  have hLogEqBy_299 : Real.log q₁' ≤ US := by
    have h1 := isLtInProof_6.hPowLeSide
    have h2 := isLtInProof_6.arithmeticAllDegreesFormLe
    have h3 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
    have h4 := Real.rpow_nonneg hT0Impl.le (1 / 2000 : ℝ)
    linarith
  have hdescInProof_4 : ∀ x : SubringOrderExponentTestData Φ β r,
      ∃ ζ' : NeZeroFamZModCellData w sc q₁' ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ' := fun x =>
    (isLtInProof_6.logInProof_10 (matrixInProof_93 (β := β) h η k₀ x) (matrixLog_5 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).2 q₁' hLogEqLeTrans_13 hLogEqBy_299
  choose sideMatrix hSubfieldIdentity using hdescInProof_4
  by_cases hM0Impl : Fintype.card (SubringOrderExponentTestData Φ β r) = 0
  · haveI : IsEmpty (SubringOrderExponentTestData Φ β r) := Fintype.card_eq_zero_iff.mp hM0Impl
    have hsub : ∀ a b : (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q'), a = b := fun a b => funext fun x => isEmptyElim x
    rw [hM0Impl, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    unfold Le
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X _ => ?_⟩
    have hA : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => hsub _ _
    simp [hA]
  have hWleImpl := hW hN s schemeInProof_21 hz hPowIdentity_800 hLogEqLeTrans_13 hSqImpl sideMatrix hSubfieldIdentity
  have logDiscr_23 := hL (max IsDomainHenselianLocalRingCondition (8 * K)) (le_max_left _ _) hN hT s hq hPowEqLeTrans_14 hCardLeR hz hz1Impl hR₀ hMulBound_38 hS₁ hD injectiveAlgebraMap_25 hElim_13
    hElim_6 hLeTransIdentity_101 hSqImpl hLogEqBy_53 hAddEqBy_7 hAddEqBy_8 sideMatrix hSubfieldIdentity _ hWleImpl
  have hUle := hU hN hSubmoduleIndepIdentity hElim_6 hElim_14 hLogEqLeTrans_13 hzcImpl hLogEqLeTrans_7 hAddEqBy_7 hAddEqBy_8 sideMatrix hSubfieldIdentity ζ hζ
  have hbij : ∀ d : (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q₂),
      Function.Bijective fun a : (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q') => zMod_2 a d := by
    intro d
    have hf : (fun a : (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q') => zMod_2 a d) =
        fun a => a + fun x => ((d x).val : ZMod q') := by
      funext a x
      rfl
    rw [hf]
    exact (Equiv.addRight _).bijective
  have hM1 : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0Impl
  have hMle : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := isLtInProof_6.env.hCardLePow
  have hExpBound_10 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have inlInProof_57 : (0 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (-10 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hT0Impl.le _)
  have hτ1 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 :=
    calc (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)
        ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hMle (Real.rpow_nonneg hT0Impl.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + (-10)) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hsum : (∑ _x : SubringOrderExponentTestData Φ β r, (q₂ : ℝ) / elimInProof_9) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (-10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hExpBound_10, div_le_iff₀ hElimEqPosOfNeZero, inv_mul_eq_div, le_div_iff₀ (pow_pos hT0Impl 10)]
    exact hElim_14
  have hs := EnvBoxTheory_3.univLeCard_8 (σ := SubringOrderExponentTestData Φ β r) (Q := fun _ => q') (q := fun _ => elimInProof_9) (p := fun _ => q₂)
  have hMod := hrUnfold (q' := q') hN.h_pos hN.hOneLeR R₀ (valuationSubringInProof_9 (β := β) s.y) hLogEqBy_53
  have hτ : ((Finset.univ.filter fun p : (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q') × (∀ _x : SubringOrderExponentTestData Φ β r, ZMod elimInProof_9) ×
        (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q₂) =>
        zMod_2 (zMod_2 p.1 p.2.2) p.2.1 ≠ zMod_2 p.1 (zMod_2 p.2.1 p.2.2)).card : ℝ) ≤
      ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)) *
        (Fintype.card (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q') * Fintype.card (∀ _x : SubringOrderExponentTestData Φ β r, ZMod elimInProof_9) *
          Fintype.card (∀ _x : SubringOrderExponentTestData Φ β r, ZMod q₂)) := by
    have h' := le_trans hs (mul_le_mul_of_nonneg_right hsum (by positivity))
    first
    | exact h'
    | (convert h' using 3 <;> simp)
  have hch := FamilyOperations.actMemRange (hMap_295 := zMod_2) (τ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * sc.T ^ (-10 : ℝ))
    logDiscr_23 hUle hbij inlInProof_57 hτ1 (by
      convert hτ using 3 <;>
        first
        | exact Finset.filter_congr_decidable _ _ _
        | exact Fintype.card_congr' rfl
        | (congr; done)
        | simp) hMod
  refine FamilyOperations.actInProof hch ?_
  have intermediateFieldInProof_131 : sc.T ≤ h := le_trans (le_self_pow₀ coefficientNormInProof (by omega)) isLtInProof_6.env.maxBound
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by
      unfold artinLSeriesCutOutInWeight_2
      have := hN.hOneLeR
      omega
    exact_mod_cast this
  have hEqInProof_37 : sc.T ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
    have := mul_le_mul_of_nonneg_left algebraMapInProof_148 (le_trans hT0Impl.le intermediateFieldInProof_131)
    unfold artinLSeriesCutOutInWeight_3
    linarith
  have finsuppSingle_53 := EnvBoxTheory_3.powLeMul_22 hT hM1 hMle hEqInProof_37
  set m := Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  set a := ResidueFamilyEstimates.oneInProof sc 8 with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hT0Impl.le _
  have hb0Impl : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.hValuePos_2.le (Real.sqrt_nonneg _)
  have hONonneg_2 : 0 ≤ Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o := mul_nonneg (Real.sqrt_nonneg _) isLtInProof_6.hONonneg
  have hd0Impl : 0 ≤ realInProof_39 := le_trans (by have := hCardLeR.hPowBound_6; positivity) hCardLeR.hLe_9
  have rEqZero : 0 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S) :=
    mul_nonneg (by positivity) (add_nonneg isLtInProof_6.eNonneg (mul_nonneg isLtInProof_6.hValueNonneg_13 (Real.sqrt_nonneg _)))
  have hδ₁ : 0 ≤ δ₁ * m := mul_nonneg isLtInProof_6.hValueNonneg_10 (by linarith)
  have tA : 0 ≤ a * m := mul_nonneg ha0 (by linarith)
  have tB : 0 ≤ η * Real.sqrt (r * Θ) * m := mul_nonneg hb0Impl (by linarith)
  have evalAtomInProof : 0 ≤ Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o * m := mul_nonneg hONonneg_2 (by linarith)
  have explicitBounds_8 : 0 ≤ realInProof_39 * m := mul_nonneg hd0Impl (by linarith)
  have tFImpl : 0 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S) * m := mul_nonneg rEqZero (by linarith)
  have hMaxEqLeMaxRight_3 : 8 * K ≤ max IsDomainHenselianLocalRingCondition (8 * K) := le_max_right _ _
  have hX : ∀ X Y t : ℝ, X ≤ Y → 0 ≤ t → X * t ≤ Y * t := fun X Y t h ht => mul_le_mul_of_nonneg_right h ht
  have hsmImpl : a ≤ a * m := le_mul_of_one_le_right ha0 hm1
  linarith [hX _ _ _ hKW tA, hX _ _ _ hKW tFImpl, hX _ _ _ hKL tA, hX _ _ _ hKL evalAtomInProof, hX _ _ _ hKL explicitBounds_8,
    hX _ _ _ hKL tFImpl, hX _ _ _ hKU tA, hX _ _ _ hKU tB, hX _ _ _ hMaxEqLeMaxRight_3 tA, hX _ _ _ hMaxEqLeMaxRight_3 tB, hX _ _ _ hMaxEqLeMaxRight_3 evalAtomInProof,
    hX _ _ _ hMaxEqLeMaxRight_3 explicitBounds_8, hX _ _ _ hMaxEqLeMaxRight_3 tFImpl, hX _ _ _ hK1 tA, hX _ _ _ hK1 tB, hX _ _ _ hK1 evalAtomInProof, hX _ _ _ hK1 explicitBounds_8,
    hX _ _ _ hK1 tFImpl]

end ArtinLSeries.CutOutInWeightImpl
