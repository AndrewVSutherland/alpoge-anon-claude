module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.OrderReduction.ZModInr
public import P.ResidueBoxFamilies.OrderReduction.ActGt
public import P.ResidueBoxFamilies.OrderReduction.LogStrictBound
public import P.ResidueBoxFamilies.OrderReduction.ZModIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem existsMatrixNeZero_5 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → MatrixInProof} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 s : ℝ} (θ : ℝ≥0) (u : FamImpl w (∀ α, ZMod (q α))),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).SubringLamCondition m k₀ k₁) → (∀ α, (P' α).SubringLamCondition m k₀ k₁) → (∀ α, (P α).SubringLamCondition m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η K α),
      CondSuccCondition u (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ε * Real.sqrt (Fintype.card σ))) →
    RationalPointInProof u R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η K) u lo U δ →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (q₁ α) (ofApply h η P' α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 u (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))) →
    distLeAdd u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ElimBoundHRData SubmoduleSystemMatrixCondition S₁ realInProof_39 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 →
    (∀ sqrtInProof_25 : ∀ i, NeZeroFamZModCellData w sc (q₃ i) (ofApply h η P i), (∀ i, ResidueFamilyEstimates.NeZeroSubmoduleZModData (sqrtInProof_25 i)) →
        Le zMod_174 (ResidueFamilyEstimates.famZMod_8 θ qx u) (FamImpl.productSubmodules fun i => (sqrtInProof_25 i).toFamImpl)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * toFunToLex ((sc.T ^ 9)⁻¹) S +
              ResidueFamilyEstimates.oneInProof sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨cc, hcc⟩ := ResidueFamilyEstimates.existsNeZeroLog_2
  refine ⟨max cc 4, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _
    R D o ε δ δ₁ S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 s θ u
    hT _ hsup _ sumPiEquivProdPiInProof_2 hMatrixIdentity_10 hθ₀ hθ _ hHP_8 hAlgebraMapIdentity_11 hU hlo _ hz1Impl hLogLeU hzcImpl evalDerivative_2 hq₁ sumPiEquivProdPiInProof realInProof_149 hValueNonneg_42
    _ _ _ _ _ hle hmodImpl hSqImpl sumPiEquivProdPiInProof_5 _ _ _ _ _ _ sqrtInProof_25 sumPiEquivProdPiInProof_6
  have hLeTransIdentity_9 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLogBound_42 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hn0Impl : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hn : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hc4Impl : 4 ≤ c := le_trans (le_max_right _ _) hc
  have hLeTransIdentity_144 : cc ≤ c := le_trans (le_max_left _ _) hc
  obtain ⟨Q₀, Q₂, hSumPiEquivProdPi_8, hSumPiEquivProdPi_6, hLogLeIffLeExp, hSumPiEquivProdPi_4, hSumPiEquivProdPi_5, hSumPiEquivProdPi_7⟩ := logStrictBound_11 hLeTransIdentity_9 q hlo hLogLeU
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hSumPiEquivProdPi_8 α).ne'⟩
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(hSumPiEquivProdPi_6 α).ne'⟩
  have logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hSumPiEquivProdPi_5 α).2.trans hU
  have hLogLePow_18 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hSumPiEquivProdPi_7 α).2.trans hU
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => by exact_mod_cast NeZero.pos r
  have hSumPiEquivProdPi_3 : ∀ {x y : ℝ}, 0 ≤ x → x * sc.T ^ 10 ≤ y → x ≤ y := fun hx hxy =>
    le_trans (le_mul_of_one_le_right hx hExpBound_10) hxy
  have hLeTransIdentity_10 : ∀ α, (q₁ α : ℝ) ≤ q α := fun α => hSumPiEquivProdPi_3 (hpos _).le (hq₁ α)
  have hLeTransIdentity_65 : ∀ α, (q₁' α : ℝ) ≤ q₁ α := fun α => hSumPiEquivProdPi_3 (hpos _).le (realInProof_149 α)
  have hLeTransIdentity_80 : ∀ α, (q₃ α : ℝ) ≤ q₁' α := fun α =>
    le_trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ coefficientNormInProof)) (hValueNonneg_42 α)
  have hSumPiEquivProdPi_2 : ∀ α, (q α : ℝ) ≤ Q₀ α := fun α => by exact_mod_cast hLogLeIffLeExp α
  have hPowIdentity_432 : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hq₁ α).trans (hSumPiEquivProdPi_2 α)
  have hPowIdentity_778 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α =>
    (mul_le_mul_of_nonneg_right (hLeTransIdentity_65 α) (by positivity)).trans (hPowIdentity_432 α)
  have hPowIdentity_714 : ∀ α, (q₁' α : ℝ) * sc.T ^ 4 ≤ q₁ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (hpos _).le) (realInProof_149 α)
  have hLogEqFilter : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogLeU α]
  have hLogIdentity_409 : ∀ α, zc ≤ Real.log (q₁' α) := fun α =>
    (hzcImpl α).trans (Real.log_le_log (hpos _) (hLeTransIdentity_80 α))
  have hLogIdentity_385 : ∀ α, Real.log (q₁' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) ((hLeTransIdentity_65 α).trans (hLeTransIdentity_10 α))).trans (hLogEqFilter α)
  have hLogEqLogLeLog_24 : ∀ α, zc ≤ Real.log (q₁ α) := fun α =>
    (hLogIdentity_409 α).trans (Real.log_le_log (hpos _) (hLeTransIdentity_65 α))
  have hLogEqBy_74 : ∀ α, Real.log (q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) (hLeTransIdentity_10 α)).trans (hLogEqFilter α)
  have hMonotone_3 : ∀ (g : ℝ≥0 → ℝ≥0), g 0 = 0 → Monotone g → (∀ x, x ≤ 1 → g x ≤ 1) → ∀ α,
      (∀ (r : ℕ) [NeZero r], lo ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        Nonempty (w.AtTopMeasureCondition sc r fun j μ => g (ofApply h η P' α j μ))) ∧
      ∀ (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        ∃ ζ : NeZeroFamZModCellData w sc r (fun j μ => g (ofApply h η P' α j μ)), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro g hg0 hgm hg1 α
    have := hsup _ (mulPosIffOfPosLeft (sumPiEquivProdPiInProof_2 α) g hg0 hgm hg1)
    rw [matrixEqOfApply_4 _ h η g hg0] at this
    exact this
  have matrixSubmoduleSubmodule : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      (∃ ζ : NeZeroFamZModCellData w sc r f, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) → ∃ ζ : NeZeroFamZModCellData w sc r g, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    rintro r _ f g rfl hf
    exact hf
  have hLoLeLog : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      Nonempty (w.AtTopMeasureCondition sc r f) → Nonempty (w.AtTopMeasureCondition sc r g) := by
    rintro r _ f g rfl hf
    exact hf
  have mulMemOfReal : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → (1 / 2 : ℝ≥0) * (x + y) ≤ 1 := fun x y hx hy =>
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) zero_le).trans (by norm_num)
  have subringInProof_5 := hMonotone_3 (fun x => min x θ) (by simp) (fun a b hab => min_le_min_right θ hab)
    (fun x hx => (min_le_left _ _).trans hx)
  have SubmoduleSystemMatrixCondition := hMonotone_3 (fun x => x - θ) (by simp) (fun a b hab => tsub_le_tsub_right hab θ)
    (fun x hx => tsub_le_self.trans hx)
  have S0 := hMonotone_3 (fun x => (1 / 2 : ℝ≥0) * x) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left hab zero_le)
    (fun x hx => by simpa using mulMemOfReal x 0 hx zero_le_one)
  have S1 := hMonotone_3 (fun x => (1 / 2 : ℝ≥0) * (x + min x θ)) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (min_le_min_right θ hab)) zero_le)
    (fun x hx => mulMemOfReal x _ hx ((min_le_left _ _).trans hx))
  have S2Impl := hMonotone_3 (fun x => (1 / 2 : ℝ≥0) * (x + (x - θ))) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (tsub_le_tsub_right hab θ)) zero_le)
    (fun x hx => mulMemOfReal x _ hx (tsub_le_self.trans hx))
  have hCastNonnegIdentity_4 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * ofApply h η P' α j μ) = (1 / 2 : ℝ≥0) • ofApply h η P' α :=
    fun α => by funext j μ; simp
  have heq1 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * (ofApply h η P' α j μ + min (ofApply h η P' α j μ) θ)) =
      (1 / 2 : ℝ≥0) • (ofApply h η P' α + fun m μ => min (ofApply h η P' α m μ) θ) :=
    fun α => by funext j μ; simp
  have heq2 : ∀ α, (fun j μ => (1 / 2 : ℝ≥0) * (ofApply h η P' α j μ + (ofApply h η P' α j μ - θ))) =
      (1 / 2 : ℝ≥0) • (ofApply h η P' α + fun m μ => ofApply h η P' α m μ - θ) :=
    fun α => by funext j μ; simp
  have intervalIntegrableInProof_2 : ∀ α, ofApply h η P α = fun j μ => ofApply h η P' α j μ - θ := fun α => by
    have hEvalGtElim : P α = fun j k => P' α j k - θ := by funext j k; exact (hHP_8 α j k).symm
    simp only [ofApply]
    rw [hEvalGtElim, matrixEqOfApply_4 _ h η (fun x => x - θ) (by simp)]
  choose ζ hζ using fun α => (hsup (P' α) (sumPiEquivProdPiInProof_2 α)).2 (q₁ α) (hLogEqLogLeLog_24 α) (hLogEqBy_74 α)
  choose hMinGt hPowEqOne using fun α => (subringInProof_5 α).2 (q₁ α) (hLogEqLogLeLog_24 α) (hLogEqBy_74 α)
  choose minInProof_12 minInProof_13 using fun α => (SubmoduleSystemMatrixCondition α).2 (q₁' α) (hLogIdentity_409 α) (hLogIdentity_385 α)
  choose minInProof_14 minInProof_15 using fun α => (SubmoduleSystemMatrixCondition α).2 (q₁ α) (hLogEqLogLeLog_24 α) (hLogEqBy_74 α)
  choose minInProof_17 minInProof_16 using fun α => matrixSubmoduleSubmodule (hCastNonnegIdentity_4 α) ((S0 α).2 (q₁ α) (hLogEqLogLeLog_24 α) (hLogEqBy_74 α))
  choose minInProof_18 minInProof_19 using fun α => matrixSubmoduleSubmodule (heq1 α) ((S1 α).2 (q₁ α) (hLogEqLogLeLog_24 α) (hLogEqBy_74 α))
  choose minInProof_20 minInProof_21 using fun α => matrixSubmoduleSubmodule (heq2 α) ((S2Impl α).2 (q₁ α) (hLogEqLogLeLog_24 α) (hLogEqBy_74 α))
  have valuationAlgebraMap_5 := ResidueFamilyEstimates.neZeroCard_2 (Q := Q₀) (a := ofApply h η P') hθ₀ hθ hT hn ζ hMinGt minInProof_12 minInProof_14
    hζ hPowEqOne minInProof_13 minInProof_15
    minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21 hPowIdentity_714 hPowIdentity_432 logInProof_167
    (fun α => ⟨(hsup (P' α) (sumPiEquivProdPiInProof_2 α)).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2,
      (subringInProof_5 α).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2, (SubmoduleSystemMatrixCondition α).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2⟩)
    (fun α => ⟨hLoLeLog (hCastNonnegIdentity_4 α) ((S0 α).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2),
      hLoLeLog (heq1 α) ((S1 α).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2),
      hLoLeLog (heq2 α) ((S2Impl α).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2)⟩)
    Q₂ hSumPiEquivProdPi_4 hLogLePow_18 (fun α => (subringInProof_5 α).1 (Q₂ α) (hSumPiEquivProdPi_7 α).1 (hSumPiEquivProdPi_7 α).2)
  have hclImpl : ∀ α,
      Le (ResidueFamilyEstimates.zMod_29 (q₁' α) (q₃ α)) (minInProof_12 α).toFamImpl (sqrtInProof_25 α).toFamImpl (ResidueFamilyEstimates.oneInProof sc 2) := fun α =>
    hcc (a := fun m μ => ofApply h η P' α m μ - θ) (b := ofApply h η P α)
      (fun m μ => (congrFun (congrFun (intervalIntegrableInProof_2 α) m) μ).ge)
      ((SubmoduleSystemMatrixCondition α).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2).some
      ((hsup (P α) (hMatrixIdentity_10 α)).1 (Q₀ α) (hSumPiEquivProdPi_5 α).1 (hSumPiEquivProdPi_5 α).2).some
      ((SubmoduleSystemMatrixCondition α).1 (Q₂ α) (hSumPiEquivProdPi_7 α).1 (hSumPiEquivProdPi_7 α).2).some (minInProof_13 α) (sumPiEquivProdPiInProof_6 α)
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_144) (hpos _).le) (hValueNonneg_42 α))
      (hPowIdentity_778 α) (hSumPiEquivProdPi_4 α) (hLogLePow_18 α) (logInProof_167 α) hT
  have hpi := FamilyOperations.actGt_2 (act := fun α => ResidueFamilyEstimates.zMod_29 (q₁' α) (q₃ α)) (F := fun α => (minInProof_12 α).toFamImpl)
    (G := fun α => (sqrtInProof_25 α).toFamImpl) (δ := fun _ => ResidueFamilyEstimates.oneInProof sc 2) hclImpl
  have prodMulDistribHprod := actGt_9 (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) hpi
  have h1 := ResidueFamilyEstimates.zMod_128 (q' := qx) (q₁' := q₁') θ u (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
    (hle ζ hζ) hmodImpl hT hn hq₁ sumPiEquivProdPiInProof realInProof_149
  have h2 := FamilyOperations.actInProof_2 h1 valuationAlgebraMap_5
  have h3 := FamilyOperations.actGt_3 h2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))
  have hM := FamilyOperations.comapSubmodule_4
    (FamilyOperations.uniqueApplySymmApply (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s)))
    (ResidueFamilyEstimates.famZMod_14 hθ hmodImpl hSqImpl sumPiEquivProdPiInProof_5)
  have inlInProof_57 : (0 : ℝ) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hcoordEach_2 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [mul_inv_le_iff₀ hcoordEach_2, one_mul]
    linarith
  have hBijectiveGt : ∀ d, Function.Bijective fun a => zMod_174 (P := Sum.elim q qx) (Q := q₃) a d := fun d =>
    Finite.injective_iff_bijective.mp fun a b hab => by
      funext s
      have := congrFun hab s
      cases s with
      | inl i => simpa [zMod_174] using this
      | inr i => exact add_right_cancel (by simpa [zMod_174] using this)
  refine FamilyOperations.actInProof (FamilyOperations.actMemRange (hMap_295 := zMod_174) (τ := (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹)
    h3 prodMulDistribHprod hBijectiveGt inlInProof_57 hτ1 ?_ hM) ?_
  · have hcar : ∀ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) ≤
        (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := fun i => by
      have hcountImpl :=
        univLeCard_5 (Γ := ∀ s, ZMod (Sum.elim q qx s)) (Δ₁ := ∀ α, ZMod (q₁ α)) q₁' q₃ i
      have hq : (q₃ i : ℝ) ≤ (sc.T ^ 4)⁻¹ * q₁' i := by
        rw [inv_mul_eq_div, le_div_iff₀ hcoordEach_2]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof hc4Impl) (hpos _).le) (hValueNonneg_42 i)
      refine le_of_mul_le_mul_right ?_ (hpos (q₁' i))
      calc _ ≤ (q₃ i : ℝ) * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
            ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := by
              exact_mod_cast hcountImpl
        _ ≤ _ := by
          nlinarith [hq, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card
            ((∀ s, ZMod (Sum.elim q qx s)) ×
              ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))))]
    calc _ ≤ ((Finset.univ.biUnion fun i =>
          Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
          by_contra hno
          simp only [not_exists, not_le] at hno
          apply hp
          funext s
          cases s with
          | inl i => simp [zMod_174, ResidueFamilyEstimates.zMod_107, zMod_2, Equiv.sumPiEquivProdPi]
          | inr i =>
            simp only [Sum.elim_inr, Equiv.sumPiEquivProdPi, Sum.elim_inl, Equiv.symm_mk,
              ResidueFamilyEstimates.zMod_107, Equiv.coe_fn_mk, zMod_174, zMod_2, ZMod.natCast_val, ResidueFamilyEstimates.zMod_29]
            simp only [← ZMod.natCast_val]
            rw [zModIdentity_153 _ _ (hno i)]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      _ ≤ ∑ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : σ, (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) :=
          Finset.sum_le_sum fun i _ => hcar i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_prod]
          push_cast
          ring
  · have hsq :
        Real.sqrt (∑ _α : σ, ResidueFamilyEstimates.oneInProof sc 2 ^ 2) = ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul hn0Impl,
        Real.sqrt_sq (by unfold ResidueFamilyEstimates.oneInProof; positivity), mul_comm]
    apply le_of_eq
    simp only [ResidueFamilyEstimates.artinLSeries_4]
    rw [hsq]
    ring

end ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory
