module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsNeZeroLog2
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.OrderReduction.AddBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ZeroTsubMinLeMinRightTheory

theorem mulBoundInProof_472 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 3 * ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set x := sc.T ^ ((2 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : 3 ≤ x := by
    have hx2 : x ^ (243 : ℕ) = sc.T ^ (2 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
    by_contra hlt0
    have hlt : x < 3 := lt_of_not_ge hlt0
    have h1 : x ^ (243 : ℕ) < 3 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (2 : ℕ) := le_self_pow₀ coefficientNormInProof (by norm_num)
    have h3 : (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : sc.T ^ (2 : ℕ) < sc.T ^ (2 : ℕ) :=
      calc sc.T ^ (2 : ℕ) = x ^ (243 : ℕ) := hx2.symm
        _ < 3 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
        _ ≤ sc.T ^ (2 : ℕ) := h2
    exact lt_irrefl _ h5
  have e5 : ResidueFamilyEstimates.oneInProof sc 5 = x * ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [hx, ← Real.rpow_add hT0Impl]
    norm_num
  have h4 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  rw [e5]
  nlinarith

theorem rLeCard_4 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    θ ≤ 1 → (∀ α, q' α ∣ q α ∧ (q' α : ℝ) * sc.T ^ c ≤ q α ∧ zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ → 0 ≤ zc →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_194 θ P) q (D + S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * realInProof_39) (ε + o₁ sc),
        s'.y = univCard θ s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_194 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cc, hcc⟩ := ResidueFamilyEstimates.existsNeZeroLog_4
  obtain ⟨caImpl, hca⟩ := ResidueFamilyEstimates.neZeroLeLog_4
  refine ⟨max cc caImpl, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 θ q' _ hT _ hsup hMatrixIdentity_10 hzcImpl hqz hz1Impl cardInProof_128
    hAddLeFoldl hRS submoduleFrame_2 hDS hLogLeU hLogEqBy_15 hLogBound_56 hU hθ hq' hM1 hLogIdentity_96 s
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hT2Impl : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqLogLeLog_9 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hT2Impl
  have hMaxIdentity : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ coefficientNormInProof
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hCardIdentity_50 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have hcc1 : ((cc : ℕ) : ℝ) ≤ ((max cc caImpl : ℕ) : ℝ) := by exact_mod_cast le_max_left cc caImpl
  have hMaxEqLeMaxRight_9 : ((caImpl : ℕ) : ℝ) ≤ ((max cc caImpl : ℕ) : ℝ) := by exact_mod_cast le_max_right cc caImpl
  have eL : (((max cc caImpl : ℕ) : ℝ) + 30) * Real.log sc.T = ((max cc caImpl : ℕ) : ℝ) * Real.log sc.T + 30 * Real.log sc.T := by ring
  have hLogLeL : 0 ≤ ((max cc caImpl : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogBound_37
  have hLogIdentity_372 : lo + 30 * Real.log sc.T ≤ U := by linarith
  have hLogEqBy_206 : lo + ((caImpl : ℕ) + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right hMaxEqLeMaxRight_9 30) hLogBound_37
    linarith
  have hLogIdentity_93 : ((caImpl : ℝ) + 30) * Real.log sc.T ≤ U := by linarith
  have hPowIdentity_546 : ∀ α, (q' α : ℝ) * sc.T ^ cc ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (le_max_left cc caImpl)) (Nat.cast_nonneg _)) (hq' α).2.1
  have cardInProof_130 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by linarith) hz1Impl) cardInProof_128
  have hlq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogLeU α]
  have realInProof_54 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (hMaxIdentity cc)) (hPowIdentity_546 α)
  have hLogIdentity_15 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q' α)) (realInProof_54 α)).trans (hlq α)
  have hMatrixIdentity_219 : ∀ α, (matrixInProof_194 θ P α).SubringLamCondition m k₀ k₁ := tsubLeTsubRightTsubLeSelf θ hMatrixIdentity_10
  have hMatrixIdentity_78 : ∀ α, (matrixInProof_131 θ P α).SubringLamCondition m k₀ k₁ := fun α => matrixGtMin_2 θ (hMatrixIdentity_10 α)
  have hMatrixIdentity_85 : ∀ α, MatrixInProof.SubringLamCondition (fun j k => (1 / 2 : ℝ≥0) * (P α j k + min (P α j k) θ)) m k₀ k₁ :=
    fun α => matrixGtMin θ (hMatrixIdentity_10 α)
  have hCardBoundEqBy : ∀ α, (matrixInProof_194 θ P α).of_applyInProof h η = fun j μ => (P α).of_applyInProof h η j μ - θ := fun α =>
    matrixEqOfApply_3 (P α) h η θ
  have hOfApplyEqMin : ∀ α, (matrixInProof_131 θ P α).of_applyInProof h η = fun j μ => min ((P α).of_applyInProof h η j μ) θ := fun α =>
    matrixEqMin_13 (P α) h η θ
  have hCardBoundEqBy_2 := fun α => matrixEqOfApply (P α) h η θ
  have hOfApplyIdentity_20 : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q α) ((matrixInProof_194 θ P α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := fun α =>
    (hsup _ (hMatrixIdentity_219 α)).2 (q α) (hzcImpl α) (hlq α)
  choose adjoinRange_26 sqrtInProof_58 using hOfApplyIdentity_20
  have hUnivCardEqBy : ∀ α, CondSuccCondition (univCard θ (s.ζ α).toFamImpl) (adjoinRange_26 α).toFamImpl (ResidueFamilyEstimates.oneInProof sc 4) := by
    intro α
    have hq1Impl : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
    have hx1 : (1 : ℝ) ≤ (q α : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le hq1Impl (hMaxIdentity 10)
    obtain ⟨Q, hAevalGtElim, hQx, hPosOfNeZeroIdentity, mvPowerSeriesPderiv_2⟩ := logPos_32 (lo := lo) hx1
    have : NeZero Q := ⟨hAevalGtElim.ne'⟩
    have negYInProof : (0 : ℝ) < Q := by exact_mod_cast hAevalGtElim
    have hx2 : (1 : ℝ) ≤ (Q : ℝ) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hAevalGtElim) (hMaxIdentity 10)
    obtain ⟨Q₂, hCastPosIdentity_3, hLogPos_4, hExpEqCastPow, hLogLeU_2⟩ := logPos_32 (lo := lo) hx2
    have : NeZero Q₂ := ⟨hCastPosIdentity_3.ne'⟩
    have hLogIdentity_336 : Real.log ((q α : ℝ) * sc.T ^ 10) = Real.log (q α) + 10 * Real.log sc.T := by
      rw [Real.log_mul (hpos (q α)).ne' (pow_pos hT0Impl 10).ne', Real.log_pow]; push_cast; ring
    have hLogIdentity_160 : Real.log ((Q : ℝ) * sc.T ^ 10) = Real.log Q + 10 * Real.log sc.T := by
      rw [Real.log_mul negYInProof.ne' (pow_pos hT0Impl 10).ne', Real.log_pow]; push_cast; ring
    rw [hLogIdentity_336] at mvPowerSeriesPderiv_2
    rw [hLogIdentity_160] at hLogLeU_2
    have hLogEqBy_239 : Real.log Q ≤ U - 19 * Real.log sc.T := by
      have hm : max (Real.log (q α) + 10 * Real.log sc.T) lo ≤ U - 20 * Real.log sc.T :=
        max_le (by linarith [hLogLeU α]) (by linarith)
      linarith
    have hLogIdentity_142 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have hLogEqBy_301 : Real.log Q₂ ≤ U + 30 * Real.log sc.T := by
      have hm : max (Real.log Q + 10 * Real.log sc.T) lo ≤ U + 20 * Real.log sc.T :=
        max_le (by linarith) (by linarith)
      linarith
    have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hLogIdentity_142.trans hU
    have hLogIdentity_22 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLogEqBy_301.trans hU
    have fa : Nonempty (w.AtTopMeasureCondition sc Q ((P α).of_applyInProof h η)) := (hsup _ (hMatrixIdentity_10 α)).1 Q hPosOfNeZeroIdentity hLogIdentity_142
    have isHomogeneousIdentity : Nonempty (w.AtTopMeasureCondition sc Q fun j μ => min ((P α).of_applyInProof h η j μ) θ) := by
      rw [← hOfApplyEqMin α]; exact (hsup _ (hMatrixIdentity_78 α)).1 Q hPosOfNeZeroIdentity hLogIdentity_142
    have fr : Nonempty (w.AtTopMeasureCondition sc Q fun j μ => (P α).of_applyInProof h η j μ - θ) := by
      rw [← hCardBoundEqBy α]; exact (hsup _ (hMatrixIdentity_219 α)).1 Q hPosOfNeZeroIdentity hLogIdentity_142
    have polynomialIdentity_43 : Nonempty (w.AtTopMeasureCondition sc Q₂ ((P α).of_applyInProof h η)) := (hsup _ (hMatrixIdentity_10 α)).1 Q₂ hExpEqCastPow hLogEqBy_301
    have secEqEval : Nonempty (w.AtTopMeasureCondition sc Q₂ fun j μ => min ((P α).of_applyInProof h η j μ) θ) := by
      rw [← hOfApplyEqMin α]; exact (hsup _ (hMatrixIdentity_78 α)).1 Q₂ hExpEqCastPow hLogEqBy_301
    have baseSuppIdentity : Nonempty (w.AtTopMeasureCondition sc Q
        ((1 / 2 : ℝ≥0) • ((P α).of_applyInProof h η + fun j μ => min ((P α).of_applyInProof h η j μ) θ))) := by
      rw [← hCardBoundEqBy_2 α]; exact (hsup _ (hMatrixIdentity_85 α)).1 Q hPosOfNeZeroIdentity hLogIdentity_142
    have ch : ∃ lamInProof_89 : NeZeroFamZModCellData w sc (q α)
        ((1 / 2 : ℝ≥0) • ((P α).of_applyInProof h η + fun j μ => min ((P α).of_applyInProof h η j μ) θ)), ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89 := by
      rw [← hCardBoundEqBy_2 α]; exact (hsup _ (hMatrixIdentity_85 α)).2 (q α) (hzcImpl α) (hlq α)
    have valuationBound_23 : ∃ ζ' : NeZeroFamZModCellData w sc (q' α) (fun j μ => min ((P α).of_applyInProof h η j μ) θ), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ' := by
      rw [← hOfApplyEqMin α]; exact (hsup _ (hMatrixIdentity_78 α)).2 (q' α) (hq' α).2.2 (hLogIdentity_15 α)
    obtain ⟨hMinGt_3, hValueNeZero_28⟩ : ∃ hMinGt_3 : NeZeroFamZModCellData w sc (q α) (fun j μ => min ((P α).of_applyInProof h η j μ) θ), ResidueFamilyEstimates.NeZeroSubmoduleZModData hMinGt_3 := by
      rw [← hOfApplyEqMin α]; exact (hsup _ (hMatrixIdentity_78 α)).2 (q α) (hzcImpl α) (hlq α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => (P α).of_applyInProof h η j μ - θ) = b →
        ∀ minInProof_12 : NeZeroFamZModCellData w sc (q α) b, ResidueFamilyEstimates.NeZeroSubmoduleZModData minInProof_12 →
          CondSuccCondition (univCard θ (s.ζ α).toFamImpl) minInProof_12.toFamImpl (ResidueFamilyEstimates.oneInProof sc 4) := by
      intro b hb minInProof_12 minInProof_13
      subst hb
      exact hcc (w := w) (sc := sc) (q := q α) (q' := q' α) (Q := Q) (a := (P α).of_applyInProof h η) (θ := θ)
        hT hθ (hq' α).1 (hPowIdentity_546 α) hQx hLogLePow_12 fa isHomogeneousIdentity fr valuationBound_23 (Q₂ := Q₂) hLogPos_4 hLogIdentity_22 polynomialIdentity_43 secEqEval baseSuppIdentity ch
        (s.good α) hValueNeZero_28 minInProof_13
    exact key _ (hCardBoundEqBy α).symm (adjoinRange_26 α) (sqrtInProof_58 α)
  have hCeNonneg : 0 < ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_pos_of_pos hT0Impl _
  have hNNRealEqBy : Real.sqrt (∑ _α : σ, ResidueFamilyEstimates.oneInProof sc 4 ^ 2) = ResidueFamilyEstimates.oneInProof sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hCeNonneg.le, mul_comm]
  have hcoImpl : ResidueFamilyEstimates.oneInProof sc 4 ≤ o₁ sc := by
    show ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 5
    exact analyticAtBound coefficientNormInProof (by norm_num)
  have ltTransPolynomialIdentityLt : 3 * ResidueFamilyEstimates.oneInProof sc 4 ≤ o₁ sc := mulBoundInProof_472 hT
  have valuationAlgebraMap_5 : CondSuccCondition (univCard θ s.y) (FamImpl.productSubmodules fun α => (adjoinRange_26 α).toFamImpl)
      ((ε + o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    intro X hX
    have h1 := CondSuccCondition.univCard θ s.isOpenMemTarget X hX
    have h2 : dist ((univCard θ (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X) ((FamImpl.productSubmodules fun α => (adjoinRange_26 α).toFamImpl).Y X) ≤
        ResidueFamilyEstimates.oneInProof sc 4 * Real.sqrt (Fintype.card σ) := by
      rw [univCardEqFam θ (fun α => (s.ζ α).toFamImpl) X hX, ← hNNRealEqBy]
      exact (CondSuccCondition.productSubmodules (e := fun _ => ResidueFamilyEstimates.oneInProof sc 4) fun α => hUnivCardEqBy α) X hX
    have h3 := dist_triangle ((univCard θ s.y).Y X) ((univCard θ (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X)
      ((FamImpl.productSubmodules fun α => (adjoinRange_26 α).toFamImpl).Y X)
    have h4 : ResidueFamilyEstimates.oneInProof sc 4 * Real.sqrt (Fintype.card σ) ≤ o₁ sc * Real.sqrt (Fintype.card σ) :=
      mul_le_mul_of_nonneg_right hcoImpl (Real.sqrt_nonneg _)
    have e : (ε + o₁ sc) * Real.sqrt (Fintype.card σ) =
        ε * Real.sqrt (Fintype.card σ) + o₁ sc * Real.sqrt (Fintype.card σ) := by ring
    rw [e]
    linarith
  have hCardEqOneLeMulOfOneLeOfOneLe_4 : 1 ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le hCardIdentity_50 hz1Impl
  have hSqrtEqOneLeSqrt_4 : 1 ≤ Real.sqrt (Fintype.card σ * z) := Real.one_le_sqrt.mpr hCardEqOneLeMulOfOneLeOfOneLe_4
  have hPowEqMul_4 : Real.sqrt (Fintype.card σ * z) ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
  have hSqrtIdentity_27 : Real.sqrt (Fintype.card σ * z) ≤ S₁ := by nlinarith
  have hH : Real.log (Fintype.card (Box q)) ≤ Real.sqrt (Fintype.card σ * z) ^ 2 := by
    rw [hPowEqMul_4]; exact logLeCard_2 hqz
  have hS₁ := hAddLeFoldl.hPowBound_6
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hAddLeFoldl.hLe_9
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hToRingEquivEqBy := logBound_435 hS₁ hAddLeFoldl.hLe_9 hAddLeFoldl.hOneBound hSqrtEqOneLeSqrt_4 hSqrtIdentity_27 hOneLeExp
  have hmarkedImpl := logBound_269 hS₁ (by linarith) (le_of_eq_of_le hPowEqMul_4 submoduleFrame_2)
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * Real.sqrt (Fintype.card σ * z) * (1 + Real.log (Real.sqrt (Fintype.card σ * z) / realInProof_39)) + 1
      ≤ S₁ := by linarith
  have hD : D ≤ S / 10 ^ 9 := by linarith [hAddLeFoldl.hPowLeS]
  have logHeightLeNum := rationalPointUnivCard hAddLeFoldl θ (hOneLeExp.trans (by linarith)) hSqrtEqOneLeSqrt_4 hSqrtIdentity_27 hH hR hR' hD s.rat
  have hRationalPointUnivCard : RationalPointInProof (univCard θ s.y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S) (o + 5 * realInProof_39) :=
    rationalPoint logHeightLeNum (by linarith) le_rfl (by nlinarith)
  have hNeZeroBound_2 : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q' α) (ofApply h η P α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => min (ofApply h η P α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => ofApply h η P α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) ((1 / 2 : ℝ≥0) • (ofApply h η P α + fun m μ => min (ofApply h η P α m μ) θ))) := by
    intro Q' _ _ hQ' α
    have h1 := (hQ' α).1
    have h2 := (hQ' α).2
    show Nonempty (w.AtTopMeasureCondition sc (Q' α) ((P α).of_applyInProof h η)) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => min ((P α).of_applyInProof h η m μ) θ)) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => (P α).of_applyInProof h η m μ - θ)) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q' α) ((1 / 2 : ℝ≥0) • ((P α).of_applyInProof h η + fun m μ => min ((P α).of_applyInProof h η m μ) θ)))
    refine ⟨(hsup _ (hMatrixIdentity_10 α)).1 (Q' α) h1 h2, ?_, ?_, ?_⟩
    · rw [← hOfApplyEqMin α]; exact (hsup _ (hMatrixIdentity_78 α)).1 (Q' α) h1 h2
    · rw [← hCardBoundEqBy α]; exact (hsup _ (hMatrixIdentity_219 α)).1 (Q' α) h1 h2
    · rw [← hCardBoundEqBy_2 α]; exact (hsup _ (hMatrixIdentity_85 α)).1 (Q' α) h1 h2
  have hfc : ∀ (n : ℕ) [NeZero n], lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : NeZeroFamZModCellData w sc n (fun m μ => min (ofApply h η P α m μ) θ), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro n _ h1 h2 α
    show ∃ ζ : NeZeroFamZModCellData w sc n (fun m μ => min ((P α).of_applyInProof h η m μ) θ), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ
    rw [← hOfApplyEqMin α]
    exact (hsup _ (hMatrixIdentity_78 α)).2 n (hLogBound_56.trans h1) h2
  have hOfApplyIdentity_22 : (fun α j μ => ofApply h η P α j μ - θ) = ofApply h η (matrixInProof_194 θ P) := by
    funext α
    exact (hCardBoundEqBy α).symm
  have hAlgebraMapIffValuation : ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_194 θ P)) (univCard θ s.y) lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
    intro δ hδ
    have h1 := hca (w := w) (sc := sc) (σ := σ) (q := q) (p := ofApply h η P) (lo := lo) (U := U) (δ := δ) (θ := θ)
      hT cardInProof_130 hU hθ hLogEqBy_206 hLogIdentity_93 s.y hNeZeroBound_2 hfc hδ
    rw [hOfApplyIdentity_22] at h1
    exact artinLSeriesAct le_rfl (by linarith) h1
  exact ⟨{ ζ := adjoinRange_26, good := sqrtInProof_58, y := univCard θ s.y, rat := hRationalPointUnivCard, isOpenMemTarget := valuationAlgebraMap_5 }, rfl, hAlgebraMapIffValuation⟩

end ArtinLSeries.BoxShearEstimates
