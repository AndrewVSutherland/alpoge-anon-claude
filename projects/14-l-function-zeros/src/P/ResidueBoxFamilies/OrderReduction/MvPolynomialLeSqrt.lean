module

public import P.ResidueBoxFamilies.OrderReduction.SupportMonomialLeLog
public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix5
public import P.ResidueBoxFamilies.OrderReduction.RIsCoprimeIffGcdEqOne
public import P.ResidueBoxFamilies.OrderReduction.FamBoxBound
public import P.ResidueBoxFamilies.OrderReduction.ArtinLSeries3
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.RationalPointApproximation.FamilyOperations.DistLeMul
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.SqrtEqZeroNodesTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.BoxShearEstimates

theorem xLeSqrt_6 (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero'.mpr h.le]
    nlinarith

theorem xLeSqrt_4 {x z r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ 2 ≤ z + r ^ 2) :
    x ≤ Real.sqrt z + r := by
  have h0 := Real.sqrt_nonneg z
  have h1 := xLeSqrt_6 z
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (add_nonneg h0 hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0 hr])

theorem sqrtLeAdd_3 {x y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (h : x ≤ y ^ 2 + r ^ 2) :
    Real.sqrt x ≤ y + r := by
  rw [← Real.sqrt_sq (add_nonneg hy hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hy hr])

theorem distBound_74 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (x y : w.A.M.F) : radius x ≤ radius y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0, dist_comm x y]

theorem coeffCondition_16 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R o o' : ℝ} (h : CoeffCondition_3 y R o)
    (ho : o ≤ o') : CoeffCondition_3 y R o' := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

theorem famProductSubmodules_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {TrdegOverCondition : σ → ℕ} [∀ α, NeZero (TrdegOverCondition α)] {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, NeZeroFamZModCellData w sc (TrdegOverCondition α) (p' α)}
    (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α)) {E : MixedSampleSpace → ∀ α, ZMod (TrdegOverCondition α)} (hE : IsUniformLocal E) :
    |radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y E) ^ 2 - ∑ α, rangeIoi sc.n (p' α) (p' α)| ≤
      Fintype.card σ * (1 / sc.T) := by
  have hDs := (iffCardSubmoduleIndep (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ submoduleMatrix_14 w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toFamImpl.fix _ (hDs.1 α), (ζ α).toFamImpl.mean _ (hDs.1 α)⟩
  have hZ2 : radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y E) ^ 2 = ∑ α, radius ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact InvLeInvMulLtMulTheory.matrixIdentity_82 hDs.2 mZ mZ
  rw [hZ2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => (hζ α).powEqFinrank _ (hDs.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem matrixLeMul_4 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {a : ℕ} (ha : a ≤ 2) (q : σ → ℕ) (α : σ) : e.matrixInProof_10 a q α ≤ 2 * q α := by
  unfold InjectiveElimCondition.matrixInProof_10
  split
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · omega

theorem cardBound_152 {σ Pl rInProof_4 : Type} [Fintype σ] [Fintype Pl] (e : InjectiveElimCondition Pl rInProof_4 σ) :
    2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
  have h := Fintype.card_le_of_injective (fun p : Pl × Fin 2 => e (Sum.inl p))
    (fun p p' h => Sum.inl_injective (e.injective h))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have h' : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
  exact_mod_cast h'

theorem powBoundInProof_523 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hderivPowAt : (10 : ℝ) ^ 8 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hmarkedImpl : (100 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h' : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 8) = (100 : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h']
    exact Real.rpow_le_rpow (by positivity) hderivPowAt (by norm_num)
  have hsplit : sc.T ^ (-(1 / 4 : ℝ)) = sc.T ^ (1 / 4 : ℝ) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl]
    norm_num
  have hexpImpl : sc.T ^ (-(1 / 4 : ℝ)) ≤ o₁ sc := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hpos : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

theorem sqrtBound_33 {J ϖ : ℝ} (hJImpl : 4 ≤ J) (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (hValueNeZero_16 : 0 ≤ ϖ) :
    ϖ ≤ 2 * Real.sqrt ϖ := by
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < J)
  have h1 : ϖ ^ 2 ≤ 10 := by
    rw [hϖ, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : ϖ ≤ 4 := by nlinarith
  have hs := Real.sq_sqrt hValueNeZero_16
  have hs0 := Real.sqrt_nonneg ϖ
  have hs2Impl : Real.sqrt ϖ ≤ 2 := by nlinarith
  nlinarith

theorem sqrtLeX_2 {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hx
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

theorem mvPolynomialLeSqrt {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {σ Pl rInProof_4 : Type} [Fintype σ]
    [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {D R o ε realInProof_39 : ℝ} (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (ht : sc.T ≤ (t : ℝ))
    (realInProof_76 : (1 : ℝ) ≤ Fintype.card σ) (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hδr : realInProof_39 ≤ (sc.T)⁻¹)
    (s : mvPolynomialInProof_2 w sc h η (matrixInProof_118 A f) q D R o ε) (X₀ : MixedSampleSpace → Box q) (hValuationIdentity_3 : IsUniformLocal X₀) (mvPolynomialInProof_7 : Fin k → w.A.M.F)
    (distMvPolynomial : ∀ v, dist (mvPolynomialInProof_7 v) (t • (e.famBox_2 (ν v) s.y).Y X₀) ≤ t * (o + 3 * realInProof_39) + 4) (v : Fin k) :
    radius (mvPolynomialInProof_7 v) ≤ t * (Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) +
      (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)) := by
  have hT : ResidueFamilyEstimates.TendstoNhdsCondition sc := hH.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have ht0Impl : (0 : ℝ) < t := by linarith
  have hOneLeSM : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt realInProof_76
  have hSqrtEqCard : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with hs2Impl
  have hRInProof_3 : 0 ≤ s2 := by positivity
  have hPowIdentity_241 : s2 ^ 2 = sc.T⁻¹ := by
    rw [hs2Impl, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num [Real.rpow_neg_one]
  have hmarkedImpl : 100 * s2 ≤ o₁ sc := powBoundInProof_523 hT
  have hUnfoldIdentity_18 : 0 ≤ o₁ sc := by unfold o₁ ResidueFamilyEstimates.oneInProof; positivity
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := mulBoundInProof_76 hT le_rfl
  have hAlgOfSizeIdentity : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hT0Impl ht
  have httImpl : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ ht0Impl.ne'
  have hSqrtIdentity_18 : Real.sqrt (Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [cardBound_152 e, (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)])
  have hSqrtEqMulNonneg : BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f)) =
      ∑ α, rangeIoi sc.n ((matrixInProof_118 A f α).of_applyInProof h η) ((matrixInProof_118 A f α).of_applyInProof h η) := rfl
  have hFamBound : ∀ X : MixedSampleSpace → Box q, IsUniformLocal X → radius ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y X) ≤
      Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    intro X hX
    have h1 := (abs_le.1 (SqrtEqZeroNodesTheory.famProductSubmodules_4 s.good hX)).2
    apply SqrtEqZeroNodesTheory.xLeSqrt_4 (valueNonneg _) (by positivity)
    rw [mul_pow, hSqrtEqCard, hPowIdentity_241, hSqrtEqMulNonneg]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  have hX' : IsUniformLocal fun o => e.mvPolynomialDvdAeval (ν v) (X₀ o) := comapGt (e.submoduleCondition_3 (ν v)) X₀ hValuationIdentity_3
  have logHeightInProof_10 : radius (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 (ν v) (X₀ o)) ≤
      Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    have hLoc : Loc (fun o => e.boxInProof_7 (ν v) (X₀ o)) := hValuationIdentity_3.1.comp (e.boxInProof_7 (ν v))
    have hsq := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hLoc
    have hv0Impl : (0 : ℤ) ≤ ν v := by have := (hH.nodes v).1; omega
    have hHImpl := e.cardBound_126 hv0Impl (hH.nodes v).2 hH.powBoundInProof_9 X₀ hValuationIdentity_3 hH.completionIdentity
    rw [← hH.hPowEqLog_2] at hHImpl
    have h0 := valueNonneg (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 (ν v) (X₀ o))
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hH.hValueNonneg_7, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    exact hHImpl
  have hL : radius ((e.famBox_2 (ν v) s.y).Y X₀) ≤
      radius (s.y.Y fun o => e.mvPolynomialDvdAeval (ν v) (X₀ o)) + Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    change radius (s.y.Y (fun o => e.mvPolynomialDvdAeval (ν v) (X₀ o)) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 (ν v) (X₀ o)) ≤ _
    refine (InjInjectivePadicValNatData.spanLeCard _ _).trans ?_
    rw [valuationIdentity_3]
    simp only [NNReal.coe_one, one_mul]
    linarith
  have hN := SqrtEqZeroNodesTheory.distBound_74 (s.y.Y fun o => e.mvPolynomialDvdAeval (ν v) (X₀ o))
    ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y fun o => e.mvPolynomialDvdAeval (ν v) (X₀ o))
  have valuationAlgebraMap_5 := s.isOpenMemTarget _ hX'
  have hpi := hFamBound _ hX'
  have hz := SqrtEqZeroNodesTheory.distBound_74 (mvPolynomialInProof_7 v) (t • (e.famBox_2 (ν v) s.y).Y X₀)
  rw [valuationIdentity_3] at hz
  have hDistEqBy_19 := distMvPolynomial v
  have hValueNonnegIdentity_15 := valueNonneg ((e.famBox_2 (ν v) s.y).Y X₀)
  have hbound : radius ((e.famBox_2 (ν v) s.y).Y X₀) ≤
      Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 +
        ε * Real.sqrt (Fintype.card σ : ℝ) + Real.sqrt (Fintype.card σ : ℝ) * ϖ := by
    have := mul_le_mul_of_nonneg_right hSqrtIdentity_18 hH.hValueNonneg_7
    linarith
  have hkeyImpl : Real.sqrt (Fintype.card σ : ℝ) * s2 + o + 3 * realInProof_39 + 4 * (t : ℝ)⁻¹ ≤
      o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := by
    have e1 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have e2 : o₁ sc ≤ o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := le_mul_of_one_le_right hUnfoldIdentity_18 hOneLeSM
    have e3Impl : o ≤ s2 := ho
    linarith
  have hAlgebraMapNeMapNeZero_9 : 0 ≤ ϖ * Real.sqrt (Fintype.card σ : ℝ) := mul_nonneg hH.hValueNonneg_7 (Real.sqrt_nonneg _)
  have ht1Impl := mul_le_mul_of_nonneg_left hbound ht0Impl.le
  have ht2Impl := mul_le_mul_of_nonneg_left hkeyImpl ht0Impl.le
  have addBound_7 : (t : ℝ) * (ϖ * Real.sqrt (Fintype.card σ : ℝ)) ≥ 0 := mul_nonneg ht0Impl.le hAlgebraMapNeMapNeZero_9
  have h4 : (t : ℝ) * (4 * (t : ℝ)⁻¹) = 4 := by rw [mul_left_comm, httImpl, mul_one]
  linarith only [hz, hDistEqBy_19, ht1Impl, ht2Impl, addBound_7, h4]


end ArtinLSeries.BoxShearEstimates.SqrtEqZeroNodesTheory
