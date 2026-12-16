module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxProfiles.RationalPointProperty.RationalPointSetoid2
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.RationalPointApproximation.BoxShearEstimates.SubmoduleBound
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.ResidueBoxProfiles.RationalPointProperty.PowBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.CardEqZeroIffEnvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.SetoidSizeCarrier

def NeZeroCondition_2 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q Q₂ : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → h * sc.T ^ 2 * Q₂ ≤ Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup →
    Real.log FixMemMvPolynomialSymplecticGroup ≤ US → 2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → envInProof ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      Le zMod_2 (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (C * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) ∧
      Le (fun a d => zMod_2 a (-d)) (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (C * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

section Aux

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem actInProof_27 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : FamImpl w Γ}
    {y y' : FamImpl w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X modInProof => ?_⟩
  rw [← hy X]
  exact (h2 A X modInProof).trans hδ

private theorem actInProof_11 {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    {act : BoxShearEstimates.Box Q → BoxShearEstimates.Box q → BoxShearEstimates.Box Q} {ξ : FamImpl w (BoxShearEstimates.Box Q)} {y : FamImpl w (BoxShearEstimates.Box q)} :
    Le act ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => act (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

private theorem coeffCondition_63 {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {R R' o o' : ℝ} (h : CoeffCondition_3 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : CoeffCondition_3 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem subfieldZMod_2 {Γ : Type} [Fintype Γ] : RationalPointInProof (FamilyOperations.aevalIff : FamImpl w Γ) 0 0 0 :=
  fun _ _ => ⟨0, IsRat.aevalIff w.bGt, by simp [FamilyOperations.aevalIff]⟩


private theorem zModGt_100 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ}
    {r : ℕ} {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂] (v : SpecAlgebraicClosureCarrier) (kInProof : 0 < artinLSeriesCutOutInWeight_2 β r)
    (Y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q))
    (g : BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂) → BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂))
    (hg : Function.Injective g) (hρ : (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r ≤ sc.T) (hQ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q)
    (hq : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (q : ℝ)) + Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun a d => zMod_2 a (g d)) (setoidInProof (β := β) v Q Y)
      (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (ResidueFamilyEstimates.oneInProof sc 5) := by
  have hcoordEach_2 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.tEqLeSelfPowLe; positivity
  have hE := ShiftedCoefficientFamilies.zModGt_26 (w := w) (q := fun _ : SubringOrderExponentTestData Φ β r => q) (q' := fun _ => Q) hscImpl v
    (2 * r : ℝ≥0) (by push_cast; exact hρ) (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) Y) (fun γ => ShiftedCoefficientFamilies.lift (g γ))
    (fun γ α => by
      have hvImpl : ((g γ α).val : ℝ) ≤ Q₂ := by exact_mod_cast (ZMod.val_lt (g γ α)).le
      have habs : (|(ShiftedCoefficientFamilies.lift (g γ) α : ℤ)| : ℝ) = ((g γ α).val : ℝ) := by
        unfold ShiftedCoefficientFamilies.lift
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]
      exact le_trans (mul_le_mul_of_nonneg_right hvImpl hcoordEach_2) hQ) hq hΓ hnm
  have hS := actSmul hE ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
  have he : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  refine actInProof_27 hS ?_ ?_ ?_
  · funext a d
    funext α
    simp [ShiftedCoefficientFamilies.zMod_23, ShiftedCoefficientFamilies.lift, zMod_2]
  · intro X
    have hinj : Function.Injective fun γ => ShiftedCoefficientFamilies.lift (g γ) := by
      intro a b hab
      apply hg
      funext α
      have h1 := congrFun hab α
      simp only [ShiftedCoefficientFamilies.lift, Nat.cast_inj] at h1
      exact ZMod.val_injective _ h1
    have hF : entropyFiltration w.A.toGaussianGeometry (fun o => ShiftedCoefficientFamilies.lift (g (X o))) = entropyFiltration w.A.toGaussianGeometry X :=
      leAntisymmSetoidBoundEq (fun ω ω' h => by show ShiftedCoefficientFamilies.lift (g (X ω)) = ShiftedCoefficientFamilies.lift (g (X ω')); rw [h]) (fun ω ω' h => hinj h)
    show ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) • ((((artinLSeriesCutOutInWeight β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0)) •
      entropyFiltration w.A.toGaussianGeometry fun o => ShiftedCoefficientFamilies.lift (g (X o))) = (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X
    rw [smul_smul, hF]
    congr 1
    have hNeInProof : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) ≠ 0 := by exact_mod_cast kInProof.ne'
    rw [show ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0) = (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) by simp [artinLSeriesCutOutInWeight_2]]
    exact inv_mul_cancel₀ hNeInProof
  · have algebraMapInProof_148 : ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by exact_mod_cast kInProof
      push_cast
      exact inv_le_one_of_one_le₀ this
    calc (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 * ResidueFamilyEstimates.oneInProof sc 5 :=
          mul_le_mul_of_nonneg_right algebraMapInProof_148 he
      _ = ResidueFamilyEstimates.oneInProof sc 5 := one_mul _

end Aux


set_option maxHeartbeats 800000 in
theorem cardIsEmpty : NeZeroCondition_2 := by
  refine ⟨4000, 300, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q Q₂ _ _ _ R₀ hN hR hOneLeMul_3 hQ hClog hLogEqLogLeLog_3 boxInProof_33 hzcImpl sqrtInProof_28 sqrtInProof_27
    hR₁ hR₂ J
  by_cases hM0Impl : Fintype.card (SubringOrderExponentTestData Φ β r) = 0
  · have : IsEmpty (SubringOrderExponentTestData Φ β r) := Fintype.card_eq_zero_iff.mp hM0Impl
    rw [hM0Impl, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · exact actInProof_11 (σ := SubringOrderExponentTestData Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
    · exact actInProof_11 (σ := SubringOrderExponentTestData Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
        (act := fun a d => zMod_2 a (-d))
  have hM1 : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0Impl
  have hE := hR.env
  have kInProof : 0 < artinLSeriesCutOutInWeight_2 β r := by
    have := hN.hOneLeR
    unfold artinLSeriesCutOutInWeight_2
    omega
  set t : ℝ≥0 := Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) with adicAbvAddLeMax_2
  obtain ⟨hPowLeT_3, hPowEqLeTrans_32, intermediateFieldInProof_131, hG3⟩ := powLeC hE.subfieldIdentity_2.1 hE.maxBound hE.hPowBound_5
  obtain ⟨hu0, hCoeffIdentity_3, logNumberField_3, hIdealGtElim⟩ := powIdentity_150 hE.subfieldIdentity_2.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hPowLeT_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hIndepGt := sc.maxBound
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans hIndepGt
  have hG0Impl : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos hG1Impl
  have hPowEqLeSelfPow_22 : sc.T ≤ sc.G ^ 2 := hIndepGt.trans (le_self_pow₀ hG1Impl (by norm_num))
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  have boundedDegree_139 : M ≤ u := hE.hCardLePow
  have hLogLePow_14 : M ≤ sc.T := boundedDegree_139.trans logNumberField_3
  have hMaxEqLeMaxRight_2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hLogEqLogLeLog_4 : Real.log FixMemMvPolynomialSymplecticGroup ≤ u := hLogEqLogLeLog_3.trans hR.hUSLePow
  have hLogIdentity_22 : Real.log Q₂ ≤ u := sqrtInProof_27.trans hR.hUSLePow
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by
    have hF : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 := by
      have h1 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight β r + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (artinLSeriesCutOutInWeight β r)]
      have h3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right hF hQPos.le
      _ ≤ FixMemMvPolynomialSymplecticGroup := hOneLeMul_3
  have hLogLePow_12 : Real.log Q ≤ u := (Real.log_le_log hQPos hLeTransIdentity_37).trans hLogEqLogLeLog_4
  have hcard : Real.log (Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) = M * Real.log Q₂ := by
    rw [show Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂) = Q₂ ^ Fintype.card (SubringOrderExponentTestData Φ β r) by
      simp [BoxShearEstimates.Box, Fintype.card_pi, ZMod.card, Finset.prod_const]]
    rw [Nat.cast_pow, Real.log_pow]
  have hLogEqBy_33 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL hMaxEqLeMaxRight_2).trans (mul_le_mul_of_nonneg_right boundedDegree_139 hu0)
  have hPowEqMulLeMul_7 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul logNumberField_3 logNumberField_3 hu0 hT0Impl.le
  have hprodImpl : ∀ n : ℕ, Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.hValuePos
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hByIdentity_125 : (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have h1 : 60 * (r : ℝ) / β ≤ artinLSeriesCutOutInWeight β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.hLe_12 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have hValueNonneg_67 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.hLe_21
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.hLe_12]
    linarith only [h1, h2]
  have hPowBound_3 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [hValueNonneg_67]) (by norm_num)) hE.hPowBound_10
  have hRStrictBound : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have realInProof_71 : (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r ≤ sc.T := by
    have hLeTransIdentity_8 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ Θ := hR.realInProof_8
    have h3 := mul_le_mul_of_nonneg_right hValueNonneg_67 (by linarith only [hValueNonneg_67] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [hLeTransIdentity_8, h3, e, hPowBound_3, hByIdentity_125, hValueNonneg_67]
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hRStrictBound]; linarith only [hByIdentity_125, hr1]
  have hExpEqMinLeRight : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ sc.T := by rw [hRStrictBound]; exact realInProof_71
  have hMulEqMulNonneg_3 : 0 < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
    unfold artinLSeriesCutOutInWeight_3; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [adicAbvAddLeMax_2]; exact Real.toNNReal_pos.mpr hMulEqMulNonneg_3
  have normAddLe : (t : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := Real.coe_toNNReal _ hMulEqMulNonneg_3.le
  have hPowEqLeTrans_30 : sc.T ≤ (t : ℝ) := by
    rw [normAddLe]
    refine intermediateFieldInProof_131.trans ?_
    unfold artinLSeriesCutOutInWeight_3
    have := hN.h_pos
    nlinarith only [algebraMapInProof_148, this]
  have hMulBoundIdentity : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hValuationEqBy : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [normAddLe]; exact hMulEqMulNonneg_3), normAddLe]
    have e : sc.G ^ 2 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := (one_div_le_one_div_of_le hT0Impl hPowEqLeTrans_30).trans hMulBoundIdentity
  have hLogLeS_2 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hG0Impl).trans (by linarith only)
  have hPowEqFieldSimp_4 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have monicInProof_37 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [hPowEqFieldSimp_4]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hIndepGt (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [hLogLeS_2]
  have hL0Impl : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [hPowEqFieldSimp_4]
    exact one_le_mul_of_one_le_of_one_le coefficientNormInProof (one_le_pow₀ hG1Impl)
  have hQ₂ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q :=
    calc (Q₂ : ℝ) * sc.T ^ 4 = sc.T ^ 2 * (sc.T ^ 2 * Q₂) := by ring
      _ ≤ h * (sc.T ^ 2 * Q₂) := mul_le_mul_of_nonneg_right hPowEqLeTrans_32 (by positivity)
      _ = h * sc.T ^ 2 * Q₂ := by ring
      _ ≤ Q := hQ
  have hq : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) + Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [hprodImpl, hprodImpl, hCoeffIdentity_3]
    linarith only [hLogEqBy_33 hLogEqLogLeLog_4, hLogEqBy_33 hLogLePow_12, hIdealGtElim]
  have hΓ : Real.log (Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [hcard, hCoeffIdentity_3]
    linarith only [hLogEqBy_33 hLogIdentity_22, hIdealGtElim, mul_nonneg hu0 hu0]
  obtain ⟨hBox_28, hBox_31, hBox_34, hBox_30, hBox_32⟩ := addLePow_39 (T := sc.T) (G := sc.G) (M := M) (ρ := (artinLSeriesCutOutInWeight_2 β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) hPowLeT_3 hG3 hIndepGt hMaxEqLeMaxRight_2 hLogLePow_14 algebraMapInProof_148 hExpEqMinLeRight hL0Impl monicInProof_37
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, hBDistinct_2, hLogNonneg_8⟩ := logNonneg_33 (T := sc.T) (G := sc.G) (M := M) (ρ := (artinLSeriesCutOutInWeight_2 β r : ℝ))
    hPowLeT_3 hG3 hIndepGt hMaxEqLeMaxRight_2 hLogLePow_14 algebraMapInProof_148 hExpEqMinLeRight hK
  have he2Impl : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.addLeLog.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num)))
  obtain ⟨hPowBoundValuePos_2, hPowBoundValuePos⟩ := powBoundInProof_487 (M := M) hPowLeT_3 hG3 hIndepGt hLogLePow_14 sc.valuePos.le he2Impl
  have hr : FamilyOperations.ElimBoundHRData (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ hG1Impl (show 20 ≠ 0 by norm_num), hPowLeT_3, hIndepGt]
    · linarith only [le_self_pow₀ hG1Impl (show 2 ≠ 0 by norm_num), hPowLeT_3, hIndepGt]
    · exact pow_le_pow_right₀ hG1Impl (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ hG1Impl (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ hG1Impl
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hE.hPowBound_16
  have hpi := rationalPointGtCard (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ hG1Impl (show 3 ≠ 0 by norm_num), hPowLeT_3, hIndepGt])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hE.hPowBound_16) hK0 hBox_31 hBDistinct_2 le_rfl
  have hZModEqValuationSubring : ∀ i : Fin 3, CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (R₀ / t) (3 * ResidueFamilyEstimates.oneInProof sc 5) := by
    intro i
    have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) ≤ sc.T ^ 2 := by
      rw [hprodImpl]; exact (hLogEqBy_33 hLogEqLogLeLog_4).trans hPowEqMulLeMul_7
    have hl := ArtinLSeries.CutOutInWeightImpl.CoeInvBoxTheory.rationalPointSetoid hr (some (onePointZMod_3 i)) Q (Y := FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (σ := sc.T) hN.hOneLeR coefficientNormInProof hPowEqLeSelfPow_22 hH (hExpEqMinLeRight.trans hPowEqLeSelfPow_22) hBox_28 hBox_34 hLogNonneg_8 hpi
    exact coeffCondition_63 (ArtinLSeries.BoxShearEstimates.coeffCondition_7 hl) (fun _ => rfl) (hBox_30.trans hValuationEqBy)
      (by linarith only [hPowBoundValuePos_2, hMulBoundIdentity])
  have hMonoIdentity_9 : CoeffCondition_3 (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (R₀ / t) (3 * ResidueFamilyEstimates.oneInProof sc 5) := by
    have hH : ∀ X : MixedSampleSpace → BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂), IsUniformLocal X →
        H (fun o => id (X o)) ≤ sc.T ^ 2 := by
      intro X hX
      have h1 : H X ≤ Real.log (Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.logBound_28 hX.1
      rw [hcard] at h1
      exact h1.trans ((hLogEqBy_33 hLogIdentity_22).trans hPowEqMulLeMul_7)
    have hz := FamilyOperations.rationalPointLog hr (1 : ℝ≥0) (by simp only [NNReal.coe_one]; exact one_le_pow₀ hG1Impl)
      (id : BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂) → _) coefficientNormInProof hPowEqLeSelfPow_22 hH (by positivity) (by positivity)
      (subfieldZMod_2 (w := w))
    refine coeffCondition_63 (ArtinLSeries.BoxShearEstimates.coeffCondition_7 hz) (fun X => xIdentity _) ?_ ?_
    · have := hBox_32.trans hValuationEqBy
      simp only [NNReal.coe_one]
      linarith only [this]
    · simp only [NNReal.coe_one]
      linarith only [hPowBoundValuePos, hMulBoundIdentity]
  have he : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl.le _
  have key : ∀ g : BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂) → BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂),
      Function.Injective g →
      Le (fun a d => zMod_2 a (g d)) (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂))
        (300 * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
    intro g hg
    have hValueNeZero_21 : ∀ i : Fin 3, Le (fun a d => zMod_2 a (g d))
        (setoidInProof (β := β) (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (ResidueFamilyEstimates.oneInProof sc 5) := fun i =>
      zModGt_100 hE.subfieldIdentity_2 _ kInProof _ g hg realInProof_71 hQ₂ hq hΓ hE.hCardLePow
    have hc := actInProof_7 injectiveInProof_13 gcdCondition (by norm_num) ht (R := R₀) (R' := R₀)
      (ξ := fun i => setoidInProof (β := β) (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (y := fun _ => (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂))) hValueNeZero_21 hZModEqValuationSubring (fun _ => hMonoIdentity_9)
    have hn := addGt_10 injectiveInProof_13 gcdCondition (by norm_num) ht
      (R := R₀) (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) hMonoIdentity_9
    have hfin := actInProof_2 hc hn
    refine actInProof hfin ?_
    have hsq : 1 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hM1
    have hmarkedImpl : (100 : ℝ) / t ≤ 100 * ResidueFamilyEstimates.oneInProof sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    have memComplSingletonIff_2 : (22 : ℝ) / t ≤ 22 * ResidueFamilyEstimates.oneInProof sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    calc ResidueFamilyEstimates.oneInProof sc 5 + 20 * (3 * ResidueFamilyEstimates.oneInProof sc 5) + 100 / (t : ℝ) + 2 * (2 * (3 * ResidueFamilyEstimates.oneInProof sc 5) + 22 / (t : ℝ))
        ≤ 300 * ResidueFamilyEstimates.oneInProof sc 5 * 1 := by linarith
      _ ≤ 300 * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by gcongr
  exact ⟨key id Function.injective_id, key (fun d => -d) neg_injective⟩

end ArtinLSeries.CutOutInWeightImpl.CardEqZeroIffEnvTheory
