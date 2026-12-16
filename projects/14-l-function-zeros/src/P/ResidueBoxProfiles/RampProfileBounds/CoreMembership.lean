module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
import P.ResidueBoxProfiles.RampProfileBounds.SubalgebraLeCard
import P.ResidueBoxProfiles.RampProfileBounds.RangeIdentityBound
import P.ResidueBoxProfiles.ScaleIndicatorProfiles.DistLeMul
import P.WittLinearExtension.TeichmullerFibres.AddIdentity
import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition
import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

private theorem measurableCondition_13 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition m b) (hmn : m ≤ n) :
    ZeroFreeHalfPlane.MeasurableCondition n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

private def zMod_206 (q m : ℕ) : (Unit × Fin (m + 1) → ZMod q) ≃ (Fin (m + 1) → ZMod q) where
  toFun x l := x ((), l)
  invFun y u := y u.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem idealInclusionEqU (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : SpecAlgebraicClosureCarrier, s.idealInclusion p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [SpecAlgebraicClosureCarrier.idealInclusion]⟩

private theorem idealInclusionDistinct {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    SpecAlgebraicClosureCarrier.idealInclusion p (some x) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem injectiveGtIdealInclusion {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion p (some (onePointZMod_3 v)) := by
  intro a b hab
  have hsmImpl : ∀ a b : Fin 3, |onePointZMod_3 b - onePointZMod_3 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, onePointZMod_3 b - onePointZMod_3 a = 0 → a = b := by decide
  by_contra hNeInProof
  exact idealInclusionDistinct hp (fun h => hNeInProof (hinj a b h)) (hsmImpl a b) hab

private theorem matrixCore_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → FinSignTypeAttributeData m)
    (E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : SpecAlgebraicClosureCarrier) :
    ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E v = coneRev (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold ShiftedCoefficientFamilies.coreInProof_5
  rw [dif_pos hP, Finset.univ_unique]
  exact spanIdentity_8 _ _

private theorem matrixMulVec_3 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0) (fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => dotProductInProof h η β r k₀ i (b.2 : ℕ)) () =
      GaloisConjugateShifts.artinLSeries_2 (artinLSeriesCutOutInWeight β r) ((matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η)
        ((countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((artinLSeriesCutOutInWeight β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [ShiftedCoefficientFamilies.mulVecInProof, dotProductInProof, matrixInProof_329, MatrixInProof.of_applyInProof, GaloisConjugateShifts.artinLSeries_2, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem coneRevIdentity_15 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n m : ℕ} {a : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a) (g : mixedRenamingGroup) {E : MixedSampleSpace → Fin (m + 1) → ZMod (p ^ n)}
    (hE : IsUniformLocal E) (u : SpecAlgebraicClosureCarrier) : g • coneRev S n a E u = coneRev S n a (moveVar g E) u := by
  cases u with
  | none => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S (fun i => ha _)).eqv g E hE
  | some v => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).eqv g _ (PrimeCharPCondition_5.aevalIdentityGt hE _)

theorem coreMembership : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      DistSubmoduleCondition (ResidueFamilyEstimates.oneInProof sc 1) (coreInProof_34 h η β r k₀ w sc.n i P)
              (fun E => (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ •
                ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun _ : Unit => toNNRealOfApply h η β r k₀ i) E (some 0)) ∧
        DistSubmoduleCondition (ResidueFamilyEstimates.oneInProof sc 1) (coreInProof_34 h η β r k₀ w sc.n i P)
          (fun E => ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun _ : Unit => fun _ => matrixOfApply_4 h η r k₀) E (some 0)) ∧
        Eqv (coreInProof_34 h η β r k₀ w sc.n i P) ∧
        (∀ E, IsUniformLocal E → IsFixedByStabilizer E (coreInProof_34 h η β r k₀ w sc.n i P E)) := by
  classical
  obtain ⟨c, hc⟩ := HPosCoeInvTheory.subalgebraLeCard
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U envInProof US zc hN isLtInProof_6 P hP i
  obtain ⟨hLogEqBy_2, hLogEqBy_11, hIooIdentity, asIdealInProof_4, hErrBound⟩ := hc hN isLtInProof_6 P hP
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := isLtInProof_6.r_le
  obtain ⟨L, lamInProof_78, -, hderivLift, hLbImpl, hLc, finrankLog_3, flipCondition_12, hFlipConditionBound, hMc, hc₀, polynomialInProof_121⟩ :=
    existsPolynomialMatrix hN (p := (P : ℕ)) (n := sc.n) hLogEqBy_2 hLogEqBy_11 hrn le_rfl hIooIdentity i
  have algebraMapInProof_148 : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; have := hN.hOneLeR; omega
  have hρ : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by exact_mod_cast algebraMapInProof_148
  have haW : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; have := hN.h_pos; positivity
  have hL1Impl : L.a = rangeIdentity_4 h β r * ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, rangeIdentity_4,
      Real.coe_toNNReal _ (mul_nonneg haW.le hρ.le), lamInProof_78]
    field_simp
  have hDivEqMulInvIdentity : ((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    unfold rangeIdentity_4
    exact (Real.toNNReal_pos.2 (mul_pos haW hρ)).ne'
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → SpecAlgebraicClosureCarrier := fun u =>
    if hu : ∃ v : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v)) = u then some (onePointZMod_3 hu.choose)
    else (idealInclusionEqU (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).idealInclusion (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (idealInclusionEqU (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (injectiveGtIdealInclusion naturalInProof_35)]
    simp
  have hHNcard : MeasurableConditionCondition sc.n (GaloisConjugateShifts.artinLSeries_2 (artinLSeriesCutOutInWeight β r) L.b L.c) := fun l =>
    measurableCondition_13 (GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory.measurableCondition_15 L.measurableConditionPolynomial_2 L.measurableConditionPolynomial l) (by rw [hderivLift]; exact hrn)
  have hHSMul : MeasurableConditionCondition sc.n ((L.a : ℝ≥0) • GaloisConjugateShifts.artinLSeries_2 (artinLSeriesCutOutInWeight β r) L.b L.c) := fun l =>
    GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory.measurableCondition_11 (hHNcard l) L.a
  have hSubmoduleZMod_7 : ∀ E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      IsUniformLocal fun o l => E o ((), l) :=
    fun E hE => hE.comp (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (zMod_206 ((P : ℕ) ^ sc.n) (artinLSeriesCutOutInWeight β r)))
  have hSLeUniv : ∀ E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      coreInProof_34 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ •
        IndicatorProfiles.coneRevIdealInclusion (w.sys P naturalInProof_35) L (artinLSeriesCutOutInWeight β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) (some 0) := by
    intro E hE
    have hZImpl := hSubmoduleZMod_7 E hE
    have hptImpl : ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (0, 1) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0) := by
      simp [ShiftedCoefficientFamilies.onePointZMod_21, SpecAlgebraicClosureCarrier.idealInclusion]
    unfold coreInProof_34 IndicatorProfiles.coneRevIdealInclusion
    rw [hptImpl]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹)) ?_
    refine DupNamespaceIsDenseTheory.memMapInvFunEq _ (fun u hu => ?_) _
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ v' : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v')) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v)) :=
      ⟨v, rfl⟩
    have hIdealInclusionEqDifPos : ℓ (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v))) = some (onePointZMod_3 hex.choose) := dif_pos hex
    simp only [ShiftedCoefficientFamilies.onePointZMod_20, RadialMetricAction.boxEqTop]
    rw [dif_pos hex, hIdealInclusionEqDifPos, coneRevEq (w.sys P naturalInProof_35) hHNcard L.a hZImpl, matrixCore_3 P naturalInProof_35, matrixMulVec_3 hN.hOneLeR,
      ← hLbImpl, ← hLc, hL1Impl]
  have key : ∀ FlipCondition : FinSignTypeAttributeData (artinLSeriesCutOutInWeight β r), MeasurableConditionCondition sc.n FlipCondition →
      (∀ l j μ, μ ∈ IndicatorProfiles.artinLSeries_5 L.a → IndicatorProfiles.indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) L.a L.b L.c l j μ ≤ FlipCondition l j μ) →
      (∀ l j μ, μ ∉ IndicatorProfiles.artinLSeries_5 L.a → FlipCondition l j μ = FlipCondition 0 j μ) →
      (∀ j μ, μ ∉ IndicatorProfiles.artinLSeries_5 L.a → j < L.polynomialInProof_4 → L.c 0 μ ≠ 0 →
        3 * (L.a : ℝ) * ((2 * r : ℝ) + artinLSeriesCutOutInWeight β r / 2) + μ * artinLSeriesCutOutInWeight β r / 2 ≤ FlipCondition 0 j μ) →
      ∀ E E' : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (pairVariables E E') →
        dist (coreInProof_34 h η β r k₀ w sc.n i P (fun ω => E ω + E' ω) ⊞₂
            (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ • coneRev (w.sys P naturalInProof_35) sc.n FlipCondition (fun o l => E' o ((), l)) (some 0))
          (coreInProof_34 h η β r k₀ w sc.n i P E ⊞₂
            (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ • coneRev (w.sys P naturalInProof_35) sc.n FlipCondition (fun o l => E' o ((), l)) (some 0)) ≤
          ResidueFamilyEstimates.oneInProof sc 1 := by
    intro FlipCondition flipCondition_16 hhi hcst hlowImpl E E' hEE
    rw [hSLeUniv _ (ExportDependsOnTheory.submoduleSubmoduleHA (IndepIsDenseTheory.addGt_2 hEE)), hSLeUniv _ (ExportDependsOnTheory.submoduleSubmoduleHA hEE),
      ← RadialMetricAction.boxIdentity, ← RadialMetricAction.boxIdentity, RadialMetricAction.distIdentity, dist_comm]
    have hZZ : IsUniformLocal fun ω => ((fun l => E ω ((), l)), (fun l => E' ω ((), l))) :=
      IndepIsDenseTheory.indHf hEE (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (zMod_206 _ _))
        (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (zMod_206 _ _))
    have hordImpl := IndicatorProfiles.distLeMul_67 (w.sys P naturalInProof_35) w.fueterPolyaConjectureStatement sc.nBound naturalInProof_35 asIdealInProof_4 L hNcard ℓ hℓ hZZ finrankLog_3 flipCondition_16 hhi hcst
      hc₀ hlowImpl (some 0)
    calc _ ≤ (((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n)) :=
          mul_le_mul_of_nonneg_left hordImpl (NNReal.coe_nonneg _)
      _ ≤ ResidueFamilyEstimates.oneInProof sc 1 := hErrBound
  have eqvInProof_55 : Eqv (coreInProof_34 h η β r k₀ w sc.n i P) := by
    intro g E hE
    rw [hSLeUniv E hE, hSLeUniv _ (hE.locInProof g), smul_comm g]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹)) ?_
    unfold IndicatorProfiles.coneRevIdealInclusion
    rw [actSubmoduleGt]
    refine DupNamespaceIsDenseTheory.memMapInvFunEq _ (fun u _ => ?_) _
    simp only [RadialMetricAction.boxEqTop]
    exact coneRevIdentity_15 (w.sys P naturalInProof_35) hHSMul g (hSubmoduleZMod_7 E hE) (ℓ u)
  have hAddBound_18 : ZeroFreeHalfPlane.MeasurableCondition sc.n (matrixOfApply_4 h η r k₀) := by
    unfold matrixOfApply_4
    refine measurableCondition_13 (MatrixInProof.measurableConditionOfApply (k₀ := k₀) (k₁ := logInProof_13 η) ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩ h η) hrn
    · intro a b hab
      dsimp only
      split_ifs with hb ha
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hab hb.1, hb.2⟩ ha
      · simp
      · exact le_rfl
    · split_ifs <;> simp
    · exact if_neg fun hh => absurd hh.1 (not_lt.2 hj)
    · split_ifs at hjk with hh
      · exact hh.2
      · exact absurd rfl hjk
  have hle : ∀ l j μ, toNNRealOfApply h η β r k₀ i l j μ ≤
      ((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r) • fun _ : Fin (artinLSeriesCutOutInWeight β r + 1) => matrixOfApply_4 h η r k₀) l j μ := by
    intro l j μ
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using IndicatorApplyEqZeroHPosTheory.rangeIdentityBound_2 hN i l j μ
  refine ⟨?_, ?_, eqvInProof_55, fun E hE => eqvInProof_55.aevalEqU hE⟩
  · intro E E' hEE
    simp only [matrixCore_3 P naturalInProof_35]
    exact key _ flipCondition_12 hFlipConditionBound hMc polynomialInProof_121 E E' hEE
  · intro E E' hEE
    have hZ' := hSubmoduleZMod_7 E' (ExportDependsOnTheory.submoduleHASubmodule hEE)
    have finiteIndexInProof_17 : ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun _ : Unit => fun _ => matrixOfApply_4 h η r k₀) E' (some 0) =
        (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ • coneRev (w.sys P naturalInProof_35) sc.n
          ((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r) • fun _ : Fin (artinLSeriesCutOutInWeight β r + 1) => matrixOfApply_4 h η r k₀)
          (fun o l => E' o ((), l)) (some 0) := by
      rw [matrixCore_3 P naturalInProof_35, coneRevEq (w.sys P naturalInProof_35) (fun _ => hAddBound_18) _ hZ', smul_smul, inv_mul_cancel₀ hDivEqMulInvIdentity,
        one_smul]
    simp only [finiteIndexInProof_17]
    exact key _ (fun l => GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory.measurableCondition_11 hAddBound_18 _)
      (fun l j μ hμ => (hFlipConditionBound l j μ hμ).trans (hle l j μ)) (fun _ _ _ _ => rfl)
      (fun j μ hμ hj hc => (polynomialInProof_121 j μ hμ hj hc).trans (NNReal.coe_le_coe.2 (hle 0 j μ))) E E' hEE

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
