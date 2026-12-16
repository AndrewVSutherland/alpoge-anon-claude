module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
import P.ResidueBoxProfiles.RampProfileBounds.SubalgebraLeCard
import P.ResidueBoxProfiles.ScaleIndicatorProfiles.DistLeMul
import P.WittLinearExtension.TeichmullerFibres.AddIdentity
import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition
import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HNcardDvdAbsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.matrixInProof_102 ArtinLSeries.IndicatorProfiles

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
  have hpos : (((artinLSeriesCutOutInWeight β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [ShiftedCoefficientFamilies.mulVecInProof, dotProductInProof, matrixInProof_329, MatrixInProof.of_applyInProof, GaloisConjugateShifts.artinLSeries_2, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem measurableCondition_13 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition m b) (hmn : m ≤ n) :
    ZeroFreeHalfPlane.MeasurableCondition n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

theorem existsOnePointZMod_3 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∃ (h7 : 7 ≤ (P : ℕ)) (L : PolynomialAPosMeasurableCondition (P : ℕ) sc.n) (B : Set ℝ)
      (N : Finset (OnePoint (ZMod (P : ℕ)))) (ℓ : OnePoint (ZMod (P : ℕ)) → SpecAlgebraicClosureCarrier) (s : SpecAlgebraicClosureCarrier),
      1 ≤ sc.n ∧ artinLSeriesCutOutInWeight β r < (P : ℕ) ∧ N.card = 3 ∧ (∀ v, (ℓ v).idealInclusion (P : ℕ) = v) ∧ MeasurableSetPolynomialCondition L B ∧
      ∀ E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
        coreInProof_34 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ •
          coneRevIdealInclusion (w.sys P h7) L (artinLSeriesCutOutInWeight β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s := by
  classical
  obtain ⟨c, hc⟩ := HPosCoeInvTheory.subalgebraLeCard
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U envInProof US zc hN isLtInProof_6 P hP i
  obtain ⟨hLogEqBy_2, hLogEqBy_11, hIooIdentity, asIdealInProof_4, -⟩ := hc hN isLtInProof_6 P hP
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := isLtInProof_6.r_le
  obtain ⟨L, lamInProof_78, -, hderivLift, hLbImpl, hLc, finrankLog_3, -⟩ :=
    existsPolynomialMatrix hN (p := (P : ℕ)) (n := sc.n) hLogEqBy_2 hLogEqBy_11 hrn le_rfl hIooIdentity i
  have algebraMapInProof_148 : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; have := hN.hOneLeR; omega
  have hρ : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by exact_mod_cast algebraMapInProof_148
  have haW : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; have := hN.h_pos; positivity
  have hL1Impl : L.a = rangeIdentity_4 h β r * ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, rangeIdentity_4,
      Real.coe_toNNReal _ (mul_nonneg haW.le hρ.le), lamInProof_78]
    field_simp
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
  refine ⟨naturalInProof_35, L, expLog_3 h η k₀, N, ℓ, some 0, sc.nBound, asIdealInProof_4, hNcard, hℓ, finrankLog_3, fun E hE => ?_⟩
  have hZImpl : IsUniformLocal fun o l => E o ((), l) :=
    hE.comp (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (Equiv.arrowCongr (Equiv.punitProd (Fin (artinLSeriesCutOutInWeight β r + 1))) (Equiv.refl _)))
  have hptImpl : ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (0, 1) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0) := by
    simp [ShiftedCoefficientFamilies.onePointZMod_21, SpecAlgebraicClosureCarrier.idealInclusion]
  unfold coreInProof_34 IndicatorProfiles.coneRevIdealInclusion
  rw [hptImpl]
  refine congrArg (fun x => (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ • x) ?_
  refine DupNamespaceIsDenseTheory.memMapInvFunEq _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v')) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v)) :=
    ⟨v, rfl⟩
  have hIdealInclusionEqDifPos : ℓ (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v))) = some (onePointZMod_3 hex.choose) := dif_pos hex
  simp only [ShiftedCoefficientFamilies.onePointZMod_20, RadialMetricAction.boxEqTop]
  rw [dif_pos hex, hIdealInclusionEqDifPos, coneRevEq (w.sys P naturalInProof_35) hHNcard L.a hZImpl, matrixCore_3 P naturalInProof_35, matrixMulVec_3 hN.hOneLeR,
    ← hLbImpl, ← hLc, hL1Impl]

end ArtinLSeries.CutOutInWeightImpl.HNcardDvdAbsTheory
