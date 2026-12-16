module
public import P.GaloisReductionEstimates.FiltrationReduction.FlatCondition
public import P.RationalPointApproximation.TruncationBounds.ToFLeMatrix
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.RationalPointApproximation.TruncationBounds.SupportMonomialEqRed
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.RootSharpMordellConjecture
public import P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem matrixBound_50 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {y : M.F} {n : ℕ} (hy : IsIntegerStepWithin y n) (V : Finset (OnePoint (AlgebraicClosureZMod P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) :
    𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y n - 𝔟.degree + ∑ x ∈ V, Z.valuationIdentity 𝔟 x q ≤
      conePairing (L2Filtration.ofLatticeElement ((Z.resInProof_4 𝔟).fiber p)) (Z.resInProof y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.resIdentity_11 h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with hgdef
  have hg : g.det = 1 := by simp [hgdef, Matrix.det_fin_two]
  have hgx : g.map ι = toZeroMatrix OnePoint.infty := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgdef, toZeroMatrix]
  have constantHImpl : toF g = toZeroMatrix (OnePoint.infty : OnePoint 𝔽) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgdef, toZeroMatrix, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.toFLeMatrix_2 h hg hgx hy (q := q') (le_max_right _ _)
  rw [constantHImpl] at hG
  classical
  have hB := Z.sqrtLeAdd h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.valuationIdentity 𝔟 x q ≤ ∑ x ∈ V, Z.valuationIdentity 𝔟 x q' :=
    Finset.sum_le_sum fun x _ => Z.monotoneGtValuationIdentity h x (le_max_left _ _)
  have hMapMatrixNeMatrix : (toZeroMatrix (OnePoint.infty : OnePoint (AlgebraicClosureZMod P))).det ≠ 0 := by
    rw [matrixEqOne_2]; exact one_ne_zero
  let D : Data R 1 :=
    { g := fun _ => toZeroMatrix OnePoint.infty
      det := fun _ => hMapMatrixNeMatrix
      pairwise_point_ne := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => Z.resInProof y
      R := fun _ => n
      int := fun _ => Z.supportMonomialRes_2 hy }
  have hD := D.leOfTendstoTendstoGtLe hfd hp
  rw [sumIdentitySumUnivOneEq D p hp] at hD
  have hdegImpl : D.matrixInProof_240 (Z.resInProof_4 𝔟) =
      (Z.resInProof_4 𝔟).matrixLimUnder (toZeroMatrix OnePoint.infty) (Z.resInProof y) n - (Z.resInProof_4 𝔟).degree := by
    simp [Data.matrixInProof_240, D]
  rw [hdegImpl] at hD
  linarith

theorem matrixBound_176 (c : SaturatedFiltration M) {y : M.F} {n : ℕ} (hy : IsIntegerStepWithin y n) (V : Finset (OnePoint (AlgebraicClosureZMod P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) :
    c.matrixLimUnder (toZeroMatrix OnePoint.infty) y n - c.ringHomEqSupport + ∑ x ∈ V, Z.ValuationLamCondition c x q ≤ conePairing (Z.resInProof y) (Z.resInProof_2 c p) := by
  have hg : (toZeroMatrix (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y n - if a < 0 then y.firstMoment else 0 :=
    AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => 𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y n)
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hg hy, ValBotLintegralLiminfLeTheory.matrixEqZero_16])
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hg hy, L2Filtration.topIdentity_3])
  have hD : MeasureTheory.Integrable fun a => (c.step a).degree := MonotoneOnToRealTheory.integrableGtStep_6 c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a => Z.valuationIdentity (c.step a) x q :=
    fun x _ => Z.integrableGtValuationIdentity c x q
  obtain ⟨hG, hip⟩ := AntiSumRangeSuccTheory.integrableEqStep (Z.resInProof_2 c p) (Z.resInProof y)
  have hm : (Z.resInProof y).firstMoment = y.firstMoment := (Z.resIdentity_2 y).1
  have hstepImpl : ∀ a, (Z.resInProof_2 c p).step a = (Z.resInProof_4 (c.step a)).fiber p := fun a => by
    simp only [resInProof_2, SaturatedFiltration.fiber, IsL2Filtration.stepEqApp, stepRes]
  have hptImpl : ∀ a, ((c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y n - if a < 0 then y.firstMoment else 0) -
      (c.step a).degree + ∑ x ∈ V, Z.valuationIdentity (c.step a) x q ≤
      conePairing (L2Filtration.ofLatticeElement ((Z.resInProof_2 c p).step a)) (Z.resInProof y) - if a < 0 then (Z.resInProof y).firstMoment else 0 := by
    intro a
    have h := Z.matrixBound_50 (c.deg a) hy V hV q hp
    rw [hstepImpl a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.valuationIdentity (c.step a) x q = ∑ x ∈ V, Z.ValuationLamCondition c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [matrixIdentity]
  calc c.matrixLimUnder (toZeroMatrix OnePoint.infty) y n - c.ringHomEqSupport + ∑ x ∈ V, Z.ValuationLamCondition c x q
      = ∫ a, (((c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y n - if a < 0 then y.firstMoment else 0) -
          (c.step a).degree + ∑ x ∈ V, Z.valuationIdentity (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have e3Impl : c.matrixLimUnder (toZeroMatrix OnePoint.infty) y n =
            ∫ a, ((c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y n - if a < 0 then y.firstMoment else 0) := rfl
        have e4 : c.ringHomEqSupport = ∫ a, (c.step a).degree := rfl
        rw [e1, e2, hsum, e3Impl, e4]
    _ ≤ ∫ a, (conePairing (L2Filtration.ofLatticeElement ((Z.resInProof_2 c p).step a)) (Z.resInProof y) - if a < 0 then (Z.resInProof y).firstMoment else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG hptImpl
    _ = conePairing (Z.resInProof_2 c p) (Z.resInProof y) := hip.symm

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
