module

public import P.RationalPointApproximation.TruncationBounds.ResSub
public import P.RationalPointApproximation.TruncationBounds.ZModLeMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.RootSharpMordellConjecture
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms MeasureTheory

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem matrixBound_48 (c : SaturatedFiltration A.M) {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) (q : ℕ) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P}
    (hp : p ≠ 0) :
    c.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - c.ringHomEqSupport + ∑ v : ZMod P, ValuationLamCondition P c v q ≤ conePairing (resInProof_2 P c p) (A.reduceFiltration P y) := by
  have hg : (toZeroMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hF : Integrable fun a => (c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y R - if a < 0 then y.firstMoment else 0 :=
    AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => 𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y R)
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hg hy, ValBotLintegralLiminfLeTheory.matrixEqZero_16])
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hg hy, L2Filtration.topIdentity_3])
  have hD : Integrable fun a => (c.step a).degree := MonotoneOnToRealTheory.integrableGtStep_6 c
  have hO : ∀ v : ZMod P, Integrable fun a => valuationIdentity P (c.step a) v q := fun v => integrableGtValuationIdentity P c v q
  obtain ⟨hG, hip⟩ := AntiSumRangeSuccTheory.integrableEqStep (resInProof_2 P c p) (A.reduceFiltration P y)
  have hm : (A.reduceFiltration P y).firstMoment = y.firstMoment := (ArithmeticProofFramework.ResidueGeometry.resIdentity_2 P y).1
  have hptImpl : ∀ a, ((c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y R - if a < 0 then y.firstMoment else 0) -
      (c.step a).degree + ∑ v : ZMod P, valuationIdentity P (c.step a) v q ≤
      conePairing (L2Filtration.ofLatticeElement ((resInProof_2 P c p).step a)) (A.reduceFiltration P y) - if a < 0 then (A.reduceFiltration P y).firstMoment else 0 := by
    intro a
    have h := matrixBound_50 P (c.deg a) hy q hp
    rw [resIdentity_22 P c hp a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ v : ZMod P, valuationIdentity P (c.step a) v q = ∑ v : ZMod P, ValuationLamCondition P c v q :=
    integral_finset_sum _ fun v _ => hO v
  calc c.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - c.ringHomEqSupport + ∑ v : ZMod P, ValuationLamCondition P c v q
      = ∫ a, (((c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y R - if a < 0 then y.firstMoment else 0) -
          (c.step a).degree + ∑ v : ZMod P, valuationIdentity P (c.step a) v q) := by
        have e1 := integral_add (hF.sub hD) (integrable_finset_sum Finset.univ fun v _ => hO v)
        have e2 := integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have e3Impl : c.matrixLimUnder (toZeroMatrix OnePoint.infty) y R =
            ∫ a, ((c.step a).matrixLimUnder (toZeroMatrix OnePoint.infty) y R - if a < 0 then y.firstMoment else 0) := rfl
        have e4 : c.ringHomEqSupport = ∫ a, (c.step a).degree := rfl
        rw [e1, e2, hsum, e3Impl, e4]
    _ ≤ ∫ a, (conePairing (L2Filtration.ofLatticeElement ((resInProof_2 P c p).step a)) (A.reduceFiltration P y) - if a < 0 then (A.reduceFiltration P y).firstMoment else 0) :=
        integral_mono ((hF.sub hD).add (integrable_finset_sum _ fun v _ => hO v)) hG hptImpl
    _ = conePairing (resInProof_2 P c p) (A.reduceFiltration P y) := hip.symm

theorem zModLeMatrix (c : SaturatedFiltration A.M) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : IsIntegerStepWithin x R) {q : ℕ} (hq : 2 * R ≤ q) :
    c.matrixLimUnder (zMod_9 u) x R ≤ conePairing (resInProof_2 P c (submatrixEqMul P (u : ZMod P), 1)) (A.reduceFiltration P x) + ValuationLamCondition P c (u : ZMod P) q := by
  have hg : (zMod_9 u).det ≠ 0 := by simp [zMod_9, Matrix.det_fin_two]
  have hp : ((submatrixEqMul P (u : ZMod P), 1) : AlgebraicClosureZMod P × AlgebraicClosureZMod P) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hF : Integrable fun a => (c.step a).matrixLimUnder (zMod_9 u) x R - if a < 0 then x.firstMoment else 0 :=
    AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => 𝔟.matrixLimUnder (zMod_9 u) x R)
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hg hx, ValBotLintegralLiminfLeTheory.matrixEqZero_16])
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hg hx, L2Filtration.topIdentity_3])
  have hO : Integrable fun a => valuationIdentity P (c.step a) (u : ZMod P) q := integrableGtValuationIdentity P c _ q
  obtain ⟨hG, hip⟩ := AntiSumRangeSuccTheory.integrableEqStep (resInProof_2 P c (submatrixEqMul P (u : ZMod P), 1)) (A.reduceFiltration P x)
  have hm : (A.reduceFiltration P x).firstMoment = x.firstMoment := (ArithmeticProofFramework.ResidueGeometry.resIdentity_2 P x).1
  have hptImpl : ∀ a, ((c.step a).matrixLimUnder (zMod_9 u) x R - if a < 0 then x.firstMoment else 0) ≤
      (conePairing (L2Filtration.ofLatticeElement ((resInProof_2 P c (submatrixEqMul P (u : ZMod P), 1)).step a)) (A.reduceFiltration P x) -
        if a < 0 then (A.reduceFiltration P x).firstMoment else 0) + valuationIdentity P (c.step a) (u : ZMod P) q := by
    intro a
    have h := zModLeMatrix_5 P (c.deg a) u hx hq
    rw [resIdentity_22 P c hp a, hm]
    split_ifs <;> linarith
  calc c.matrixLimUnder (zMod_9 u) x R
      = ∫ a, ((c.step a).matrixLimUnder (zMod_9 u) x R - if a < 0 then x.firstMoment else 0) := rfl
    _ ≤ ∫ a, ((conePairing (L2Filtration.ofLatticeElement ((resInProof_2 P c (submatrixEqMul P (u : ZMod P), 1)).step a)) (A.reduceFiltration P x) -
          if a < 0 then (A.reduceFiltration P x).firstMoment else 0) + valuationIdentity P (c.step a) (u : ZMod P) q) :=
        integral_mono hF (hG.add hO) hptImpl
    _ = conePairing (resInProof_2 P c (submatrixEqMul P (u : ZMod P), 1)) (A.reduceFiltration P x) + ValuationLamCondition P c (u : ZMod P) q := by
        rw [integral_add hG hO, ← hip]; rfl

end ZeroFreeHalfPlane
