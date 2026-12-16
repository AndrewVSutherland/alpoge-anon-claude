module
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

theorem cardPos_3 {x x' : w.A.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.A.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.A.IsFiniteStepGenerated (y ⊞₂ z) ∧
      StepCondition (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.d.D (y ⊞₂ z) ≤ B + B' + 2000 * S * (2 * S / δ) ∧
      ∀ (ω : TotalDegreeRegularCondition) (K : ℝ), 0 < K → ω.EvalGtNcardCondition ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
        dist (w.A.reduceFiltration P (y ⊞₂ z)) (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P z) ^ 2 ≤ 8 * S * K ∧
          dist y z ^ 2 ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, hDistStrictBound⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, rEqZero, hfsImpl, hred⟩ := ArithmeticProofFramework.ResidueGeometry.distBound_31 w.bGt hy₀ hz₀ hδ hS hS'
  have hR0Impl : 0 ≤ R := ArithmeticProofFramework.ResidueGeometry.StepCondition.valueNonneg_3 hy₀.range (ArithmeticProofFramework.ResidueGeometry.subEqOne _)
  have hS0 : 0 ≤ S := by linarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5, ?_⟩
  intro ω K hK
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω f rEqZero hK (hfsImpl ω.S)) le_rfl ?_
  intro P _ hP
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP.le (by positivity)
  exact ⟨(hred P).1.trans hSK, (hred P).2.trans (by linarith)⟩

theorem distLeSqrt {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : TotalDegreeRegularCondition) (h : ω.EvalGtNcardCondition ε fun P => dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, hDistStrictBound⟩ := hx'
  obtain ⟨y, z, f, h1, h2, -, -, -, rEqZero, hfsImpl, hred⟩ := ArithmeticProofFramework.ResidueGeometry.distBound_31 w.bGt hy₀ hz₀ hδ hS hS'
  have hR0Impl : 0 ≤ R := ArithmeticProofFramework.ResidueGeometry.StepCondition.valueNonneg_3 hy₀.range (ArithmeticProofFramework.ResidueGeometry.subEqOne _)
  have hS0 : 0 ≤ S := by linarith
  have hm := TotalDegreeRegularCondition.mulGt ω f rEqZero hK (hfsImpl ω.S)
  obtain ⟨P, -, hP1, hP2⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω h hm) hε
  have hyx : dist y x ≤ e + 2 * δ := (dist_triangle y y₀ x).trans (by linarith)
  have hzx : dist z x' ≤ e' + 2 * δ := (dist_triangle z z₀ x').trans (by linarith)
  have hr1 := ArithmeticProofFramework.ResidueGeometry.distBound_3 P y x
  have hr2Impl := ArithmeticProofFramework.ResidueGeometry.distBound_3 P x' z
  have primeCondition_25 : dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.A.reduceFiltration P y) (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') (w.A.reduceFiltration P z)
    rw [dist_comm x' z] at hr2Impl
    linarith
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP2.le (by positivity)
  have hsq : dist y z ^ 2 ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) ^ 2 + 8 * S * K := (hred P).2.trans (by linarith)
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2Impl : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) := dist_nonneg
  have hd0Impl : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem distBound_9 (P : Nat.Primes) (x x' : w.A.M.F) : dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') ≤ dist x x' := by
  exact ArithmeticProofFramework.ResidueGeometry.distBound_3 P x x'

theorem IsHomogeneousSubalgebraCondition.mono {x : w.A.M.F} {R R' B B' e e' : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.IsHomogeneousSubalgebraCondition x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem IsHomogeneousSubalgebraCondition.evalBoundInProof_4 {x x' : w.A.M.F} {R B e r : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (hx : dist x x' ≤ r) :
    w.IsHomogeneousSubalgebraCondition x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end PairMemDomUpperData

end ZeroFreeHalfPlane
