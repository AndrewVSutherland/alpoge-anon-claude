import P.PointedCurveHeights.CurvesDiscsAndForms.TopologicalSpaceCondition
import P.MilnorWoodMethod.LaurentPlaneModels.Frames
import P.PointedCurveHeights.CurvesDiscsAndForms.OrderOneCentersIsolated
import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder

namespace Arithmetic.MilnorWood.FormsL2Norm
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

section
variable {g : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩}

abbrev aevalEqPolynomial (y : ℂ⸨X⸩) : ℂ⸨X⸩ := LaurentSeries.derivative ℂ y

def formsImpl (A : Subalgebra ℂ ℂ⸨X⸩) : Set ℂ⸨X⸩ := {ω | (∀ n < 0, ω.coeff n = 0) ∧ ∀ y ∈ A, (y * ω).coeff (-1) = 0}

def aIdentity (C : MvPolynomialPolynomialConstBallData ℂ g) (a : Fin g) : ℕ := Nat.nth (· ∈ C.cardLeDistBound) a

def subringMembership (C : MvPolynomialPolynomialConstBallData ℂ g) (a : Fin g) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ
  (PowerSeries.mk fun n => (if n + 1 = aIdentity C a then 1 else 0) - (C.f (n + 1)).coeff (-(aIdentity C a : ℤ)))

def adjugateEqPerm (C C' : MvPolynomialPolynomialConstBallData ℂ g) : ℂ := (Matrix.of fun a b => (subringMembership C a).coeff (aIdentity C' b - 1 : ℤ)).det

def SubmoduleFinrankBoundCondition (φ a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩) : Prop := D ≠ 0 ∧ a.1 * aevalEqPolynomial φ.1 = (aeval φ D).1 * ω

def ballDetIdentity (φ a : A) (D : ℂ[X]) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' x : pts φ T, ‖x.1 a / D.eval T‖ₑ ^ 2

def PosDefOrderCondition (C : MvPolynomialPolynomialConstBallData ℂ g) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧ ∀ (c : Fin g → ℂ) (φ a : C.ring)
  (D : ℂ[X]), φ.1.order < 0 → SubmoduleFinrankBoundCondition φ a D (∑ i, c i • subringMembership C i) → ballDetIdentity φ a D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

end

def SpaceContinuousOnCondition : Prop := ∀ (g : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g), C.IsAdmissibleImpl →
  (∀ a b, (subringMembership C a).coeff (aIdentity C b - 1 : ℤ) = if a = b then 1 else 0) ∧
  (∀ ω : ℂ⸨X⸩, ω ∈ formsImpl C.ring ↔ ω = ∑ a, ω.coeff (aIdentity C a - 1 : ℤ) • subringMembership C a) ∧
  (∑ a, aIdentity C a = ∑ i ∈ C.cardLeDistBound, i ∧ StrictMono (aIdentity C) ∧ range (aIdentity C) = C.cardLeDistBound) ∧
  ∀ (C' : MvPolynomialPolynomialConstBallData ℂ g) (μ : ℂˣ) Φ, C.subsemiringDep C' μ Φ → (∀ y, aevalEqPolynomial (Φ y) = Φ (aevalEqPolynomial y) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))) ∧
    ∀ ω ∈ formsImpl C.ring, Φ ω * aevalEqPolynomial (Φ (HahnSeries.single 1 1)) ∈ formsImpl C'.ring

def SubalgebraCoeffConditionCondition_5 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f y : A), OrderEncardCondition A γ → 0 < k → CoeffCondition_2 k φ.1 →
  CoeffCondition_2 (k + 1) f.1 → ∃ Q : ℂ[X], (∀ T, (pts φ T).ncard = k → ∑ᶠ x ∈ pts φ T, x y = Q.eval T) ∧
    ∀ n : ℤ, (y.1 * aevalEqPolynomial φ.1 * φ.1 ^ (-n - 1)).coeff (-1) = if 0 ≤ n then -Q.coeff n.toNat else 0

def AddSubgroupRangeConditionCondition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A) (ω : ℂ⸨X⸩), OrderEncardCondition A γ → 0 < k → CoeffCondition_2 k φ.1 →
  CoeffCondition_2 (k + 1) f.1 → ((∀ y ∈ A, (y * ω).coeff (-1) = 0) → (∀ D, IsAlgClosedCondition k φ D → ∃ a, SubmoduleFinrankBoundCondition φ a D ω) ∧
    ∀ a D y, SubmoduleFinrankBoundCondition φ a D ω → ∃ Q : ℂ[X], Q.coeff 0 = -(y.1 * ω / φ.1).coeff (-1) ∧
      ∀ᶠ T in cofinite, ∑ᶠ x ∈ pts φ T, x y * x a = D.eval T * Q.eval T) ∧
  ∀ a D, SubmoduleFinrankBoundCondition φ a D ω → (∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ pts φ T, x y * x a = D.eval T * Q.eval T) →
    ∀ y ∈ A, (y * ω).coeff (-1) = 0

def ValuationSubringFiniteDimensional : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k n : ℕ) (φ a : A), OrderEncardCondition A γ → 0 < k → CoeffCondition_2 k φ.1 → a ≠ 0 →
  a.1.order = -n → ∃ c > (0 : ℝ), ∃ R, ∀ x : A →ₐ[ℂ] ℂ, R < ‖x φ‖ → c * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k ∧ c * ‖x a‖ ^ k ≤ ‖x φ‖ ^ n

def SubalgebraCoeffConditionCondition_4 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩), OrderEncardCondition A γ → 0 < k →
  CoeffCondition_2 k φ.1 → CoeffCondition_2 (k + 1) f.1 → IsIntegrallyClosed A → SubmoduleFinrankBoundCondition φ a D ω → (ballDetIdentity φ a D < ⊤ ↔ ω ∈ formsImpl A)

def PrimeCharPCondition_13 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ a φ' a' : A) (D D' : ℂ[X]) (ω : ℂ⸨X⸩), OrderEncardCondition A γ →
  IsIntegrallyClosed A → φ.1.order < 0 → φ'.1.order < 0 → SubmoduleFinrankBoundCondition φ a D ω → SubmoduleFinrankBoundCondition φ' a' D' ω →
    ballDetIdentity φ a D = ballDetIdentity φ' a' D'

def DepLamAllDepData : Prop := ∀ (g : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g), C.IsAdmissibleImpl → IsIntegrallyClosed C.ring → (∃ H, PosDefOrderCondition C H) ∧
  ∀ (C' : MvPolynomialPolynomialConstBallData ℂ g) (μ : ℂˣ) Φ H H', C.ValuationSubringMvPolynomial → C'.IsAdmissibleImpl → C.subsemiringDep C' μ Φ → PosDefOrderCondition C H → PosDefOrderCondition C' H' →
    H.det.re * ‖adjugateEqPerm C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, aIdentity C a) * H'.det.re

def DifferentiableOnBallCondition_7 {g : ℕ} (C : ℂ → MvPolynomialPolynomialConstBallData ℂ g) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).cardLeDistBound = (C 0).cardLeDistBound ∧ (C s).IsAdmissibleImpl

def DetCondition_8 : Prop := ∀ (g : ℕ) (C : ℂ → MvPolynomialPolynomialConstBallData ℂ g), 0 < g → DifferentiableOnBallCondition_7 C → ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
  ∀ H, PosDefOrderCondition (C s) H → c ≤ H.det.re

def NumberFieldOrderReductionCondition_2 : Prop := ∀ (g : ℕ) (C C' : ℂ → MvPolynomialPolynomialConstBallData ℂ g) (μ : ℂ → ℂˣ) (j w : ℕ), 0 < g → DifferentiableOnBallCondition_7 C' →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).IsAdmissibleImpl ∧ (C s).ValuationSubringMvPolynomial ∧ (C s).SubMatrixLowRelEqCases ∧ (C s).cardLeDistBound = (C 0).cardLeDistBound ∧
    ∃ Φ, (C s).subsemiringDep (C' s) (μ s) Φ) → AnalyticAt ℂ (fun s => adjugateEqPerm (C' s) (C 0)) 0 ∧ ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      adjugateEqPerm (C' s) (C 0) ≠ 0 ∧ ‖(μ s * adjugateEqPerm (C' s) (C 0)) ^ w * (C s).c j w‖ ≤ M

def IsAdmissibleIsIntegrallyClosed : Prop := ∀ (g N : ℕ) (e : ℤ) (C C' : ℂ → MvPolynomialPolynomialConstBallData ℂ g), 0 < g → IdealMvPolynomialCutMoveData C N e C' →
  (∀ s, (C s).IsAdmissibleImpl ∧ (C s).ValuationSubringMvPolynomial ∧ (C s).SubMatrixLowRelEqCases ∧ (C s).cardLeDistBound = (C 0).cardLeDistBound ∧ IsIntegrallyClosed (C s).ring) →
  ∃ v ≥ (0 : ℝ), (∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C s).c j w‖ * ‖s‖ ^ (w * (e / N + v)) ≤ M) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, PosDefOrderCondition (C s) H →
      c * ‖s‖ ^ (2 * ((∑ a, aIdentity (C 0) a : ℕ) * (e / N) - v)) ≤ H.det.re

section
variable {B Y : Type}

def mvPolynomialAeval_12 (C : SpaceMvPolynomialIsCoveringMapOnData B 1) (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B) (x : B) : SpaceMvPolynomialIsCoveringMapOnData Y 1 :=
  ⟨{y ∈ T.Ω | q y = x}, fun y _ => T.p y 1, MvPolynomial.aeval ![MvPolynomial.C (C.p x 0), MvPolynomial.X 0] T.Δ⟩

def existsSubalgebraAlgebraicIndependent (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (N : ℕ) : SpaceMvPolynomialIsCoveringMapOnData (Fin N → Y) N :=
  ⟨{y | ∀ j, y j ∈ F.Ω}, fun y j => F.p (y j) 0, ∏ j, MvPolynomial.rename (fun _ => j) F.Δ⟩

def consMvPolynomial_2 (C : SpaceMvPolynomialIsCoveringMapOnData B 1) (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B) (N : ℕ) : SpaceMvPolynomialIsCoveringMapOnData (B × (Fin N → Y)) (N + 1) :=
  ⟨{z | z.1 ∈ C.Ω ∧ ∀ j, z.2 j ∈ T.Ω ∧ q (z.2 j) = z.1}, fun z => Fin.cons (C.p z.1 0) fun j => T.p (z.2 j) 1,
    MvPolynomial.rename (fun _ => 0) C.Δ * ∏ j : Fin N, MvPolynomial.rename ![0, j.succ] T.Δ⟩

def evalEqCoeff_2 {g l : ℕ} (F : (Fin (l * g) → Y) → ℂ) (y : Fin g → Y) : ℂ := ∑ σ : Fin l → Equiv.Perm (Fin g),
  (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) * F fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

variable [TopologicalSpace B] [TopologicalSpace Y]

def PosDefENNRealCondition {g : ℕ} (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧
  (∀ i, F.OpensDifferentiableAtToMulData (h i)) ∧ (∀ f ∈ F.countableLeIntermediateField 0, ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, f y = ∑ i, c i * h i y) ∧
    ∀ c : Fin g → ℂ, F.eNNRealLeMetric (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

def ContinuousOnCondition (C : SpaceMvPolynomialIsCoveringMapOnData B 1) (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B) : Prop := C.MvPolynomialEvalCondition ∧ T.MvPolynomialEvalCondition ∧ ContinuousOn q T.Ω ∧
  (∀ y ∈ T.Ω, q y ∈ C.Ω ∧ T.p y 0 = C.p (q y) 0) ∧ ∀ x ∈ C.Ω, (mvPolynomialAeval_12 C T q x).Δ ≠ 0

end

def TopologicalSpaceSliceCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (t : ℂ), U.MvPolynomialEvalCondition →
  (U.slice (Pi.single 0 t)).Δ ≠ 0 → ∀ f ∈ (U.slice (Pi.single 0 t)).countableLeIntermediateField 0,
    ∃ F ∈ U.countableLeIntermediateField fun x => 2 * Real.log (1 + ‖U.p x 0‖ ^ 2), EqOn F f (U.slice (Pi.single 0 t)).Ω

def TopologicalSpaceContinuousOn_10 : Prop := ∀ (N : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : SpaceMvPolynomialIsCoveringMapOnData B 1)
  (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B), ContinuousOnCondition C T q → (consMvPolynomial_2 C T q N).MvPolynomialEvalCondition ∧
  (∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (consMvPolynomial_2 C T q N).Ω →
    (consMvPolynomial_2 C T q N).eNNRealLeMetric G = C.eNNRealLeMetric fun x => (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).eNNRealLeMetric fun y => G (x, y)) ∧
  ∀ x ∈ C.Ω, (mvPolynomialAeval_12 C T q x).MvPolynomialEvalCondition ∧ (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).MvPolynomialEvalCondition ∧
    ((consMvPolynomial_2 C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 ∧
    (∀ F, (consMvPolynomial_2 C T q N).OpensDifferentiableAtToMulData F → (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).OpensDifferentiableAtToMulData fun y => F (x, y)) ∧
    ∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (consMvPolynomial_2 C T q N).Ω →
      ((consMvPolynomial_2 C T q N).slice (Pi.single 0 (C.p x 0))).eNNRealLeMetric G =
        ∑' x' : C.detLogIff (C.p x), (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x') N).eNNRealLeMetric fun y => G (x', y)

def ProjectiveVarietiesCondition_11 : Prop := ∀ (g N : ℕ) (Y : Type) [TopologicalSpace Y] (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (h : Fin g → Y → ℂ), F.MvPolynomialEvalCondition →
  PosDefENNRealCondition F h 1 → (∀ d : (Fin N → Fin g) → ℂ, (existsSubalgebraAlgebraicIndependent F N).eNNRealLeMetric (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) =
    ENNReal.ofReal (detIdentity d)) ∧ ∀ G, (existsSubalgebraAlgebraicIndependent F N).OpensDifferentiableAtToMulData G → (existsSubalgebraAlgebraicIndependent F N).eNNRealLeMetric (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
      ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (existsSubalgebraAlgebraicIndependent F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)

def TopologicalSpaceMatrixCondition_2 : Prop := ∀ (g l : ℕ) (Y : Type) [TopologicalSpace Y] (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (h : Fin g → Y → ℂ) H, F.MvPolynomialEvalCondition →
  PosDefENNRealCondition F h H → (∃ y : Fin g → Y, (∀ j, y j ∈ F.Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0) ∧
  (existsSubalgebraAlgebraicIndependent F (l * g)).eNNRealLeMetric (fun y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) < ⊤ ∧
  ∀ G, (existsSubalgebraAlgebraicIndependent F (l * g)).OpensDifferentiableAtToMulData G → (existsSubalgebraAlgebraicIndependent F (l * g)).eNNRealLeMetric (fun y => ‖G y‖ₑ ^ 2) < ⊤ → ∃ ξ : ℂ,
    (∀ y : Fin g → Y, (∀ j, y j ∈ F.Ω) → evalEqCoeff_2 G y = ξ * (Matrix.of fun i j => h i (y j)).det ^ l) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2 * H.det.re ^ l) ≤ g.factorial ^ l * (existsSubalgebraAlgebraicIndependent F (l * g)).eNNRealLeMetric fun y => ‖G y‖ₑ ^ 2

def TopologicalSpaceMatrixCondition : Prop := ∀ (g l : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : SpaceMvPolynomialIsCoveringMapOnData B 1)
  (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B) (h : Fin g → Y → ℂ) (H : B → Matrix (Fin g) (Fin g) ℂ), ContinuousOnCondition C T q →
  (∀ i, T.OpensDifferentiableAtToMulData (h i)) → (∀ x ∈ C.Ω, PosDefENNRealCondition (mvPolynomialAeval_12 C T q x) h (H x)) → ∀ t, ∃ ξ, C.OpensDifferentiableAtToMulData ξ ∧ (∀ x ∈ C.detLogIff t, ξ x = 1) ∧
    C.eNNRealLeMetric (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + detIdentity (C.p x)) ^ 2)) < ⊤

def MvPolynomialIsHomogeneousCondition_10 : Prop := ∀ (B : Type) [TopologicalSpace B] (C : SpaceMvPolynomialIsCoveringMapOnData B 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → B) (r : ℝ) (G : B → ℝ) (a : Fin k → ℝ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r →
  (∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a i) ≤ G (σ i s)) → (∀ (l : ℕ) t, ∃ ξ, C.OpensDifferentiableAtToMulData ξ ∧
    (∀ x ∈ C.detLogIff t, ξ x = 1) ∧ C.eNNRealLeMetric (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ l / (1 + detIdentity (C.p x)) ^ 2)) < ⊤) →
    0 ≤ ∑ i, a i

def TopologicalSpaceIsAdmissible_2 : Prop := ∀ (g k : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) H (Y : Type)
  [TopologicalSpace Y] (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ), C.IsAdmissibleImpl →
  IsIntegrallyClosed C.ring → 0 < k → CoeffCondition_2 k φ.1 → CoeffCondition_2 (k + 1) f.1 → (∀ i, SubmoduleFinrankBoundCondition φ (a i) D (subringMembership C i)) →
  PosDefOrderCondition C H → F.MvPolynomialEvalCondition → (∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.detLogIff T) (pts φ (T 0))) →
  F.MvPolynomialEvalCondition_3 (fun y => x y f) → (∀ i, F.OpensDifferentiableAtToMulData (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0)) → PosDefENNRealCondition F h H

def TopologicalSpaceIsAdmissible : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : SpaceMvPolynomialIsCoveringMapOnData B 1) (C : B → MvPolynomialPolynomialConstBallData ℂ g) (G : Finset ℕ),
  0 < g → U.MvPolynomialEvalCondition → (∀ x, (C x).IsAdmissibleImpl ∧ (C x).SubMatrixLowRelEqCases ∧ (C x).cardLeDistBound = G ∧ IsIntegrallyClosed (C x).ring) →
  (∀ j w, U.MvPolynomialEvalCondition_3 fun x => (C x).c j w) → ∃ (T : SpaceMvPolynomialIsCoveringMapOnData (B × ℂ × ℂ) 2) (h : Fin g → B × ℂ × ℂ → ℂ),
    ContinuousOnCondition U T Prod.fst ∧ (∀ i, T.OpensDifferentiableAtToMulData (h i)) ∧ ∀ x ∈ U.Ω, ∀ H, PosDefOrderCondition (C x) H → PosDefENNRealCondition (mvPolynomialAeval_12 U T Prod.fst x) h H

def TopologicalSpaceSeparableCondition : Prop := ∀ (k d m : ℕ) (B : Type) [TopologicalSpace B] (U : SpaceMvPolynomialIsCoveringMapOnData B 1) (u : B → ComputableIrreducibleCondition k d)
  (E : Fin (m + 1) → B → ℂ), 0 < k → U.MvPolynomialEvalCondition → (∀ i, U.MvPolynomialEvalCondition_3 fun x => (u x).1 i) → (∀ i, U.MvPolynomialEvalCondition_3 (E i)) →
  (∀ x ∈ U.Ω, (∃ i, E i x ≠ 0) ∧ ∀ T : ℂ, ∑ i, E i x * T ^ (i : ℕ) ≠ 0 → ((u x).F T).Separable) →
  ∃ T : SpaceMvPolynomialIsCoveringMapOnData (B × ℂ × ℂ) 2, ContinuousOnCondition U T Prod.fst ∧ (∀ z, T.p z = ![U.p z.1 0, z.2.1]) ∧ (T.MvPolynomialEvalCondition_3 fun z => z.2.2) ∧
    (∀ f, U.OpensDifferentiableAtToMulData f → T.OpensDifferentiableAtToMulData fun z => f z.1) ∧ (∀ z ∈ T.Ω, ∑ i, E i z.1 * z.2.1 ^ (i : ℕ) ≠ 0) ∧
    T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2}

def TopologicalSpaceCondition_4 : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : SpaceMvPolynomialIsCoveringMapOnData B 1) (C : B → MvPolynomialPolynomialConstBallData ℂ g) (G : Finset ℕ)
  (ψ : B → ℝ) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → B) (r : ℝ), U.MvPolynomialEvalCondition →
  U.MvPolynomialEvalCondition_7 β e σ r → TopologicalSpacePosFibreData U C G ψ → ∃ b v : Fin k → ℝ, ∑ i, v i ≤ (∑ i ∈ G, i : ℕ) * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧
    LogCondition_2 (σ i) ψ (-b i) ∧ ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ * ‖s‖ ^ (w * (b i + v i)) ≤ M

structure DegreeMvPolynomialCondition : Prop where
  leadingInProof : PointedCurveAlgebra.CardInjectiveSupportMonomialPrimes
  arithmeticCondition_3 : PointedCurveAlgebra.IsAdmissibleSubalgebraCondition
  leadingInProof_2 : PointedCurveAlgebra.SubalgebraCoeffConditionCondition
  arithmeticCondition_6 : PointedCurveAlgebra.SubalgebraCoeffConditionCondition_2
  lattice : PointedCurveAlgebra.ModelSubmoduleCondition
  arithmeticCondition_18 : PointedCurveAlgebra.IsAdmissibleCoeffConditionCondition
  family : PointedCurveAlgebra.MvPolynomialDenCondition
  arithmeticCondition_11 : PointedCurveAlgebra.SubalgebraIsAdmissibleCondition
  submoduleField_2 : PointedCurveAlgebra.IsAlgClosedAlgebraMapCondition
  leadingInProof_3 : PointedCurveAlgebra.SubalgebraCoeffConditionCondition_3
  genusInProof_2 : GenusImpl.CoeffConditionAlgEquivCondition
  root : GenusImpl.SubmonoidMatrixSubmoduleIdealData
  genusInProof : GenusImpl.IsAdmissibleCoeffCondition
  normalForm : GenusImpl.MvPolynomialHouseExpHouseData
  genusInProof_3 : GenusImpl.IsAdmissibleSmallCondition
  countInProof_4 : CountImpl.TopologicalSpaceElimCondition
  countInProof_2 : CountImpl.TopologicalSpaceContinuousOn_3
  hMap_25 : VolumePositivity.TrdegFinrankCondition
  dual : VolumePositivity.Dual
  iooNeHasDerivAt : TopologicalSpaceMeromorphicAt

def ArithmeticHyperbolicCondition_2 : Prop := DegreeMvPolynomialCondition → SpaceContinuousOnCondition

def ArithmeticCondition_498 : Prop := DegreeMvPolynomialCondition → SubalgebraCoeffConditionCondition_5

def ArithmeticAbelianHeightsCondition_75 : Prop := DegreeMvPolynomialCondition → SubalgebraCoeffConditionCondition_5 → AddSubgroupRangeConditionCondition

def ArithmeticCondition_167 : Prop := DegreeMvPolynomialCondition → ValuationSubringFiniteDimensional

def ModelConditionCondition_59 : Prop := ModelCondition → DegreeMvPolynomialCondition → AddSubgroupRangeConditionCondition → ValuationSubringFiniteDimensional → SubalgebraCoeffConditionCondition_4

def ValuationConditionFilterCondition : Prop := ModelCondition → DegreeMvPolynomialCondition → PrimeCharPCondition_13

def ArithmeticHyperbolicCondition_11 : Prop := ModelCondition → DegreeMvPolynomialCondition → SpaceContinuousOnCondition → AddSubgroupRangeConditionCondition → SubalgebraCoeffConditionCondition_4 → PrimeCharPCondition_13 → DepLamAllDepData

def DetConditionCondition_2 : Prop := ModelCondition → DegreeMvPolynomialCondition → SpaceContinuousOnCondition → AddSubgroupRangeConditionCondition → DetCondition_8

def SystemLeadCondition_7 : Prop := DegreeMvPolynomialCondition → SpaceContinuousOnCondition → NumberFieldOrderReductionCondition_2

def DetConditionCondition : Prop := DepLamAllDepData → DetCondition_8 → NumberFieldOrderReductionCondition_2 → IsAdmissibleIsIntegrallyClosed

def ModelConditionCondition_39 : Prop := ModelCondition → EtaleCoordinatesCoordConstPrimesData → TopologicalSpaceSliceCondition

def ModelConditionCondition_25 : Prop := ModelCondition → TopologicalSpaceContinuousOn_10

def ModelConditionCondition_18 : Prop := ModelCondition → ProjectiveVarietiesCondition_11

def ModelConditionCondition_66 : Prop := ModelCondition → ProjectiveVarietiesCondition_11 → TopologicalSpaceMatrixCondition_2

def ModelConditionCondition_82 : Prop := ModelCondition → TopologicalSpaceSliceCondition → TopologicalSpaceContinuousOn_10 → TopologicalSpaceMatrixCondition_2 → TopologicalSpaceMatrixCondition

def ModelConditionCondition_41 : Prop := ModelCondition → MvPolynomialIsHomogeneousCondition_10

def ModelConditionCondition_40 : Prop := ModelCondition → DegreeMvPolynomialCondition → SpaceContinuousOnCondition → SubalgebraCoeffConditionCondition_4 → TopologicalSpaceIsAdmissible_2

def ModelConditionCondition_68 : Prop := ModelCondition → TopologicalSpaceSeparableCondition

def ModelConditionCondition_61 : Prop := ModelCondition → DegreeMvPolynomialCondition → SpaceContinuousOnCondition → AddSubgroupRangeConditionCondition → TopologicalSpaceContinuousOn_10 → TopologicalSpaceIsAdmissible_2 → TopologicalSpaceSeparableCondition → TopologicalSpaceIsAdmissible

def ModelConditionCondition_21 : Prop := ModelCondition → SpaceContinuousOnCondition → DepLamAllDepData → IsAdmissibleIsIntegrallyClosed → TopologicalSpaceMatrixCondition → MvPolynomialIsHomogeneousCondition_10 → TopologicalSpaceIsAdmissible → TopologicalSpaceCondition_4

def ModelConditionCondition_71 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceCondition_4 → TopologicalSpaceEffectiveForm

def ModelConditionCondition_33 : Prop := ModelCondition → TopologicalSpaceCondition_4 → TopologicalSpaceCondition_5

structure BirationalData : Prop where
  birationalInProof_3 : ArithmeticHyperbolicCondition_2
  arithmeticCondition_50 : ArithmeticCondition_498
  dualInProof_7 : ArithmeticAbelianHeightsCondition_75
  rankLePow : ArithmeticCondition_167
  tensorInProof_7 : ModelConditionCondition_59
  evalIdentity_25 : ValuationConditionFilterCondition
  birationalInProof_5 : ArithmeticHyperbolicCondition_11
  tensorInProof_3 : DetConditionCondition_2
  tensorInProof : SystemLeadCondition_7
  factorialInProof_73 : DetConditionCondition
  tensorInProof_5 : ModelConditionCondition_39
  tensorInProof_6 : ModelConditionCondition_25
  tensor : ModelConditionCondition_18
  tensorInProof_8 : ModelConditionCondition_66
  tensorInProof_2 : ModelConditionCondition_82
  positive : ModelConditionCondition_41
  basisInProof : ModelConditionCondition_40
  tensorInProof_4 : ModelConditionCondition_68
  algebraMapIdentity_61 : ModelConditionCondition_61
  integralIdentityCoeffIdentity : ModelConditionCondition_21
  tensorInProof_10 : ModelConditionCondition_71
  tensorInProof_12 : ModelConditionCondition_33

theorem BirationalData.top (s : BirationalData) (l : ModelCondition) (e : DegreeMvPolynomialCondition) (x : EtaleCoordinatesCoordConstPrimesData) :
    TopologicalSpaceEffectiveForm ∧ TopologicalSpaceCondition_5 := by
  have birationalInProof_3 := s.birationalInProof_3 e
  have arithmeticCondition_50 := s.arithmeticCondition_50 e
  have dualInProof_7 := s.dualInProof_7 e arithmeticCondition_50
  have rankLePow := s.rankLePow e
  have tensorInProof_7 := s.tensorInProof_7 l e dualInProof_7 rankLePow
  have evalIdentity_25 := s.evalIdentity_25 l e
  have birationalInProof_5 := s.birationalInProof_5 l e birationalInProof_3 dualInProof_7 tensorInProof_7 evalIdentity_25
  have tensorInProof_3 := s.tensorInProof_3 l e birationalInProof_3 dualInProof_7
  have tensorInProof := s.tensorInProof e birationalInProof_3
  have factorialInProof_73 := s.factorialInProof_73 birationalInProof_5 tensorInProof_3 tensorInProof
  have tensorInProof_5 := s.tensorInProof_5 l x
  have tensorInProof_6 := s.tensorInProof_6 l
  have tensor := s.tensor l
  have tensorInProof_8 := s.tensorInProof_8 l tensor
  have tensorInProof_2 := s.tensorInProof_2 l tensorInProof_5 tensorInProof_6 tensorInProof_8
  have positive := s.positive l
  have basisInProof := s.basisInProof l e birationalInProof_3 tensorInProof_7
  have tensorInProof_4 := s.tensorInProof_4 l
  have algebraMapIdentity_61 := s.algebraMapIdentity_61 l e birationalInProof_3 dualInProof_7 tensorInProof_6 basisInProof tensorInProof_4
  have integralIdentityCoeffIdentity := s.integralIdentityCoeffIdentity l birationalInProof_3 birationalInProof_5 factorialInProof_73 tensorInProof_2 positive algebraMapIdentity_61
  have tensorInProof_10 := s.tensorInProof_10 l e integralIdentityCoeffIdentity
  have tensorInProof_12 := s.tensorInProof_12 l integralIdentityCoeffIdentity
  exact ⟨tensorInProof_10, tensorInProof_12⟩

end Arithmetic.MilnorWood.FormsL2Norm
