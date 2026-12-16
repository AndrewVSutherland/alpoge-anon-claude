import P.GaussianGeometryMethod.LiftsAndGenerators.HeightTransferCondition
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldHeightOneSpectrum

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)
open Arithmetic.E.RuleSystemTransfer (depInProof_3 DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

structure RealDepData (A : SubmoduleMaskElimMaskData) (n : ℕ) where
  S : SubReadSurjReadData A n
  r : ℕ
  mon : Finset (Fin r) → A.idealMvPowerSeries
  hMonEqOne : mon ∅ = 1
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  realInProof_2 : ℝ
  realInProof_5 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool
def SubgroupEquivSubmoduleCondition {X : Type} [MetricSpace X] [MulAction subgroupEquiv X] {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity φ Z) p ∧ dist (g • pt) pt ≤ δ
def updateTopUpdate {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
def updateTop {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def topBot_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace RealDepData
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def erImpl (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.idealMvPowerSeries := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.idealMvPowerSeries := ∑ I, (c I : A.idealMvPowerSeries) * K.mon I
def mvPolynomialIffEval (σ : Type) [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (l : σ × K.C) : A.idealMvPowerSeries := if l.1 = α then K.row (IntMetricSpaceMulActionDepClass.int α) l.2 else 0
def existsMvPolynomialAeval (I : K.C) : ℝ := if I = ∅ then 0 else K.x
def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
def filterInProof_4 {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.realInProof_2 (z l.1 - K.existsMvPolynomialAeval l.2)
def CardNatAbsCondition (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.realInProof_2) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.realInProof_5 + i * K.L
def logBound (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I else -3 * K.J
def SubmoduleCondition_8 (c : ℕ) (y : A.M.F) : Prop := A.FamIsClosedIInterData (c * K.ρ) (c * K.D₀) y
def SubmoduleSubmoduleConditionCondition_2 (y : A.M.F) : Prop := A.FamIsClosedIInterData K.ρ₀ K.D₁ y
def SubmoduleSubmoduleConditionCondition (y : A.M.F) : Prop := A.FamIsClosedIInterData (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def subsemiringMvPolynomial {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.SubmoduleCondition_8 c y ∧ K.S.SubmoduleFinrankBoundCondition Z w a y e (i * K.π) (c * K.μ)
def affineHeightImpl {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α

structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBound_6 : n ≤ K.Q
  powBoundInProof_9 : (K.Q : ℝ) ^ 60 ≤ K.J
  powBoundInProof_15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberPinkHeightsIdentity : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.algebraicIndependentEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEntropy : K.S.lamBinEntropy ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  logBound : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) ≤ K.π
  logDetEqMax : 1 ≤ K.realInProof_2 ∧ 0 ≤ K.S.memOfValuationLeOne ∧ K.realInProof_2 + K.S.memOfValuationLeOne ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.realInProof_2 ≤ K.realInProof_5 ∧ K.realInProof_5 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  subInProof : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.realInProof_2 ∧
    logInProof_6 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  cardGt_2 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.erImpl 60
  field : logFinrank_2 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, varLocalHeight (K.mon I) ≤ K.existsMvPolynomialAeval I
  flat : 3 * K.x ≤ logFinrank_4 n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def SubmoduleLamCondition_3 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → submoduleInProof_16), K.CardNatAbsCondition b z →
  LocMeasureCondition V (fun I => max K.realInProof_2 (z - K.existsMvPolynomialAeval I)) 0 →
  ∃ y, A.FamIsClosedIInterData K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.erImpl 90 * K.lam * K.J) y ∧
    K.S.SubmoduleFinrankBoundCondition V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.erImpl 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def CardExpCondition : Prop := ∀ (y : A.idealMvPowerSeries) (z : ℝ), RedBaseCondition n y → varLocalHeight y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
structure Std : Prop where
  num : K.LamLowDepData
  one : K.SubmoduleLamCondition_3
  hCIdentity : K.CardExpCondition
end RealDepData

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (matrixInProof_2 dep) := ⟨Prod.snd⟩
structure DepTauCardDepData (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (FamElimInrDepNilData dep) ≤ K.Q

section depInProof_150
variable (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev DepMatrixCarrier : Type := FamElimInrDepNilData dep × Fin (K.Q ^ 13 + 1)
abbrev toLexInProof : Type := DepMatrixCarrier K dep ⊕ matrixInProof_2 dep
def rangeInclusion (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def top (l : ι) : ℕ := max (rangeInclusion K τ l) K.r₀
def zModGtSub (β : FamElimInrDepNilData dep) : ℕ → toLexInProof K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.FamElimInrDepNilData.submatrixIdentity β) - (i + 1)))
def logHeightLeFinrank_2 : toLexInProof K dep → ℝ
  | .inl x => K.realInProof_5 + ((top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.realInProof_5
  | .inr (_, true) => K.realInProof_2
def rangeInclusionDep (x : DepMatrixCarrier K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1.1) then depInProof_3 (G.FamElimInrDepNilData.matrixDep x.1.1) (top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1.1) - x.1.2) x.2 else 0
def aevalEqCoeff : toLexInProof K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr _, _) => 0
def depInProof_5 : toLexInProof K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr (β, false), j) => depInProof_3 (G.FamElimInrDepNilData.matrixDep β) 0 j
  | (.inr (_, true), _) => 0
def algebraMapIdentity : matrixInProof_2 dep → toLexInProof K dep
  | (β, false) => zModGtSub K dep τ β (top K τ (G.FamElimInrDepNilData.submatrixIdentity β))
  | (β, true) => .inr (β, true)
def polynomialMvPolynomial (ω : ι → ℝ≥0) : matrixInProof_2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β) then depInProof_3 (G.FamElimInrDepNilData.matrixDep β) (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j else 0
  | ((_, false), _) => 0
def depInProof_19 (ω : ι → ℝ≥0) : toLexInProof K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => polynomialMvPolynomial K dep τ ω (x, j)
def depInProof_8 (u : ℤ) (v : toLexInProof K dep → ℤ) : toLexInProof K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) then ∑ k ∈ Finset.range (top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) - x.2 + 1),
      u ^ (top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) - x.2 - k) * v (zModGtSub K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : IntMetricSpaceMulActionDepClass (DepMatrixCarrier K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
instance : IntMetricSpaceMulActionDepClass (toLexInProof K dep) := ⟨Sum.elim IntMetricSpaceMulActionDepClass.int fun _ => true⟩
def depInProof_11 (z : ι → K.C → ℤ) : (toLexInProof K dep × K.C → ℤ) → toLexInProof K dep × K.C → ℤ :=
  topBot_2 (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)
def depInProof_21 (y : ι → K.C → ℤ) : (toLexInProof K dep × K.C → ℤ) → toLexInProof K dep × K.C → ℤ :=
  topBot_2 (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep)) (fun β => .inr (β, true)) fun β => y (G.FamElimInrDepNilData.submatrixIdentity β)
def matrixDep_3 (z : ι → K.C → ℤ) : (matrixInProof_2 dep × K.C → ℤ) → matrixInProof_2 dep × K.C → ℤ :=
  topBot_2 (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep)) (fun β => (β, true)) fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)
def matrixDep_4 (z : ι → K.C → ℤ) : matrixInProof_2 dep → matrixInProof_2 dep × K.C → A.idealMvPowerSeries := G.finrankIdentity dep (fun l => K.val (z l)) (K.mvPolynomialIffEval (matrixInProof_2 dep))

structure DepSubmoduleSubgroupEquivDepData where
  I₀ : Finset MixedAlphabetIndex
  I : Finset MixedAlphabetIndex
  I' : Finset MixedAlphabetIndex
  Z : toLexInProof K dep × K.C → submoduleInProof_16
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → subgroupEquiv
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set MixedAlphabetIndex)
  dependsOnInr : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set MixedAlphabetIndex)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set MixedAlphabetIndex)) ∧ ∀ l, DifferentiableOnIccCondition I₀ (h l)
  hElimGt : LocMeasureCondition Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep τ)) 0
  depFilter : LocMeasureCondition (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep τ ∘ algebraMapIdentity K dep τ)) 0
  inlDep : K.subsemiringMvPolynomial (Z ∘ Prod.map Sum.inl id) (K.mvPolynomialIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) y₀ (K.erImpl 60) 100 1
  depInProof_9 : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erImpl 60) 100 1
  toPDet : K.SubmoduleSubmoduleConditionCondition_2 yp ∧ K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval _) (depInProof_5 K dep τ) yp (K.erImpl 60) 100 1
  depMatrix : ∀ ω, K.subsemiringMvPolynomial (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (K.mvPolynomialIffEval (matrixInProof_2 dep)) (polynomialMvPolynomial K dep τ ω) (Θ ω) (K.erImpl 60) 100 1
  depInProof_16 : ∀ ω, K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval _) (depInProof_19 K dep τ ω) (Θ ω) (K.erImpl 60) 100 1
  existsMatrixDiagonal : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.SubmoduleCondition_8 (K.Q ^ 43) (U l) ∧
    radius (U l).shiftByNegFirstMoment ≤ √2 ^ l * valuationLtOne K.S (aevalEqCoeff K dep τ) 0 + 2 ^ l * (2 * K.erImpl 60)
variable {K dep τ}
def DepSubmoduleSubgroupEquivDepData.F (R : DepSubmoduleSubgroupEquivDepData K dep τ) : matrixInProof_2 dep × K.C → submoduleInProof_16 := R.Z ∘ Prod.map (algebraMapIdentity K dep τ) id
def DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
def DepSubmoduleSubgroupEquivDepData.subInProof_19 (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure ValuationCondition (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realInProof_2
  step : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) → SubgroupEquivSubmoduleCondition (X := A.X q) R.Z ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (updateTopUpdate (updateTop (zModGtSub K dep τ β (i + 1)) (zModGtSub K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59)
  merge : ∀ l < K.j₀, A.B.scalarColumnImage q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.scalarColumnImage q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def DepSubmoduleSubgroupEquivDepData.ScalarColumnImageDepCondition (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.scalarColumnImage q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def DepSubmoduleSubgroupEquivDepData.DepLamCondition (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SubgroupEquivSubmoduleCondition R.Z (R.mvPolynomialEqAeval q m) (updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depInProof_150

section Laws
variable (K : RealDepData A n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCondition : ι → ℕ) (Λ : A.X q) (F : matrixInProof_2 dep × K.C → submoduleInProof_16)
def ExpLogCondition (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ PrimrecConstCondition l * Real.exp (K.logBound (PrimrecConstCondition l * Real.log (q : ℕ)) I))
def ExpLogCondition_2 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.logBound (PrimrecConstCondition l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ PrimrecConstCondition l
def LogDistCondition : Prop := Real.log (q : ℕ) * dist Λ L2Point.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def LamMatrixCondition_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmoduleSubmoduleConditionCondition y → 0 ≤ e → K.S.NatDegreeBoundedDegreeCondition_2 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.logInProof_2 q Λ y ≤ K.erImpl 10 * K.J * radius y.shiftByNegFirstMoment + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.erImpl 40 * K.J
def DepMatrixCondition_5 (wittVector_4 : matrixInProof_2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.subsemiringMvPolynomial F (K.mvPolynomialIffEval (matrixInProof_2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erImpl 50) 10 (K.Q ^ 10) →
  N * (K.affineHeightImpl wittVector_4 (G.wt dep s t) - K.erImpl 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.natDegreeNeEval_2 q).b y Λ
def SubgroupEquivLogCondition : Prop := ∀ z, ExpLogCondition_2 K q PrimrecConstCondition z →
  ∃ h : subgroupEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.erImpl 10 * K.J ∧ subalgebraMvPolynomial (submoduleInProof_21 h F) (eNNRealIdentity (matrixDep_3 K dep z) F) K.π
def MatrixDepCondition (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.subsemiringMvPolynomial F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) x (K.erImpl 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.shiftByNegFirstMoment + K.erImpl 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.natDegreeNeEval_2 q).b v Λ + K.J * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment - K.erImpl 10 * K.J * radius v.shiftByNegFirstMoment ≤ Real.log (q : ℕ) * (A.natDegreeNeEval_2 q).b v p
end Laws

structure DepPrimesMatrixDepData (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : matrixInProof_2 dep × K.C → submoduleInProof_16
  wittVector_4 : matrixInProof_2 dep → ℝ
  PrimrecConstCondition : ι → ℕ
  mv : (ι → K.C → ℤ) → subgroupEquiv
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  integralIdentity : (A.natDegreeNeEval_2 q).integralIdentity Λ = 0
  hElimGt : LocMeasureCondition F (K.filterInProof_4 wittVector_4) 0
  size : ∀ α, K.CardNatAbsCondition α.2 (wittVector_4 α) ∧ K.realInProof_2 ≤ wittVector_4 α
  valuationBound : ∀ l, τ l * K.J ≤ PrimrecConstCondition l * Real.log (q : ℕ) ∧ PrimrecConstCondition l * Real.log (q : ℕ) ≤ 2 * K.J
  existsFilter : mv 0 = 1
  submoduleMatrixDep : ∀ z, ExpLogCondition K q PrimrecConstCondition 2 z → subalgebraMvPolynomial (submoduleInProof_21 (mv z) F) (eNNRealIdentity (matrixDep_3 K dep z) F) K.π
  evalBoundInProof : LogDistCondition K q Λ
  top : LamMatrixCondition_2 K q Λ F
  mvPolynomialInProof_4 : DepMatrixCondition_5 K q Λ F wittVector_4
  small : SubgroupEquivLogCondition K q PrimrecConstCondition Λ F

abbrev matrixDep_5 (K : RealDepData A n) (dep : ι → ℕ) := ∀ P : A.PrImpl, FilterPrimesPrimesCondition A n P (matrixInProof_2 dep × K.C) → (A.finrankBound P).M.Sub Unit
def specialisesElim (K : RealDepData A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (b : ℝ) : matrixDep_5 K dep :=
  fun P E => (K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
def SubgroupEquivLocCondition {K : RealDepData A n} {dep : ι → ℕ} (U : matrixDep_5 K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, IsUniformLocal (fun ω α => E α ω) →
  ∀ h : subgroupEquiv, (∀ α, moveVar h (E α) = E α) → ((A.finrankBound P).act.hom h).app Unit (U P E) = U P E

namespace DepPrimesMatrixDepData
variable {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
abbrev IntegralIdentityLogCondition (z : ι → K.C → ℤ) : Prop := ExpLogCondition K a.q a.PrimrecConstCondition 1 z
def IntegralIdentityLogCondition_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.natDegreeNeEval_2 a.q).integralIdentity p = 0 ∧ MatrixDepCondition K a.q a.Λ a.F ω p ∧
  ∀ z, a.IntegralIdentityLogCondition z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.erImpl 10 * K.J
def SubringLamCondition (x : G.DepTightData dep (ι → K.C → ℤ)) : Prop := a.IntegralIdentityLogCondition x.y ∧ DepCondition_2 x.s x.t
def matrixDep_2 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.polynomialInProof_2 a.q (a.mv z • a.Λ) T
def submoduleInProof_47 (T : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.SubGenBotBotMemCases T ∧ -A.asIdealEqP T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcardCondition (c * K.μ) fun P =>
    ∀ E, ZModCondition ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → RealValuedLattice.rankDistance (A.polynomialIdentity P T) (U P E) ≤ ϱ
structure DepSubMembershipFinDepData where
  x : (FamElimInrDepNilData dep → ℝ≥0) → (FamElimInrDepNilData dep → ℝ≥0) → A.M.F
  subMembership : (FamElimInrDepNilData dep → ℝ≥0) → (FamElimInrDepNilData dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.RangeStepCondition (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SubmoduleSubmoduleConditionCondition_2 (x s t) ∧ K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep s t) (x s t) (K.erImpl 60) 100 1 ∧
    A.D (x s t) ≤ K.affineHeightImpl a.wittVector_4 (G.wt dep s t) + K.erImpl 60 * K.lam * K.J ∧ radius (x s t).shiftByNegFirstMoment ≤ K.Q * K.lam ∧
    A.logInProof_2 a.q a.Λ (x s t) ≤ 2 * K.erImpl 9 * K.lam * K.J
  subInProof : ∀ s t b, b * K.sig ≤ subMembership s t b ∧ subMembership s t b ≤ b * K.sig + 2 * K.erImpl 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erImpl 4 * K.J) ≤ A.polynomialInProof_2 a.q a.Λ ((x s t).step (subMembership s t b))
variable {a}
def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTightData dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.cardPos_2 (a.mv x.y) ((V.x x.s x.t).step (V.subMembership x.s x.t x.β))
def DepSubMembershipFinDepData.valuationBound_2 (V : a.DepSubMembershipFinDepData) (x : G.DepTightData dep (ι → K.C → ℤ)) : matrixDep_5 K dep := specialisesElim K x.y x.s x.t (V.subMembership x.s x.t x.β)
end DepPrimesMatrixDepData

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
