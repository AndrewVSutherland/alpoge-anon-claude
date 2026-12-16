module
public import P.LogMeasureWeights.ConePointAverages.CardGam
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

abbrev FinSignTypeAttributeData (r : ℕ) : Type := Fin (r + 1) → ℕ → ℝ → ℝ≥0

def matrixInProof_53 {R : Type*} [CommRing R] (r : ℕ) (s : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i)

def aevalIdentity_6 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  (matrixInProof_53 r s).mulVec Z

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def coneAevalIdentity {r : ℕ} (S : PrimePowerFiltrationSystem D) (n : ℕ) (a : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v : ℤ) : W.M.F :=
  ZeroFreeHalfPlane.Cone.lNeCard S n a fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω)

def coneRev_2 {r : ℕ} (S : PrimePowerFiltrationSystem D) (n : ℕ) (a : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) Z

abbrev SpecAlgebraicClosureCarrier : Type := Option ℤ

def SpecAlgebraicClosureCarrier.idealInclusion (p : ℕ) : SpecAlgebraicClosureCarrier → OnePoint (ZMod p)
  | none => OnePoint.infty
  | some v => OnePoint.some (v : ZMod p)

def coneRev {r : ℕ} (S : PrimePowerFiltrationSystem D) (n : ℕ) (a : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) : SpecAlgebraicClosureCarrier → W.M.F
  | none => coneRev_2 S n a Z
  | some v => coneAevalIdentity S n a Z v

def MeasurableConditionCondition {r : ℕ} (n : ℕ) (a : FinSignTypeAttributeData r) : Prop := ∀ i, ZeroFreeHalfPlane.MeasurableCondition n (a i)

def UnivFilterCondition_2 (p : ℕ) {r : ℕ} (a : FinSignTypeAttributeData r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ windowRange p, a i.succ j μ ≤ a i.castSucc j μ

def CastSuccSuccCondition_3 (p : ℕ) {r : ℕ} (a : FinSignTypeAttributeData r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ windowRange p, a i.castSucc j μ ≤ a i.succ j μ

def CastSuccSuccCondition (p : ℕ) {r : ℕ} (a : FinSignTypeAttributeData r) : Prop :=
  UnivFilterCondition_2 p a ∧ ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ windowRange p, a i.castSucc (j + 1) μ ≤ a i.succ j μ

def CastSuccSuccCondition_2 (p : ℕ) {r : ℕ} (g : ℝ → ℝ≥0) (a : FinSignTypeAttributeData r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ windowRange p, a i.castSucc j μ ≤ a i.succ j μ + g μ

def coneInProof_3 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : FinSignTypeAttributeData r) : ℝ := ∑ i, ZeroFreeHalfPlane.Cone.cardEqT p n (a i) (b i)

def coneRev_3 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : FinSignTypeAttributeData r) : ℝ := coneInProof_3 p n a (b ∘ Fin.rev)

def coneInProof_9 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : FinSignTypeAttributeData r) : ℝ := ∑ i, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a i)

def matrixZMod (r : ℕ) (i : Fin (r + 1)) : ℝ := (r : ℝ) / 2 - i

def matrixZModRange (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : FinSignTypeAttributeData r) : ℝ :=
  2 * ∑ i, matrixZMod r i * ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal)

def coneInProof_6 (r n : ℕ) (γ : ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i => (r - (i : ℕ)) • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ

def submoduleInProof_86 (r n : ℕ) (γ : ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun _ => r • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ

def AntitoneCondition {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Prop :=
  (∀ i, Antitone (c i)) ∧ ∀ i j, n ≤ j → c i j = 0

def gam_2 {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : FinSignTypeAttributeData r := fun i j => c i j • ArithmeticProofFramework.PrimePowerModules.gam U

def evalEqZero_2 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) × Fin n → ℝ≥0 :=
  fun q => c q.1 q.2 - c q.1 (q.2 + 1)

end ArtinLSeries.ProjectiveLineCones

