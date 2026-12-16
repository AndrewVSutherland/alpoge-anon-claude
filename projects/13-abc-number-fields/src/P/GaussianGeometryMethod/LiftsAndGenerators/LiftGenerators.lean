import P.GaussianGeometryMethod.LiftsAndGenerators.HeightTransfer

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

structure LiftData (A : SubmoduleMaskElimMaskData) (n : ℕ) where
  S : SubReadSurjReadData A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace LiftData
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, LocMeasureCondition Z z 0 → ∃ y, A.FamIsClosedIInterData L.ρ (D + c * L.h) y ∧
      L.S.SubmoduleFinrankBoundCondition Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure SubringLamCondition (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  factorialBound : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  logLeFinrank : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → submoduleInProof_16), LocMeasureCondition Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.FamIsClosedIInterData R (L.h / 2) y ∧ L.S.SubmoduleFinrankBoundCondition Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def finInf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def cardMembership (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in cardMembership x p (z / 2 + 3 * x) ∪ cardMembership x p (z - Real.log (finInf z))
end LiftData

def inlInr_4 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def inlInr_5 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def cardInProof_18 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def SubmoduleCondition_15 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → submoduleInProof_16) (Z' : 𝒜' → submoduleInProof_16)
  (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜' → A.idealMvPowerSeries) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.MatrixConditionZModCondition P Z w a y e p → S.MatrixConditionZModCondition P Z' w' a' y' e' p →
      dist (A.resInProof P (y ⊞₂ y')) (A.resInProof P y ⊞₂ A.resInProof P y') ≤ t →
  S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a a') (y ⊞₂ y') (e + e' + t) p
def MetricSpaceDistCondition : Prop := ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (y z : X) (r e : ℝ),
    radius z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - radius y / 2 + e ^ 2 / r

def CardMembershipCardCondition : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (LiftData.cardMembership x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ LiftData.cardMembership x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
