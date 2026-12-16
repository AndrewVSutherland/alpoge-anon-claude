import P.NumberFieldHouses.GaussianGeometryEstimates.Below

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

structure SubReadSurjReadData (A : SubmoduleMaskElimMaskData) (n : ℕ) where
  c₀ : ℝ
  bGt : ModelCondition A c₀
  W : Finset A.PrImpl
  pmin : ℕ
  memOfValuationLeOne : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ memOfValuationLeOne
  lam : ℝ≥0
  κ : ℝ
  hValueNonneg_3 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, SubmoduleZModCarrier (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, ModFibreTransportBotData (ζ P.1) (ξ P.1) κ lam
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η

def natDegreeIdentity {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def ValuationSubringFintyCondition {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def TopBotCondition {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := ValuationSubringFintyCondition φ ∧ ∀ α v, natDegreeIdentity w' α v = natDegreeIdentity w α (φ v)
def matrixInProof_31 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev FilterPrimesPrimesCondition (A : SubmoduleMaskElimMaskData) (n : ℕ) (P : A.PrImpl) (𝒜 : Type) : Type := 𝒜 → MixedSampleSpace → ZMod ((P.1 : ℕ) ^ n)
def MatrixCondition_2 {A : SubmoduleMaskElimMaskData} {𝒜 σ : Type} (P : A.PrImpl) (w : σ → 𝒜 → A.idealMvPowerSeries) : Prop :=
  OrthonormalCondition (Matrix.of fun α l => P.2 (w α l))

namespace SubReadSurjReadData
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n)
def card : ℝ := S.W.card / A.dim
def SubmoduleCondition (y : A.M.F) : Prop := A.FamIsClosedIInterData S.ratFuncSubmodule S.TrdegOverCondition y
def lamBinEntropy : ℝ := 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2
def lamBinEntropy_2 : ℝ := 12 * (S.TrdegOverCondition + S.lamBinEntropy) / S.η
def algebraicIndependentEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
def binEntropyBound (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.memOfValuationLeOne))
def EvalGtNcardCondition (m : ℝ) (q : A.PrImpl → Prop) : Prop :=
  ∃ B : Finset A.PrImpl, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def mvPolynomialEqAeval (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (P : A.PrImpl) (E : FilterPrimesPrimesCondition A n P 𝒜) : (A.finrankBound P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def FamImpl (Z : 𝒜 → submoduleInProof_16) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : FilterPrimesPrimesCondition A n P 𝒜, ZModCondition ((P.1 : ℕ) ^ n) Z E p
def MatrixConditionZModCondition (P : A.PrImpl) (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  MatrixCondition_2 P w ∧ ∀ E : FilterPrimesPrimesCondition A n P 𝒜, ZModCondition ((P.1 : ℕ) ^ n) Z E p →
      dist (A.resInProof P y) (S.mvPolynomialEqAeval w a P E) ≤ e
def SubmoduleFinrankBoundCondition (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => S.MatrixConditionZModCondition P Z w a y e p
def SubmoduleFinrankBoundCondition_2 (I : Finset MixedAlphabetIndex) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∃ (Γ : Type) (E : MixedSampleSpace → Γ) (x : (A.finrankBound P).M.F), Indep E (ResidueGeometry.submoduleSize I) ∧
    (∀ h : subgroupEquiv, moveVar h E = E → h • x = x) ∧ (∀ g : subgroupEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.resInProof P y) x ≤ e
def NatDegreeBoundedDegreeCondition_2 (F : 𝒜 → submoduleInProof_16) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∀ E : FilterPrimesPrimesCondition A n P 𝒜, ZModCondition ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.finrankBound P).M.F, (∀ h : subgroupEquiv, (∀ α, moveVar h (E α) = E α) → h • x = x) ∧ dist (A.resInProof P y) x ≤ e
def LeadInlCarrier (I : Finset MixedAlphabetIndex) (F : 𝒜 → submoduleInProof_16) (g : subgroupEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∃ E : FilterPrimesPrimesCondition A n P 𝒜, ZModCondition ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => moveVar g (E α) ω) (ResidueGeometry.submoduleSize I)
structure SubgroupEquivBoxPminData (I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → subgroupEquiv) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.SubmoduleCondition y → S.SubmoduleCondition z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : subgroupEquiv) (y : A.M.F), E.UnivFilterCondition.DisjointRenamingCondition I g → S.SubmoduleCondition y → Φ y - a' * radius y.shiftByNegFirstMoment ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.SubmoduleCondition y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * radius y.shiftByNegFirstMoment + a₁ * ε
end SubReadSurjReadData

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def singleIdentityLeD (S : SubReadSurjReadData A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y
def valuationLtOne (S : SubReadSurjReadData A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(singleIdentityLeD S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
