import P.GaussianGeometryMethod.LiftsAndGenerators.LiftGenerators
import P.GaussianGeometryMethod.LiftsAndGenerators.NumberFieldCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.HouseRank

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard BoundedDegreeImpl
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

def BoundedDegreeImpl.cardIffValuationIdentity {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace LiftData
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n)
structure FieldIdentitySubmatrixCondition : Prop where
  arithmeticAllDegreesFormLe : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.algebraicIndependentEqZero ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  powLeAdd : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) ≤ L.J
  lamBinEntropy_2 : (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 40 * L.S.ratFuncSubmodule * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  arithmeticOrder : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 0 ≤ L.S.memOfValuationLeOne ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.binEntropyBound p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ logFinrank_2 A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  elimInProof_3 : FinSupportMonomialMvPolynomialData A L.S.c₀ ∧ logFinrank_5 A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
def logInProof : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def CosSinDistCondition (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (cardIffValuationIdentity o) (L.S.κ * D + c * L.logInProof) c
structure ParWidthFactorialBoundTestData (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  factorialBound : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  logLeFinrank : c + 10 ≤ L.U
def NullCondition {B : Type} [Fintype B] (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (top bot : B → σ) (Y : ℝ) (g : ℤ → subgroupEquiv) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, subalgebraMvPolynomial (submoduleInProof_21 (g N) Z) (eNNRealIdentity φ Z) L.π ∧ TopBotCondition φ w (matrixInProof_31 top bot (fun _ => N) w)
def MatrixAlgCondition {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, LocMeasureCondition Z z 0 → ∃ g, L.NullCondition Z w top bot Y g
def BoundedDegreeCondition_8 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.CosSinDistCondition (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end LiftData

namespace BoundedDegreeImpl
def InjectiveElimCondition {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def univFilter_9 {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
def submoduleIdentityCard {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
def submoduleIdentity {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure ValuationIdentityElimCondition (F : Type) [Field F] [NumberField F] (n : ℕ) where
  r : ℕ
  card : 2 ^ r ≤ 8 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  x : ℝ
  one : mon ∅ = 1
  flat : ∀ I, RedBaseCondition n (mon I)
  le : (∀ I, varLocalHeight (mon I) ≤ x) ∧ 3 * x ≤ logFinrank_4 n F
  hCIdentity : ∀ (y : 𝓞 F) (z : ℝ), RedBaseCondition n y → varLocalHeight y ≤ z → 2 * x ≤ z → ∃ c : Finset (Fin r) → ℤ,
    y = ∑ I, (c I : 𝓞 F) * mon I ∧ (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + logFinrank_5 F - x)
def NumberFieldCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Nonempty (ValuationIdentityElimCondition F n)

def SubmoduleSubgroupEquivCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → submoduleInProof_16) (Z' : 𝒜' → submoduleInProof_16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ → 𝒜' → A.idealMvPowerSeries)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : subgroupEquiv) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.RangeStepCondition y → A.D y ≤ k * D →
  L.S.SubmoduleFinrankBoundCondition Z w (k • a) y (k * e) (90 * L.π) m → L.S.FamImpl Z L.π → (∀ α, Loc (Z α)) → subalgebraMvPolynomial (submoduleInProof_21 g (eNNRealIdentity φ Z)) Z' L.π →
  TopBotCondition φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.FamIsClosedIInterData L.ρ D y' ∧ L.S.SubmoduleFinrankBoundCondition Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def BaseLiftCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries),
  ((∀ P, MatrixCondition_2 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.idealMvPowerSeries), Function.Injective f →
      z' ∘ f = z → (∀ α v, natDegreeIdentity w' α v = natDegreeIdentity w α (v ∘ f)) → L.Lift z' w' a D c
def BoundedDegreeCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜' → A.idealMvPowerSeries) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.SubringLamCondition (Sum.elim z z') (inlInr_5 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (inlInr_4 w w') (inlInr_5 a a') (D + D') (c + c' + 1)
def ElimLogCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.idealMvPowerSeries) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.SubringLamCondition (Sum.elim z z') (arithmeticAllDegreesForm_4 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithmeticAllDegreesForm_4 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (arithmeticAllDegreesForm_4 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def CardCondition_9 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜 → A.idealMvPowerSeries) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.SubringLamCondition z a D c → Fintype.card σ' ≤ L.U → (∀ α β, natDegreeIdentity w α (k β) = 0) →
  (Matrix.of fun β β' => natDegreeIdentity w' β (k β')).det ≠ 0 → normFinrank (Matrix.of fun β β' => natDegreeIdentity w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def ElimLogCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.idealMvPowerSeries)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.SubringLamCondition (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure TopBotFinrankBoundBotData {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.idealMvPowerSeries) (E : FilterPrimesPrimesCondition A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.idealMvPowerSeries → (A.finrankBound P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → conePairing (z s) (z 0) = valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 - univFilter_9 top o * S.κ
  aevalEqAlgebraMap : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.finrankBound P).M.F) (s : A.idealMvPowerSeries) (t : WittVectorSubfieldCarrier P.1), IsUnit (Q : WittVectorSubfieldCarrier P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) →
    ∑ v, valuationLtOne S (cardIffValuationIdentity o) 0 * (valuationLtOne S (cardIffValuationIdentity o) 0 - dist (u v) (z (N v * Q))) - univFilter_9 top o * S.κ ≤
      conePairing (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.idealMvPowerSeries) (t : WittVectorSubfieldCarrier P.1), IsUnit (Q : WittVectorSubfieldCarrier P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (onePointSubfield_2 t))
      ((∑ v, c v) • z s) ≤ √(2 * (univFilter_9 top o * S.κ))
def TopBotCondition_4 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.idealMvPowerSeries) (E : FilterPrimesPrimesCondition A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  MatrixCondition_2 P w → IsUniformLocal (fun ω α => E α ω) → InjectiveElimCondition top bot o → (∀ α, o α ≤ n) →
  TopBotFinrankBoundBotData S P w E top bot o fun t => S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => t) w) (cardIffValuationIdentity o) P E
def RankInjOnCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (cardIffValuationIdentity (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, subMembership (fun j : Fin n => cardIffValuationIdentity o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → singleIdentityLeD S (fun q => cardIffValuationIdentity o q) (fun q => cardIffValuationIdentity o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), InjectiveElimCondition top bot o →
    (∀ β, SubMembershipCondition (fun j : Fin n => cardIffValuationIdentity o (top β, j)) fun j => cardIffValuationIdentity o (bot β, j)) ∧
    ∑ β, (eNNRealLeMetric n S.κ (fun j => cardIffValuationIdentity o (top β, j)) - eNNRealLeMetric n S.κ fun j => cardIffValuationIdentity o (bot β, j)) = univFilter_9 top o * S.κ
def MatrixMatrixConditionCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.idealMvPowerSeries) (E : FilterPrimesPrimesCondition A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.idealMvPowerSeries), P ∈ S.W → MatrixCondition_2 P w →
  IsUniformLocal (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  MatrixCondition_2 P (g * Matrix.of w) ∧ S.mvPolynomialEqAeval (g * Matrix.of w) (cardIffValuationIdentity o) P E = S.mvPolynomialEqAeval w (cardIffValuationIdentity o) P E
def SubmoduleIsUnitCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.idealMvPowerSeries, (∀ α, IsUnit (P.2 (u α))) →
    (S.MatrixConditionZModCondition P Z (submoduleIdentityCard u w) (cardIffValuationIdentity o) y e p ↔ S.MatrixConditionZModCondition P Z w (cardIffValuationIdentity o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : WittVectorSubfieldCarrier P.1) →
    S.MatrixConditionZModCondition P Z (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (cardIffValuationIdentity o) y e p →
    S.MatrixConditionZModCondition P Z (matrixInProof_31 (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (submoduleIdentityCard (Function.update 1 γ M) w))
      (cardIffValuationIdentity (o ∘ Equiv.swap α γ)) y e p

def TopBotCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜' → A.idealMvPowerSeries)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, natDegreeIdentity w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.MatrixAlgCondition (Sum.elim z z') (inlInr_4 w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def SubmoduleTopCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → subgroupEquiv) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → InjectiveElimCondition top bot o → A.FamIsClosedIInterData L.ρ L.top y → L.S.EvalGtNcardCondition m (fun P => MatrixCondition_2 P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.MatrixConditionZModCondition P Z (matrixInProof_31 top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (cardIffValuationIdentity o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.MvPolynomialPolynomialConstBallData (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.idealMvPowerSeries, varLocalHeight s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.FamIsClosedIInterData (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.ringHomBound s) ∧
      L.S.SubmoduleFinrankBoundCondition Z (matrixInProof_31 top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • cardIffValuationIdentity o) (C.ringHomBound s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def SubmoduleTopCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → submoduleInProof_16) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → subgroupEquiv)
  (t : ι → ℤ) (s : A.idealMvPowerSeries) (Y : ℝ) (c : ℕ), LocMeasureCondition Z z 0 → L.ParWidthFactorialBoundTestData z o 0 0 → c ≤ L.U → InjectiveElimCondition top bot o →
  A.FamIsClosedIInterData L.ρ L.top y →
  L.S.SubmoduleFinrankBoundCondition Z w (cardIffValuationIdentity o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.NullCondition Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.FamIsClosedIInterData L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → radius y'.shiftByNegFirstMoment ≤ L.U * L.S.lam → s ≠ 0 → varLocalHeight s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.idealMvPowerSeries) ∧ ∀ m : ℕ, 0 < m →
    (A.natDegreeNeEval_2 q).b y' ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * (conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
def PrimesSubgroupEquivCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → subgroupEquiv)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.logInProof_2 q ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.logInProof_2 q ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) (u i) + G → radius y.shiftByNegFirstMoment = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.natDegreeNeEval_2 q).b y' ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def TopBotCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (top bot : B → σ) (s : A.idealMvPowerSeries) (Y D : ℝ) (c : ℕ), L.ParWidthFactorialBoundTestData z o D c → InjectiveElimCondition top bot o →
  L.MatrixAlgCondition z w top bot Y → varLocalHeight s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.CosSinDistCondition z w o D c →
  L.CosSinDistCondition z (matrixInProof_31 top bot (fun _ => s) w) o D (c + 1)
def BoundedDegreeCondition_5 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.ParWidthFactorialBoundTestData z o D (c - 5) → o γ + 1 = o α →
  L.MatrixAlgCondition z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.CosSinDistCondition z w o D c →
  L.CosSinDistCondition z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def MatrixConditionCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, MatrixCondition_2 P w) → L.CosSinDistCondition z w 0 0 0) ∧ (L.CosSinDistCondition z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.CosSinDistCondition z w o D' c') ∧ L.CosSinDistCondition z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.idealMvPowerSeries, (∀ α, o α ≤ n) → g.det ≠ 0 → normFinrank g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.CosSinDistCondition z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) →
      L.CosSinDistCondition z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.idealMvPowerSeries), Function.Injective f →
      (∀ α v, natDegreeIdentity w α v = natDegreeIdentity w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.CosSinDistCondition (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.idealMvPowerSeries) o' D' c',
      L.SubringLamCondition (Sum.elim z z') (cardIffValuationIdentity (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logInProof) (c + c') →
      L.CosSinDistCondition z' w' o' D' c' → L.CosSinDistCondition (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D') (c + c' + 2))
def BaseCardCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (o : σ → ℕ) (α : σ) (δ : A.idealMvPowerSeries) (Y D : ℝ) (c : ℕ), L.ParWidthFactorialBoundTestData z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → varLocalHeight δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, natDegreeIdentity w β F = if α = β then N * δ else 0) →
  L.CosSinDistCondition z w o D c → L.CosSinDistCondition z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def LiftSingleCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def CardMembershipBaseCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') → L.BoundedDegreeCondition_8 z (6 * n * (p + 1) ^ n)

structure SignIdentityWittVectorCondition {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n) {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 8 * T ≤ L.J
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.BoundedDegreeCondition_8 (L.J - (G.ℓ + 4 * L.x) * i) c₀
def CardSubmoduleIdentityCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignIdentityWittVectorCondition L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.CosSinDistCondition (fun I : {I // I ⊆ S} => submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => phaseInProof G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : NumberFieldMatrixUnitHouseData s m ℓ H T)
abbrev NumberFieldFinrankCondition_17 : Type := {I : CardCarrier_2 m r // Φ.cut ≤ Φ.rank I}
def matrixInProof_292 (I : NumberFieldFinrankCondition_17 Φ) (J : Finset (Fin r)) : 𝓞 F := ∑ I', Φ.g I.1 I' * phaseInProof s I'.1 J
def cardFlag (I : NumberFieldFinrankCondition_17 Φ) : ℕ := m - I.1.1.card
def cardFlagFlag (z : Finset (Fin r) → ℝ) : ℝ := ∑ I : NumberFieldFinrankCondition_17 Φ, (cardFlag Φ I : ℝ) * z I.1.1
end Flag
def SubmoduleIdentityPhaseCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignIdentityWittVectorCondition L G c₀ →
  ∀ (j : ℕ) (hj : j < n), L.CosSinDistCondition (submoduleIdentity L.J (G.ℓ + 4 * L.x))
    (Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 (G.flag j hj))) (Sum.elim (fun _ => j + 1) (cardFlag (G.flag j hj)))
    ((j + 1) * L.J + cardFlagFlag (G.flag j hj) (submoduleIdentity L.J (G.ℓ + 4 * L.x))) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def CardCondition_58 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignIdentityWittVectorCondition L G c₀ →
  ∀ (j : ℕ) (hj : j < n) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.idealMvPowerSeries) (z : C → ℝ) (o c : ℕ) (D : ℝ),
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → (∀ b, L.x ≤ z b) → o ≤ n → |D| ≤ n * L.J → c ≤ 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n →
  L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (matrixInProof_292 (G.flag j hj)) fun _ : Unit => ω)
    (Sum.elim (cardFlag (G.flag j hj)) fun _ => o) (D + cardFlagFlag (G.flag j hj) (submoduleIdentity L.J (G.ℓ + 4 * L.x))) c →
  L.CosSinDistCondition z (fun _ : Unit => ω) (fun _ => o) D (c + 10 * n * (G.r + 1) ^ n)
def CardCondition_17 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.FieldIdentitySubmatrixCondition → ∀ {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignIdentityWittVectorCondition L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.idealMvPowerSeries) (z : C → ℝ) (z₀ : ℝ), (∃ b, ω b = 1) → (∀ b, RedBaseCondition n (ω b)) →
  (∀ b, L.x ≤ z b ∧ z b + varLocalHeight (ω b) ≤ z₀) → 2 ^ G.r + Fintype.card C + 2 ≤ L.N → 4 * z₀ ≤ L.J → ∀ j ≤ n,
  L.CosSinDistCondition z (fun _ : Unit => ω) (fun _ => j) (j * (z₀ + T)) (j * (35 * n * (c₀ + 1) * (G.r + 1) ^ n))

end BoundedDegreeImpl
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
