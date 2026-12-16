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
structure LamLowDepData : Prop where
  arithmeticAllDegreesFormLe : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.algebraicIndependentEqZero ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  powLeAdd : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) ≤ L.J
  lamBinEntropy_2 : (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 40 * L.S.ratFuncSubmodule * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  arithmeticOrder : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 0 ≤ L.S.memOfValuationLeOne ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.binEntropyBound p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ logFinrank_2 A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, LocMeasureCondition Z z 0 → ∃ y, A.FamIsClosedIInterData L.ρ (D + c * L.h) y ∧ L.S.SubmoduleFinrankBoundCondition Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure SubringLamCondition (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  factorialBound : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  logLeFinrank : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → submoduleInProof_16), LocMeasureCondition Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.FamIsClosedIInterData R (L.h / 2) y ∧ L.S.SubmoduleFinrankBoundCondition Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
def finInf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def cardMembership (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in cardMembership x p (z / 2 + 3 * x) ∪ cardMembership x p (z - Real.log (finInf z))
end LiftData

def inlInr_4 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def inlInr_5 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def cardInProof_118 {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
def cardInProof_18 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def SubmoduleCondition_15 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → submoduleInProof_16) (Z' : 𝒜' → submoduleInProof_16)
  (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜' → A.idealMvPowerSeries) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.MatrixConditionZModCondition P Z w a y e p → S.MatrixConditionZModCondition P Z' w' a' y' e' p → dist (A.resInProof P (y ⊞₂ y')) (A.resInProof P y ⊞₂ A.resInProof P y') ≤ t →
  S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a a') (y ⊞₂ y') (e + e' + t) p
def SubmoduleSubgroupEquivCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → submoduleInProof_16) (Z' : 𝒜' → submoduleInProof_16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ → 𝒜' → A.idealMvPowerSeries)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : subgroupEquiv) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.RangeStepCondition y → A.D y ≤ k * D →
  L.S.SubmoduleFinrankBoundCondition Z w (k • a) y (k * e) (90 * L.π) m → L.S.FamImpl Z L.π → (∀ α, Loc (Z α)) → subalgebraMvPolynomial (submoduleInProof_21 g (eNNRealIdentity φ Z)) Z' L.π →
  TopBotCondition φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.FamIsClosedIInterData L.ρ D y' ∧ L.S.SubmoduleFinrankBoundCondition Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def BaseLiftCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries),
  ((∀ P, MatrixCondition_2 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.idealMvPowerSeries), Function.Injective f →
      z' ∘ f = z → (∀ α v, natDegreeIdentity w' α v = natDegreeIdentity w α (v ∘ f)) → L.Lift z' w' a D c
def BoundedDegreeCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜' → A.idealMvPowerSeries) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.SubringLamCondition (Sum.elim z z') (inlInr_5 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (inlInr_4 w w') (inlInr_5 a a') (D + D') (c + c' + 1)
def ElimInlCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.idealMvPowerSeries) (D : ℝ) (c : ℕ), L.SubringLamCondition (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, SubMembershipCondition (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → varLocalHeight s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (inlInr_4 w w) a D c →
  L.Lift (Sum.elim z z') (matrixInProof_31 Sum.inl Sum.inr (fun _ => s) (inlInr_4 w w)) a D (c + 1)
def MetricSpaceDistCondition : Prop := ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (y z : X) (r e : ℝ), radius z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - radius y / 2 + e ^ 2 / r
def ElimLogCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.idealMvPowerSeries) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.SubringLamCondition (Sum.elim z z') (arithmeticAllDegreesForm_4 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithmeticAllDegreesForm_4 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (arithmeticAllDegreesForm_4 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def CardCondition_9 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜 → A.idealMvPowerSeries) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.SubringLamCondition z a D c → Fintype.card σ' ≤ L.U → (∀ α β, natDegreeIdentity w α (k β) = 0) →
  (Matrix.of fun β β' => natDegreeIdentity w' β (k β')).det ≠ 0 → normFinrank (Matrix.of fun β β' => natDegreeIdentity w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def ElimLogCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.idealMvPowerSeries)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.SubringLamCondition (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

section Generators
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n) (G : ComputableMatrixCondition_4 A.F n (L.U ^ 13) L.H)
def LiftData.LiftCardCondition (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + cardInProof_18 L.x I) (fun _ : Unit => phaseInProof G.s ∅) (Pi.single ((), j) 1) D c
def LiftData.GeneratorsCondition (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators

def GeneratorsConditionCardCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCondition_4 A.F n (L.U ^ 13) L.H), L.GeneratorsCondition G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => phaseInProof G.s I.1 I'.1)
    (cardInProof_118 T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
def GeneratorsConditionBaseCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCondition_4 A.F n (L.U ^ 13) L.H), L.GeneratorsCondition G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) →
  L.LiftCardCondition G z j 0 (3 * (G.r + 1) ^ n)
def GeneratorsConditionCondition_5 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCondition_4 A.F n (L.U ^ 13) L.H), L.GeneratorsCondition G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.LiftCardCondition G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.LiftCardCondition G (z - Real.log (LiftData.finInf z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z))) c') →
  L.LiftCardCondition G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def GeneratorsConditionCardMembership : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCondition_4 A.F n (L.U ^ 13) L.H) (p : ℕ), L.GeneratorsCondition G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ LiftData.cardMembership L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.LiftCardCondition G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
def CardMembershipCardCondition : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (LiftData.cardMembership x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ LiftData.cardMembership x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
