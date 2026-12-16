module

public import P.PrimeDigitModels.GoodRuleTowers.GoodRuleTower

import P.PrimeDigitModels.GoodRuleTowers.EqvZMod

import P.PrimeDigitModels.GoodRuleTowers.MatrixConditionEqLab

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (eqvInProof_6)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

def normLeBoundedContinuousFunction {n : ℕ} (x y : PrimePowerFiltrationRule W n) (α : ℝ≥0) : PrimePowerFiltrationRule W n := fun E => (1 - α) • x E ⊞₂ α • y E

abbrev PrimePowerFiltrationRule.mul {n : ℕ} (c : ℝ≥0) (x : PrimePowerFiltrationRule W n) : PrimePowerFiltrationRule W n := fun E => c • x E

structure SubReadSurjReadData (D : PrimeDigitModel W) (n : ℕ) (η l : ℝ) where
  G : ℕ → PrimePowerFiltrationRule W n
  f : ℕ → PrimePowerFiltrationRule W n
  q : ℕ → PrimePowerFiltrationRule W n
  valueEqZero_21 : ∀ E, G 0 E = 0
  eqvReflSubmoduleMatrix : ∀ j ≤ n, IsCenteredEquivariant (G j)
  zMod_24 : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  mulIdentity_30 : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsUniformLocal E → G j (fun ω => β * E ω) = G j E
  diffHj : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  lamGt_2 : ∀ j ≤ n, Le (G j) (entropyFiltration W)
  matrixEqMul_2 : ∀ j ≤ n, ∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (G j E) = j * windowMass η ∧ radius (G j E) ^ 2 = j * windowMass η
  matrixGt_6 : ∀ j ≤ n, ∀ E, IsUniformLocal E →
    IsAsymptotic (truncEntropySum W n E) (G j E) (digitFiltration D n (fun i => if i < j then windowIndicator η l else 0) E)
  hLtInProof_4 : ∀ j < n, ∀ L L', IsUniformLocal (pairVariables L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  eqvReflInd : ∀ j < n, IsCenteredEquivariant (f j)
  eqvReflEqv : ∀ j < n, Le (f j) (entropyFiltration W)
  hPowEqLog : ∀ j < n, ∀ E, IsUniformLocal E → radius (f j E) ^ 2 = Real.log p + j * windowMass η
  zMod_85 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  eqvReflEqv_2 : ∀ j < n, Le (f j) (f j)
  addIdentity_44 : ∀ j < n, ∀ L L', IsUniformLocal (pairVariables L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  hLtInProof_7 : ∀ j < n, Le (G (j + 1)) (f j)
  hLtInProof_2 : ∀ j < n, IsCenteredEquivariant (q j)
  zMod_116 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  isUnitIdeal_2 : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsUniformLocal E → q j (fun ω => β * E ω) = q j E
  hLtInProof_6 : ∀ j < n, Le (q j) (q j)
  diagonalLePow : ∀ j < n, Le (q j) fun E => hiEndNNReal η l • entropyFiltration W E
  hLamBound : ∀ j < n, ∀ E, IsUniformLocal E → radius (q j E) ≤ 2 * l * √(n + 1)
  hLtInProof_3 : ∀ j < n, ∀ L L', IsUniformLocal (pairVariables L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ hiEndNNReal η l • G j L' = q j L ⊞₂ hiEndNNReal η l • G j L'
  zModGt_2 : ∀ j < n, ∀ α ≤ 1, IsCenteredEquivariant (normLeBoundedContinuousFunction (G j) (G (j + 1)) α) ∧ Le (normLeBoundedContinuousFunction (G j) (G (j + 1)) α) (entropyFiltration W) ∧
    Le (G j) (normLeBoundedContinuousFunction (G j) (G (j + 1)) α)
  matrixEqAdd_6 : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, IsUniformLocal E →
    conePairing (normLeBoundedContinuousFunction (G j) (G (j + 1)) α E) (normLeBoundedContinuousFunction (G j) (G (j + 1)) α' E) = (j + α * α') * windowMass η
  addIdentity_101 : ∀ j < n, ∀ α ≤ 1, ∀ L L', IsUniformLocal (pairVariables L L') →
    normLeBoundedContinuousFunction (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = normLeBoundedContinuousFunction (G j) (G (j + 1)) α L ⊞₂ G j L'
  spanGtIndicatorIdentity : ∀ j < n, ∀ α ≤ 1, ∀ E E', IsUniformLocal (pairVariables E E') → IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G j) (G (j + 1)) α E) ∧ IntegrableDoubleFactorialCondition (q j E) ∧
    IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ IntegrableDoubleFactorialCondition (q j E ⊞₂ hiEndNNReal η l • G j E')
  labToNNReal : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
    let X := lab (PrimePowerFiltrationRule.mul l.toNNReal x) (PrimePowerFiltrationRule.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pairVariables E₁ E₂) Z → (∀ v ∈ C, IsFixedByStabilizer Z (y v)) →
      fibZMod p C (fun v => X v ⊞₂ y v) s = fibZMod p C X s ⊞₂ fibZMod p C y s) ∧
    IsPolarToInvariants (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) ∧
    aevalEqRange W (aevalIdentity_4 η l) (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) = lab (q j) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G j)) E₁ E₂ (6 : ZMod p)
  toNNRealLePow : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → IsCenteredEquivariant (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q j))) ∧ ∀ E, IsUniformLocal E →
    dist (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  submoduleZMod_38 : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (pairVariables E E') →
    projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  zeroGe : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsUniformLocal (pairVariables E₁ E₂) →
    2 * Real.exp (windowMass η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (normLeBoundedContinuousFunction (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    radius (fibZMod p C x s) ^ 2 = C.card ^ 2 * radius (x s) ^ 2 - 2 * C.card * α * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s)
      (lab (normLeBoundedContinuousFunction (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (normLeBoundedContinuousFunction (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowMass η) / C.card
  labDist : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsUniformLocal (pairVariables E₁ E₂) → 3 ≤ C.card →
    let Φ := lab (q j) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G j)) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η)

open PrimeCharPCondition_3 in
private theorem GoodRuleTower.xLePow_3 [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) (T : GoodRuleTower D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact PrimeCharPCondition_3.xLePow_3 hn (T.good j).flat
  | succ i hji ih =>
    have hinImpl : i ≤ n := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := PrimeCharPCondition_3.xLePow_3 hn
      ((O.liftInProof_2 h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [addIdentity_22 i.le_succ hn] at hle
    exact Le.trans (eqvTop (hji.trans hinImpl) (T.good j).isCenteredEquivariant).eqv (eqvTop hinImpl (T.good i).isCenteredEquivariant)
      (eqvTop hn (T.good (i + 1)).isCenteredEquivariant).eqv (ih hinImpl) hle

namespace PrimeCharPCondition_3

variable {j n : ℕ}

private theorem tagEqEq (x y : PrimePowerFiltrationRule W j) (α : ℝ≥0) : normLeBoundedContinuousFunction (x.up n) (y.up n) α = (normLeBoundedContinuousFunction x y α).up n := rfl

private theorem tagEq (c : ℝ≥0) (x : PrimePowerFiltrationRule W j) : PrimePowerFiltrationRule.mul c (x.up n) = (PrimePowerFiltrationRule.mul c x).up n := rfl

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
  (hj : j + 1 ≤ n) {G' q x : PrimePowerFiltrationRule W (j + 1)} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

include h hG hj

private theorem valueEqExp {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← addIdentity_22 j.le_succ hj G]
  exact addIdentity_77 (y := PrimePowerFiltrationRule.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE

private theorem leSuccHG {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    IntegrableDoubleFactorialCondition (x.up n E₁) ∧ IntegrableDoubleFactorialCondition (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← addIdentity_22 j.le_succ hj G]
  exact hx.spanGtIndicatorIdentity h hG (O.liftGtAdd h hG ϱ) (polynomialIdentity_8 hj hj hE)

private theorem liftIdentity_15 (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • windowIndicator η l) x ∧ normLeBoundedContinuousFunction (G.up n) (G'.up n) α = x.up n := by
  refine ⟨_, liftGtAdd_2 h hG hG' hα, ?_⟩
  rw [← addIdentity_22 j.le_succ hj G, tagEqEq]
  rfl

variable (hG' : O.Lift 1 (windowIndicator η l) G') (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q)

section hGInProof_12

variable {α α' : ℝ≥0} (hα : α ≤ 1)

private theorem zModGtAdd_3 : normLeBoundedContinuousFunction (G.up n) (G'.up n) α =
    PrimePowerFiltrationRule.up n (fun E : MixedSampleSpace → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) := by
  rw [← addIdentity_22 (Nat.le_succ j) hj G]
  rfl

include hG' hα

private theorem zModGt_2 : IsCenteredEquivariant (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) ∧ Le (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) (entropyFiltration W) ∧
    Le (G.up n) (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) := by
  have L := liftGtAdd_2 h hG hG' hα
  have hLNonneg := LiftingModel.liftGtAdd h hG O 1
  rw [zModGtAdd_3 h hG hj]
  refine ⟨eqvTop hj L.isCenteredEquivariant, oneSmulEqv hj L.isCenteredEquivariant.eqv (by simpa only [one_smul] using L.le), ?_⟩
  rw [← addIdentity_22 (Nat.le_succ j) hj G]
  refine xLePow_3 hj ?_
  have := hLNonneg.mono h hG L le_rfl (fun μ _ => by simp)
  simpa only [one_smul] using this

private theorem matrixEqAdd_6 (hα' : α' ≤ 1) (hE : IsUniformLocal E₁) :
    conePairing (normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁) (normLeBoundedContinuousFunction (G.up n) (G'.up n) α' E₁) = (j + α * α') * windowMass η := by
  rw [zModGtAdd_3 h hG hj, zModGtAdd_3 h hG hj]
  exact matrixEqAdd h hG hG' hα hα' (polynomialIdentity_4 hj hE)

private theorem addIdentity_101 (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    normLeBoundedContinuousFunction (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  have L := liftGtAdd_2 h hG hG' hα
  have hx : ∀ L₁ L₂, IsUniformLocal (pairVariables L₁ L₂) →
      (fun E : MixedSampleSpace → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) (fun ω => L₁ ω + p * L₂ ω) ⊞₂
        G.up (j + 1) L₂ = (1 - α) • G.up (j + 1) L₁ ⊞₂ α • G' L₁ ⊞₂ G.up (j + 1) L₂ := fun L₁ L₂ hL => by
    simpa only [one_smul] using L.shift h hG (le_refl 1) hL
  rw [zModGtAdd_3 h hG hj, ← addIdentity_22 (Nat.le_succ j) hj G]
  exact addIdentity_77 hj hx hE

include hq in
private theorem spanGtIndicatorIdentity (hE : IsUniformLocal (pairVariables E₁ E₂)) : IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁) ∧ IntegrableDoubleFactorialCondition (q.up n E₁) ∧
    IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ IntegrableDoubleFactorialCondition (q.up n E₁ ⊞₂ hiEndNNReal η l • G.up n E₂) := by
  have hEImpl := polynomialIdentity_8 hj hj hE
  have A := (liftGtAdd_2 h hG hG' hα).spanGtIndicatorIdentity h hG (LiftingModel.liftGtAdd h hG O 1) hEImpl
  have B := hq.spanGtIndicatorIdentity h hG (LiftingModel.liftGtAdd h hG O (hiEndNNReal η l)) hEImpl
  simp only [one_smul] at A
  rw [zModGtAdd_3 h hG hj, ← addIdentity_22 (Nat.le_succ j) hj G]
  exact ⟨A.1, B.1, A.2, B.2⟩

private theorem zeroGe (C : Finset (OnePoint (ZMod p))) (s) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hC : 2 * Real.exp (windowMass η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    radius (fibZMod p C x s) ^ 2 = C.card ^ 2 * radius (x s) ^ 2 - 2 * C.card * α * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s) (lab (normLeBoundedContinuousFunction (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (normLeBoundedContinuousFunction (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * windowMass η) / C.card := by
  have hEImpl := polynomialIdentity_8 hj hj hE
  have key := hG'.toNNRealLabGe h hG hEImpl C hα hC s
  let ValuationMvPolynomialCondition : ℝ≥0 → PrimePowerFiltrationRule W (j + 1) := fun β E => (1 - β) • G.up (j + 1) E ⊞₂ β • G' E
  have e1 : ∀ β, lab (normLeBoundedContinuousFunction (G.up n) (G'.up n) β) (G.up n) E₁ E₂ =
      lab (ValuationMvPolynomialCondition β) (G.up (j + 1)) (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := fun β => by
    rw [zModGtAdd_3 h hG hj, ← addIdentity_22 (Nat.le_succ j) hj G]
    exact labIdentity_4 hj (ValuationMvPolynomialCondition β) (G.up (j + 1)) E₁ E₂
  have e2 : ∀ β γ, lab (normLeBoundedContinuousFunction (G.up n) (G'.up n) β) (normLeBoundedContinuousFunction (G.up n) (G'.up n) γ) E₁ E₂ =
      lab (ValuationMvPolynomialCondition β) (ValuationMvPolynomialCondition γ) (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := fun β γ => by
    rw [zModGtAdd_3 h hG hj, zModGtAdd_3 h hG hj]
    exact labIdentity_4 hj (ValuationMvPolynomialCondition β) (ValuationMvPolynomialCondition γ) E₁ E₂
  simp only [e1, e2]
  simpa only using key

end hGInProof_12

include hq

include hG' in
private theorem labToNNReal {x : PrimePowerFiltrationRule W n} (hx : x = (lowDigitExtension G).up n ∨ x = G'.up n) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    let X := lab (PrimePowerFiltrationRule.mul l.toNNReal x) (PrimePowerFiltrationRule.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pairVariables E₁ E₂) Z → (∀ v ∈ C, IsFixedByStabilizer Z (y v)) →
      fibZMod p C (fun v => X v ⊞₂ y v) s = fibZMod p C X s ⊞₂ fibZMod p C y s) ∧
    IsPolarToInvariants (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) ∧ aevalEqRange W (aevalIdentity_4 η l) (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) =
      lab (q.up n) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', hx', rfl⟩ : ∃ x', (x' = lowDigitExtension G ∨ x' = G') ∧ x = x'.up n := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
  obtain ⟨S, hS, hA, hL⟩ := measurableSetGtToNNReal h hG hG' hx'
  have hEImpl := polynomialIdentity_8 hj hj hE
  have e : lab (PrimePowerFiltrationRule.mul l.toNNReal (x'.up n)) (PrimePowerFiltrationRule.mul l.toNNReal (G.up n)) E₁ E₂ =
      lab (fun E => l.toNNReal • x' E) (fun E => l.toNNReal • G.up (j + 1) E) (lowDigits p (j + 1) ∘ E₁)
        (lowDigits p (j + 1) ∘ E₂) := by
    rw [← addIdentity_22 (Nat.le_succ j) hj G]
    exact labIdentity_4 hj (PrimePowerFiltrationRule.mul l.toNNReal x') (PrimePowerFiltrationRule.mul l.toNNReal (G.up (j + 1))) E₁ E₂
  have e2 : lab (q.up n) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up n)) E₁ E₂ =
      lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := by
    rw [← addIdentity_22 (Nat.le_succ j) hj G]
    exact labIdentity_4 hj q (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up (j + 1))) E₁ E₂
  have powEqDet := matrixConditionEqLab h hG hq hS hA hL hEImpl
  dsimp only
  rw [e, e2]
  refine ⟨fun Z y C s hZImpl hy => hL.labIdentity h hG hEImpl C (hZImpl.mono ?_ fun _ _ e => e) y hy s, powEqDet.1, powEqDet.2⟩
  intro ω ω' e
  simp only [pairVariables, Prod.mk.injEq, Function.comp] at e ⊢
  exact ⟨by rw [e.1], by rw [e.2]⟩

private theorem toNNRealLePow {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (isOpenMemTarget : ∀ L, IsUniformLocal L →
      dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    IsCenteredEquivariant (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q.up n))) ∧ ∀ E, IsUniformLocal E →
      dist (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have M := O.liftGt h hG hq hρ
  have hy : Eqv (PrimePowerFiltrationRule.mul ρ (q.up n)) := (eqvTop hj (hq.smul h hG ρ).isCenteredEquivariant).eqv
  have e : ∀ E, IsUniformLocal E → shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q.up n)) E =
      shiftProj W l.toNNReal (fun E => ρ • q E) (lowDigits p (j + 1) ∘ E) := fun E hE =>
    polynomialIdentityIdentity_10 hj (hq.smul h hG ρ).isCenteredEquivariant.eqv _ hE
  refine ⟨⟨eqvInProof_6 hy _, fun E hE => ?_⟩, fun E hE => ?_⟩
  · rw [e E hE]
    exact M.isCenteredEquivariant.isCentered _ (polynomialIdentity_4 hj hE)
  · rw [e E hE]
    exact isOpenMemTarget _ (polynomialIdentity_4 hj hE)

private theorem labDist (C : Finset (OnePoint (ZMod p))) (s) (hE : IsUniformLocal (pairVariables E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := lab (q.up n) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up n)) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η) := by
  have hEImpl := polynomialIdentity_8 hj hj hE
  have e2 : lab (q.up n) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up n)) E₁ E₂ =
      lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := by
    rw [← addIdentity_22 (Nat.le_succ j) hj G]
    exact labIdentity_4 hj q (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up (j + 1))) E₁ E₂
  have key := hq.labDist_2 h hG hEImpl C hC s
  intro Φ
  rw [show Φ = _ from e2]
  exact key

end PrimeCharPCondition_3

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
