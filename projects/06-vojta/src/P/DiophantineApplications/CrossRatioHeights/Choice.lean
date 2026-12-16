module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F]

def mLeLog (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

def formInProof_3 (a b c u : Fin 2 → F) : F := mLeLog a u * mLeLog b c / (mLeLog a b * mLeLog u c)

def FormCondition {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → mLeLog (x i) (x j) ≠ 0

def formInProof_7 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  formInProof_3 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))

def finRotateInProof {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, mLeLog (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure MvPolynomialIsHomogeneousAlgebraic_2 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace MvPolynomialIsHomogeneousAlgebraic_2

variable {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ)

def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def LiftCondition_2 (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ mLeLog (f.lift^[i] x) (f.lift^[j] x) = 0

def ProjectivizationLiftCondition (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.LiftCondition_2 P.rep}.encard ≤ B

def ClosedConditionDimCondition_2 (g : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)

def TagMatrixIccData : Prop := f.LiftCondition_2 ![0, 1] ∧ f.LiftCondition_2 ![1, 1] ∧ f.LiftCondition_2 ![1, 0]

variable [NumberField F]

def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F

def SubMatrixLowRelEqCases : Prop :=
  f.TagMatrixIccData ∧ (∀ g M, f.ClosedConditionDimCondition_2 g M → g.TagMatrixIccData → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.LiftCondition_2 ![t, 1]} = ⊤

end MvPolynomialIsHomogeneousAlgebraic_2

def choice {δ k : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i

def IsWeightedHomogeneousCondition {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

variable [NumberField F] {k : ℕ}

def heightOneSpectrumValuation_5 (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (formInProof_7 x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)

def logHeightInProof_3 (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (formInProof_7 x q)

def NumberFieldFinrankCondition_242 : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ProjectivizationLiftCondition B

end Arithmetic.PreperiodicPoints
