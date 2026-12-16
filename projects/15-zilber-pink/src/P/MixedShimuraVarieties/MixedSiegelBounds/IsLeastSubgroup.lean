import P.SiegelModularVarieties.LieNormalizers.ClsToC

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds
open SiegelModularVarieties OptimalSubvarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def xiImpl (M : ℕ) (T : Pt (g + r)) : elimAddCases g r M → ℂ :=
  let t : Fin (g + r) → ℂ := Fin.addCases (fun _ => 1) fun _ => (M : ℂ)⁻¹
  co M (Matrix.of fun i j => t i * t j * T i j)
def IntermediateFieldNumberField_6 (M δ D : ℕ) (H : ℝ) (V : Set (Pt (g + r))) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (elimAddCases g r M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    V = {T ∈ detEqUniv g r | ∀ P ∈ 𝒢, aeval (xiImpl M T) P = 0}
def TotalDegreeTopCondition (M w : ℕ) (ω : ℝ) (W : Set (Pt (g + r))) : Prop := ∀ c : Fin (w + 2) → elimAddCases g r M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ T ∈ W, eval (xiImpl M T ∘ c) P = 0
def LieArithmeticActionCondition_2 (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (ω : ℝ) (S : Set (Pt (g + r))) : Prop :=
  ∃ (γ : submoduleAddSubmonoid (g + r)) (𝔥 : Lie (g + r)), baseVarInProof γ ∧ S = isGaloisLeFinrank (ArithmeticActionSubgroupCondition Γ) (arithmeticActionImpl γ.1 '' submoduleSpanInProof_5 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : matrixSymplecticGroup (g + r) ℤ, B = derivationInProof Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}
def FormsNcardCondition (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (M : ℕ) (ω : ℝ) (V : Set (Pt (g + r))) : Prop :=
  {W | Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W}.Finite ∧
    ({W | Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W → TotalDegreeTopCondition M (dim (detEqUniv g r) (zilberPinkConjectureEqForms Γ) W) ω W ∧
      ∃ S, IsLeast {S | SubmoduleSpanSubgroupCondition Γ S ∧ W ⊆ S} S ∧ LieArithmeticActionCondition_2 Γ ω S
def subMembership (g : ℕ) : ℕ := (ack 5 (g + 66000)).factorial
def eeInProof (g r M δ : ℕ) : ℕ := ack 5 (M + δ + 1500 * (g + r + 2) ^ 2)

def SubMembershipSubgroupCondition_2 : Prop := ∀ g r M, 0 < M → subMembership g ∣ M → ∀ Γ : Subgroup (submoduleAddSubmonoid (g + r)), (∀ γ ∈ Γ, baseVarInProof γ) →
  (∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed (detEqUniv g r) (zilberPinkConjectureEqForms Γ) V →
    (∃ 𝒢 : Set (MvPolynomial (elimAddCases g r M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      V = {T ∈ detEqUniv g r | ∀ P ∈ 𝒢, eval (xiImpl M T) P = 0}) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → IntermediateFieldNumberField_6 M δ D H V → FormsNcardCondition Γ M ((D + H + 2) ^ eeInProof g r M δ) V

variable {n : ℕ}
def matrixCons_4 (p : aevalIdentityFromCols g n) (t : ℂ) : Pt (g + (n + 1)) :=
  let z : Matrix (Fin g) (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (p.2.1 i) 0
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 z z.transpose
    (Matrix.diagonal (Fin.cons t fun j => Complex.log (p.2.2 j) / (Real.pi * Complex.I))))
def IntermediateFieldNumberField_4 (M δ D : ℕ) (H : ℝ) (V : Set (aevalIdentityFromCols g n)) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (elimAddCases g (n + 1) M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    ∀ p ∈ aevalIdentity_23 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, aeval (co M (matrixCons_4 p t)) P = 0
def MvPolynomialIsHomogeneousCondition_35 (M w : ℕ) (ω : ℝ) (W : Set (aevalIdentityFromCols g n)) : Prop := ∀ c : Fin (w + 3) → elimAddCases g (n + 1) M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 3)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧
    ∀ p ∈ W, ∀ t, eval (co M (matrixCons_4 p t) ∘ c) P = 0
def LieAevalIdentityCondition (Γ : Subgroup (submoduleAddSubmonoid g)) (M : ℕ) (ω : ℝ) (S : Set (aevalIdentityFromCols g n)) : Prop :=
  ∃ (𝔥 : Lie (g + (n + 1))) (N : ℕ), (N : ℝ) ≤ ω ∧ TotalDegreeCondition 𝔥 N ∧
    S = isGaloisLeFinrank (ArithmeticActionDenSubgroupCondition Γ) {p ∈ aevalIdentity_23 g n | ∃ T ∈ submoduleSpanInProof_5 𝔥, IdealIndRenameBindData (co M T) (co M (matrixCons_4 p 0))}
def AevalIdentityNcardCondition (Γ : Subgroup (submoduleAddSubmonoid g)) (M : ℕ) (ω : ℝ) (V : Set (aevalIdentityFromCols g n)) : Prop :=
  {W | Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W}.Finite ∧
    ({W | Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W → MvPolynomialIsHomogeneousCondition_35 M (dim (aevalIdentity_23 g n) (fromRowsInProof Γ n) W) ω W ∧
      ∃ S, IsLeast {S | LieSubalgebraSubmoduleCondition_2 Γ S ∧ W ⊆ S} S ∧ LieAevalIdentityCondition Γ M ω S

def SubMembershipSubgroupCondition_4 : Prop := ∀ g n M, 0 < M → subMembership g ∣ M → ∀ Γ : Subgroup (submoduleAddSubmonoid g),
  (∀ γ : submoduleAddSubmonoid g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed (aevalIdentity_23 g n) (fromRowsInProof Γ n) V →
    (∃ 𝒢 : Set (MvPolynomial (elimAddCases g (n + 1) M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ aevalIdentity_23 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (matrixCons_4 p t)) P = 0) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → IntermediateFieldNumberField_4 M δ D H V → AevalIdentityNcardCondition Γ M ((D + H + 2) ^ eeInProof g (n + 1) M (δ + n + 1)) V
end MixedSiegelBounds
