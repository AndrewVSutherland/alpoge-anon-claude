import P.PureShimuraVarieties.LieLattices.SubComapBoundInfLeDepData

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def ClosedConditionFormsCondition_2 : Prop :=
  ∀ V S, Subvariety L J₀ Γ V → IsLeast {S | Special L J₀ Γ S ∧ V ⊆ S} S → ∃ W, Closed L J₀ Γ W ∧ ¬ V ⊆ W ∧
    ∀ T, Special L J₀ Γ T → T ⊆ S → dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def ClosedConditionFormsCondition_4 : Prop :=
  ∀ V S, Subvariety L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | Special L J₀ Γ S ∧ V ⊆ S} S →
    ∃ F : Set (Fin n → ℝ), F.Finite ∧ ∀ T, Special L J₀ Γ T → T ⊆ S → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
      ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F

def ValuationConditionConjCondition (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ submoduleInProof_452 U

section
variable {m : ℕ} (L' : LieLattice m)

def IsLeastCondition_3 (U : Submodule ℚ (Fin m → ℚ)) (φ : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L' ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)

def subringEqOver (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ U φ, ValuationConditionConjCondition L' U P ∧ IsLeastCondition_3 L L' U φ ∧ J = φ.map (Rat.cast : ℚ → ℝ) *ᵥ P}

def submoduleSpanInProof_9 (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ G : Submodule ℚ ((Fin m → ℚ) × (Fin n → ℚ)),
    (∀ x ∈ G, ∀ y ∈ G, (ad L' ℚ x.1 *ᵥ y.1, ad L ℚ x.2 *ᵥ y.2) ∈ G) ∧
    (P, J) ∈ Submodule.span ℝ {z | ∃ x ∈ G, z = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))} ∧
    ∀ b, (0, b) ∈ G → (ad L ℝ J *ᵥ fun i => (b i : ℝ)) = 0}
end

def MvPolynomialEvalCondition_8 (A V : Set (Fin n → ℝ)) : Prop := ∀ W, Closed L J₀ Γ W → A ∩ V ⊆ W → V ⊆ W

def PtsClosedConditionCondition : Prop :=
  ∀ (m : ℕ) (L' : LieLattice m), ∀ P ∈ pts L', ∀ V, Subvariety L J₀ Γ V →
    (MvPolynomialEvalCondition_8 L J₀ Γ (subringEqOver L L' P) V → IsLeastCondition_2 L J₀ Γ V) ∧ (MvPolynomialEvalCondition_8 L J₀ Γ (submoduleSpanInProof_9 L L' P) V → IsLeastCondition_2 L J₀ Γ V)

def MvPolynomialEvalCondition_9 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def UniformImpl : Prop :=
  (∀ V, Closed L J₀ Γ V → ∃ δ, MvPolynomialEvalCondition_9 L J₀ Γ δ V) ∧
    ∀ δ, ∃ C : ℕ, ∀ V, MvPolynomialEvalCondition_9 L J₀ Γ δ V → {W | Optimal L J₀ Γ V W}.encard ≤ C ∧
      ∀ W, Optimal L J₀ Γ V W → ∃ Z, MvPolynomialEvalCondition_9 L J₀ Γ C Z ∧ Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

structure ArithmeticRelativeFormCarrier where
  r : ℕ
  k : ℕ
  f : Fin r → FrameMatrix L J₀ → ℂ
  form : ∀ i, IsForm L J₀ Γ k (f i)
  ne : ∀ J B, IsFrame L J₀ J B → ∃ i, f i B ≠ 0
  sep : ∀ J B J' B', IsFrame L J₀ J B → IsFrame L J₀ J' B' → (∀ i j, f i B * f j B' = f j B * f i B') →
    ∃ γ ∈ Γ, J' = arithmeticAction γ J

variable {L J₀ Γ} in
def ArithmeticRelativeFormCarrier.TotalDegreeTopCondition (c : ArithmeticRelativeFormCarrier L J₀ Γ) (s : Finset ℂ) (d : ℕ) (J : Fin n → ℝ) : Prop :=
  J ∈ hermitianDomain L J₀ ∧ ∃ E : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ,
    FiniteDimensional (Subfield.closure (s : Set ℂ)) E ∧ Module.finrank (Subfield.closure (s : Set ℂ)) E ≤ d ∧
      ∀ B, IsFrame L J₀ J B → ∀ i j, c.f i B / c.f j B ∈ E

def MatrixDerivationCondition (U : Submodule ℚ (Fin n → ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}

def ForAllDataFrameCondition_3 : Prop :=
  Nonempty (ArithmeticRelativeFormCarrier L J₀ Γ) ∧ ∀ c : ArithmeticRelativeFormCarrier L J₀ Γ, ∃ s, ∀ S, Special L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.TotalDegreeTopCondition s d J

def GroundNumberFieldCondition : Prop :=
  ∀ (c : ArithmeticRelativeFormCarrier L J₀ Γ) s, ∃ e : ℕ, ∀ d J, c.TotalDegreeTopCondition s d J → ∃ γ ∈ Γ, ∃ U, IsLeast {U | ValuationConditionConjCondition L U (arithmeticAction γ J)} U ∧
    MatrixDerivationCondition U ((d + 1) ^ e) ∧ IsLeast {S | Special L J₀ Γ S ∧ J ∈ S} (matrixEqCard L J₀ Γ U (arithmeticAction γ J))

def IsLeastCastCondition : Prop :=
  ∀ (c : ArithmeticRelativeFormCarrier L J₀ Γ) s, ∃ e : ℕ, ∀ d J U φ, IsLeast {U | ValuationConditionConjCondition L U J} U → IsLeastCondition_3 L L U φ → c.TotalDegreeTopCondition s d J →
    c.TotalDegreeTopCondition s d (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 1) ^ e ∧ ∀ a : Fin n → ℤ,
      (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def RothCondition : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L → DimCondition L J₀ Γ →
    ClosedConditionFormsCondition_2 L J₀ Γ ∧ ClosedConditionFormsCondition_4 L J₀ Γ ∧ PtsClosedConditionCondition L J₀ Γ ∧ UniformImpl L J₀ Γ ∧ ForAllDataFrameCondition_3 L J₀ Γ ∧ GroundNumberFieldCondition L J₀ Γ ∧
      IsLeastCastCondition L J₀ Γ

end PureShimura
