module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section
namespace Arithmetic.AmpleCotangent
open NumberField Height Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

structure MvPolynomialPosHomogeneousTrueData (ρ : ι → MvPolynomial (Fin (r + 1)) F) where
  m : ℕ
  M : ℕ
  N : ℕ
  σ : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F
  pos : 0 < m
  homogeneous : ∀ a b, (σ a b).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)
  glue : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent ρ x y → ∀ a b c,
    x c ^ (M + m + 1) * aeval (Sum.elim x y) (σ a b) = x b ^ (M + m + 1) * aeval (Sum.elim x y) (σ a c)
  polyInProof_2 : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent ρ x y → ∀ a b (t : L),
    aeval (Sum.elim x (y + t • x)) (σ a b) = aeval (Sum.elim x y) (σ a b)

def MvPolynomialPosHomogeneousTrueData.TangentAevalCondition {ρ : ι → MvPolynomial (Fin (r + 1)) F} (s : MvPolynomialPosHomogeneousTrueData ρ) (g : MvPolynomial (Fin (r + 1)) F) :
    Prop := ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent ρ x y → aeval x g ≠ 0 →
  (∀ a b, aeval (Sum.elim x y) (s.σ a b) = 0) → ∃ t : L, y = t • x

def NumberFieldMvPolynomialCondition_86 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type)
  (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ) (g : MvPolynomial (Fin (r + 1)) F) (e : ℕ),
  (∀ i, (ρ i).IsHomogeneous (deg i)) → g.IsHomogeneous e → ∀ s : MvPolynomialPosHomogeneousTrueData ρ, s.TangentAevalCondition g →
  {P : Projectivization F (Fin (r + 1) → F) | (∀ i, eval P.rep (ρ i) = 0) ∧ eval P.rep g ≠ 0}.Finite

def matrixCons_2 {n : ℕ} (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (I : Fin (n + 1) → Fin (r + 1)) : F :=
  (Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) j (I i)).det

def MvPolynomialIsHomogeneousCondition_93 : Prop := ∀ m n N : ℕ, ∃ N₀, ∀ (K : Type) [Field K] (ω : Fin N → MvPolynomial (Fin n) K),
  (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin n → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
  ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)
def MatrixHomogeneousSubmoduleCondition : Prop := ∀ (K : Type) [Field K] (n N : ℕ) (A : Matrix (Fin n) (Fin n) K)
  (T : homogeneousSubmodule (Fin n) K N →ₗ[K] homogeneousSubmodule (Fin n) K N),
  (∀ q, (T q : MvPolynomial (Fin n) K) = aeval (fun i => ∑ j, C (A i j) * X j) (q : MvPolynomial (Fin n) K)) →
  LinearMap.det T ^ n = A.det ^ (N * finrank K (homogeneousSubmodule (Fin n) K N))
def NumberFieldTangentCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type)
  (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ) (g : MvPolynomial (Fin (r + 1)) F),
  (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : MvPolynomialPosHomogeneousTrueData ρ, s.TangentAevalCondition g → ∀ n, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ,
  ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent ρ z (y j)) → eval z g ≠ 0 → matrixCons_2 z y ≠ 0 →
    (n + 1 + c) * logHeight z ≤ logHeight (matrixCons_2 z y) + C
def NumberFieldProjectivizationCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))),
  S.Infinite → ∃ n, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set _), S' ⊆ S ∧ S'.Infinite ∧ ∀ P ∈ S',
    ∃ y : Fin n → Fin (r + 1) → F, matrixCons_2 P.rep y ≠ 0 ∧ logHeight (matrixCons_2 P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
      ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
        ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0
def AbcStatementPairConditionCondition : Prop := MvPolynomialIsHomogeneousCondition_93 → MatrixHomogeneousSubmoduleCondition → NumberFieldTangentCondition
def AbcStatementPairConditionCondition_3 : Prop := AbcStatement.PairCondition_2 → NumberFieldProjectivizationCondition_4
def MaxCandidateOrderCondition : Prop := NumberFieldTangentCondition → NumberFieldProjectivizationCondition_4 → NumberFieldMvPolynomialCondition_86
end Arithmetic.AmpleCotangent
