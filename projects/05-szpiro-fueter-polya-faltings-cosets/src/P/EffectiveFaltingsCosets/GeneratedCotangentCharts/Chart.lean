module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Closed
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

structure IsAlgClosedCharZeroCondition_2 (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [algebra : Algebra k K]
  ξ : Fin (r + 1) → K
  o : Fin (r + 1)
  one : ξ o = 1
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation ℚ K K)
attribute [instance] IsAlgClosedCharZeroCondition_2.field IsAlgClosedCharZeroCondition_2.charZero IsAlgClosedCharZeroCondition_2.algebra

namespace IsAlgClosedCharZeroCondition_2
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r)
def PrimeDepCondition_6 (G : Finset Z.K) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic.V.PointImpl Z.K F) : Prop :=
  z Z.o ≠ 0 ∧ (∀ g ∈ G, g ∈ φ.A) ∧ (∀ l, Z.ξ l ∈ φ.A ∧ φ.val (Z.ξ l) = z l / z Z.o) ∧
    ∀ c : k, algebraMap k Z.K c ∈ φ.A ∧ φ.val (algebraMap k Z.K c) = algebraMap k F c
def chartImpl (b : Fin (r + 1)) : Subalgebra k Z.K := Algebra.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b)
def evalLeUniv (u : Z.K) : Fin Z.n → Z.K := fun i => Z.D i u
def funcGtCardIdentity (b : Fin (r + 1)) : Submodule (Z.chartImpl b) (Fin Z.n → Z.K) := Submodule.span _ (Z.evalLeUniv '' Z.chartImpl b)
def submoduleChart_7 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Submodule (Z.chartImpl b) (Fin Z.n → Z.K) :=
  Z.funcGtCardIdentity b ⊔ Submodule.span _ {(t / Z.ξ b ^ e)⁻¹ • Z.evalLeUniv (t / Z.ξ b ^ e)}
def SubmoduleSpanCondition_46 (t : Z.K) (e κ : ℕ) (f : Z.K) : Prop := ∀ b, Z.ξ b ≠ 0 → f / Z.ξ b ^ κ ∈ Submodule.span (Z.chartImpl b)
  {y | ∃ M : Matrix (Fin Z.n) (Fin Z.n) Z.K, (∀ i, M i ∈ Z.submoduleChart_7 t e b) ∧ y = M.det}
variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
def natDegreeIdentity (ω : MvPolynomialHomogeneousIsData_2 ρ) (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) : Z.K := ∑ l, aeval Z.ξ (ω.c a Z.o l) * δ (Z.ξ l)
def adjugateEqPerm {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (I : Fin Z.n → Fin g) : Z.K := (Matrix.of fun i => w (I i)).det
end IsAlgClosedCharZeroCondition_2

def NumberFieldCondition_49 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ)
  (P : ℝ → ∀ (F : Type) [Field F] [Algebra k F], (Fin (r + 1) → F) → Prop),
  (∀ C C' (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), C ≤ C' → P C F z → P C' F z) →
  (∀ Z : IsAlgClosedCharZeroCondition_2 k r, ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic.V.PointImpl Z.K F), Z.PrimeDepCondition_6 G z φ → P C F z) →
  ∃ C, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → P C F z
def NumberFieldMvPolynomialCondition_141 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : IsAlgClosedCharZeroCondition_2 k r)
  (s : MvPolynomial (Fin (r + 1)) k) (e κ : ℕ), s.IsHomogeneous e → aeval Z.ξ s ≠ 0 → ∀ (τ : Type) [Fintype τ] (f : τ → Z.K),
  (∀ i, Z.SubmoduleSpanCondition_46 (aeval Z.ξ s) e κ (f i)) → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : Finset Z.K) (C : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ (z : Fin (r + 1) → F) (φ : Arithmetic.V.PointImpl Z.K F), Z.PrimeDepCondition_6 G z φ →
      logHeight (fun i => φ.val (f i)) ≤ sumInProof_2 z (aeval z s) e + (κ + ε) * logHeight z + C * (1 + Real.log |(discr F : ℝ)|)
def NumberFieldMvPolynomialCondition_121 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : MvPolynomialHomogeneousIsData_2 ρ) (Z : IsAlgClosedCharZeroCondition_2 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  (∀ a b, Z.ξ b ≠ 0 → (fun i => Z.natDegreeIdentity ω a (Z.D i)) ∈ Z.funcGtCardIdentity b) ∧
  Submodule.span Z.K (Set.range fun a i => Z.natDegreeIdentity ω a (Z.D i)) = ⊤ ∧
  (ω.ClosedImpl → ∀ a δ δ', δ (Z.natDegreeIdentity ω a δ') - δ' (Z.natDegreeIdentity ω a δ) = Z.natDegreeIdentity ω a ⁅δ, δ'⁆)
def EvenCarrierMatrixDetCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : IsAlgClosedCharZeroCondition_2 k r), 0 < Z.n →
  ∀ (g : ℕ) (w : Fin g → Fin Z.n → Z.K), (∀ a b, Z.ξ b ≠ 0 → w a ∈ Z.funcGtCardIdentity b) → Submodule.span Z.K (Set.range w) = ⊤ →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → aeval Z.ξ s ≠ 0 →
  ∃ (N : ℕ) (f : Fin N → Z.K) (G : Finset Z.K) (c C : ℝ), 0 < c ∧ (∀ i, Z.SubmoduleSpanCondition_46 (aeval Z.ξ s) e 1 (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic.V.PointImpl Z.K F), Z.PrimeDepCondition_6 G z φ →
      (1 + c) * logHeight z ≤ logHeight (fun i => φ.val (f i)) + C * finrank ℚ F
def CharZeroIsAlgebraicCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : IsAlgClosedCharZeroCondition_2 k r) (τ : Type) [Fintype τ]
  (f : τ → Z.K) (i₀ : τ), f i₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i => f i / f i₀)) (Z.ξ l)) →
  ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic.V.PointImpl Z.K F), Z.PrimeDepCondition_6 G z φ →
    logHeight z ≤ C * (logHeight (fun i => φ.val (f i)) + finrank ℚ F)
def SubalgebraIsIntegrallyClosed {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : MvPolynomialHomogeneousIsData_2 ρ) (Z : IsAlgClosedCharZeroCondition_2 k r) : Prop := ∃ E : IntermediateField k Z.K, 0 < finrank Z.K Ω[Z.K⁄E] ∧
  finrank E (Submodule.span E (Set.range fun a =>
    ∑ l, aeval Z.ξ (ω.c a Z.o l) • KaehlerDifferential.D E Z.K (Z.ξ l))) ≤ finrank Z.K Ω[Z.K⁄E]
def NumberFieldMvPolynomialCondition_147 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : MvPolynomialHomogeneousIsData_2 ρ), ω.ClosedImpl → ∀ Z : IsAlgClosedCharZeroCondition_2 k r,
  (∀ i, aeval Z.ξ (ρ i) = 0) → let f := Z.adjugateEqPerm fun a i => Z.natDegreeIdentity ω a (Z.D i); ∀ I₀, f I₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I => f I / f I₀)) (Z.ξ l)) ∨ SubalgebraIsIntegrallyClosed ω Z
def NumberFieldMvPolynomialCondition_137 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : MvPolynomialHomogeneousIsData_2 ρ) (Z : IsAlgClosedCharZeroCondition_2 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  SubalgebraIsIntegrallyClosed ω Z → ∃ G : Finset Z.K, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic.V.PointImpl Z.K F), Z.PrimeDepCondition_6 G z φ →
    ω.ArithmeticActionCondition fun l => algebraMap F (AlgebraicClosure F) (z l)
def CorollariesGeneratedCotangent_2 : Prop := NumberFieldCondition_49 → NumberFieldMvPolynomialCondition_141 → NumberFieldMvPolynomialCondition_121 → EvenCarrierMatrixDetCondition → CharZeroIsAlgebraicCondition_2 → NumberFieldMvPolynomialCondition_64
def CorollariesGeneratedCotangent : Prop := NumberFieldCondition_49 → NumberFieldMvPolynomialCondition_141 → NumberFieldMvPolynomialCondition_121 → CharZeroIsAlgebraicCondition_2 → NumberFieldMvPolynomialCondition_147 →
  NumberFieldMvPolynomialCondition_137 → NumberFieldMvPolynomialCondition_69
end Corollaries.GeneratedCotangent
