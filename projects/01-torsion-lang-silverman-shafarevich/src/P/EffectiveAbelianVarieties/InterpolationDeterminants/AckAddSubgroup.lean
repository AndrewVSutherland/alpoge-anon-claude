import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open Module Matrix
open Fintype (card)
section uniformMordellCountSharpEqRoot
variable {ι κ T Z : Type}
def submoduleInProof_419 (e : ℕ) (y : Z → ι → Q) : Submodule Q (Z → Q) := .span Q (Set.range fun w z => optionEquivLeftEqZero e (y z) w)
def finrankLeMinpoly (e : ℕ) (y : Z → ι → Q) (S : Set Z) : ℕ := finrank Q (submoduleInProof_419 e fun z : S => y z)
def matrixLog (x : T → ι → Q) (s : Q ≃+* Q) (p : T × T) : ι × ι → Q := evalEqSum (x p.1) (s ∘ x p.2)
def logDet {r : ℕ} (v : AlgebraicNumbersAddMonoidEndData) (A : Matrix (Fin r) (Fin r) Q) : ℝ := ∑ i, Real.log (dNotMemAdjoin v (A i)) - Real.log (v A.det)
def Ab (p : ℕ) (v : AlgebraicNumbersAddMonoidEndData) : Prop := p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹
def intermediateFieldInProof (k : intermediateFieldAlgebraicNumbers_2) (s : Q ≃+* Q) (Ω : ℝ) : Prop := ∃ P : Finset ℕ, Ω ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, ∃ (v : AlgebraicNumbersAddMonoidEndData) (s' : Q ≃+* Q), Ab p v ∧
  (∀ z, v z ≤ 1 → v (s' z - z) < 1) ∧ ∀ z ∈ k, s' z = s z
variable [Fintype ι] [Fintype κ]
def rowInProof_2 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : Set Z := {b | ∀ p : subringInProof_4 e ι, (∀ a ∈ S, p ⬝ᵥ optionEquivLeftEqZero e (y a) = 0) → p ⬝ᵥ optionEquivLeftEqZero e (y b) = 0}
variable [AddCommGroup T]
omit [Fintype ι] in
def row (y : T → ι → Q) (n a b : ℕ) (z : T) := evalEqSum (optionEquivLeftEqZero a (y (n • z))) (optionEquivLeftEqZero b (y z))
omit [Fintype ι] in
def SubmoduleSpanCondition_3 (y : T → ι → Q) (C : ℕ) : Prop := ∀ ν a b, C * 4 ^ ν ≤ b → ∃ c : T → Q, (∀ z, c z ≠ 0) ∧
  Submodule.span Q (Set.range fun J z => c z * row y (2 ^ ν) a b z J) = submoduleInProof_419 (a * 4 ^ ν + b) y
def ringHomEqSupport (S : Set T) (b : T) : Set (T × T) := (fun a => (a, a + b)) '' S
def MatrixLogIsOfFinAddOrderCondition (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∀ b, (0, b) ∈ isAlgClosedIsLocalRing (matrixLog x s) (ringHomEqSupport Γ 0) → IsOfFinAddOrder b → b = 0
omit [AddCommGroup T] in
def MatrixAddSubgroupCondition_6 (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∃ M : Matrix ι ι Q, ∀ a ∈ Γ, IdealIndRenameBindData (s ∘ x a) (M *ᵥ x a)
def AddSubgroupEncardCondition (x : T → ι → Q) (R : ℕ) : Prop := (∀ K : AddSubgroup T, isAlgClosedIsLocalRing x K ⊆ K → (∀ b ∈ K, 2 • b = 0 → b = 0) → (K : Set T).Finite) ∧
  ∀ l : ℕ, 0 < l → {b : T | l • b = 0}.encard ≤ (l ^ R : ℕ)
def subringInProof_5 (k : intermediateFieldAlgebraicNumbers_2) (x : T → ι → Q) (S : Set T) (t U : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ U ∧ (∀ a ∈ S, subringMvPolynomial_3 k (x a) ∧ subringMonomial (ht ∘ x) a ≤ t) ∧ ∀ a, ht (x a) ≤ subringMonomial (ht ∘ x) a + U
end uniformMordellCountSharpEqRoot

def MatrixDetCondition_7 : Prop := ∀ (v : AlgebraicNumbersAddMonoidEndData) (r r' : ℕ) (A A' : Matrix (Fin r) (Fin r) Q) (S T : Matrix (Fin r) (Fin r') Q) (l l' : Fin r → Q) (α α' : ℝ),
  A.det ≠ 0 → A'.det ≠ 0 → Function.Injective T.mulVec → (∀ i, l i ≠ 0) → A * S = diagonal l * A * T → A' * S = diagonal l' * A' * T →
  0 < α → (∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') →
    Real.log α - Real.log α' ≤ logDet v A + logDet v A' + 2 * Real.log (wt v (r ^ (2 * r)))
def MatrixFiniteDimensionalCondition : Prop := ∀ (F : intermediateFieldAlgebraicNumbers_2) (r D : ℕ) (A : Matrix (Fin r) (Fin r) Q), FiniteDimensional ℚ F → finrank ℚ F ≤ D → A.det ≠ 0 →
  (∀ i, subringMvPolynomial_3 F (A i)) → (∀ (P : Finset ℕ) (v : ℕ → AlgebraicNumbersAddMonoidEndData), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, logDet (v p) A ≤ D * (∑ i, ht (A i) + r * Real.log r)) ∧
    ∀ (φ : Q →+* ℂ) (v : AlgebraicNumbersAddMonoidEndData), (∀ z, v z = ‖φ z‖) → logDet v A ≤ D * (∑ i, ht (A i) + r * Real.log r)
def FinrankSubmoduleCondition : Prop := ∀ (Z J : Type) [Fintype J] (f : J → Z → Q) (A B : Set Z),
  (∀ p : J → Q, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) → ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
    r = finrank Q (Submodule.span Q (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
    (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
    ∀ g ∈ Submodule.span Q (Set.range f), ∃ c : Fin r → Q, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w
def CardCondition_24 : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (k₀ m N J : ℕ), (∀ z, y z ≠ 0) → S.Nonempty →
  (∀ e, 0 < finrankLeMinpoly e y S ∧ finrankLeMinpoly e y S ≤ finrankLeMinpoly (e + 1) y S ∧ finrankLeMinpoly e y S ≤ (e + 1) ^ card ι) ∧
    (0 < N → (k₀ + J * N * m + 1) ^ card ι < 2 ^ J → ∃ i < J * N, N * finrankLeMinpoly (k₀ + i * m + m) y S ≤ (N + 1) * finrankLeMinpoly (k₀ + i * m) y S)
def DetCondition_5 : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (p : ℕ) (v : AlgebraicNumbersAddMonoidEndData) (r k a t : ℕ) (g : Fin r → Z → Q)
  (z z' : Fin r → Z) (P P' : Z → Fin 2 → Q) (ϖ : Q) (I : Finset (Fin r)), Ab p v → (∀ w, y w ≠ 0) → (∀ i, z i ∈ S ∧ z' i ∈ S) →
  (of fun i l => g l (z i)).det ≠ 0 → (of fun i l => g l (z' i)).det ≠ 0 →
  (∀ f ∈ submoduleInProof_419 (k + a * t) y, ∃ c : Fin r → Q, ∀ w ∈ S, f w = ∑ l, c l * g l w) → (∀ i j, (fun w => P w i * P' w j) ∈ submoduleInProof_419 t y) →
  ϖ ≠ 0 → v ϖ < 1 → (∀ i, v (P (z' i) 0 * P' (z' i) 1 - P (z' i) 1 * P' (z' i) 0) ≤ v ϖ * (dNotMemAdjoin v (P (z' i)) * dNotMemAdjoin v (P' (z' i)))) →
  (∀ i ∈ I, P (z i) ≠ 0 ∧ P' (z i) ≠ 0 ∧ ¬ CoreCondition v (P (z i)) (P' (z i))) →
    a * ((I.card : ℝ) + finrankLeMinpoly k y S - r) * -Real.log (v ϖ) ≤ logDet v (of fun i l => g l (z i)) + logDet v (of fun i l => g l (z' i))
def FiniteDimensionalFinrankCondition_2 : Prop := ∀ (k : intermediateFieldAlgebraicNumbers_2) (D : ℕ), FiniteDimensional ℚ k → finrank ℚ k ≤ D → (∀ p v, Ab p v →
  (∀ z ∈ k, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) ∧
    ∀ z ∈ k, z ≠ 0 → ∀ (P : Finset ℕ) (v : ℕ → AlgebraicNumbersAddMonoidEndData), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, |Real.log (v p z)| ≤ 2 * D * ht ![1, z]
def FiniteDimensionalNumberField : Prop := ∀ (k : intermediateFieldAlgebraicNumbers_2) (Ω : ℝ), FiniteDimensional ℚ k → 0 ≤ Ω → ∃ (k₁ : intermediateFieldAlgebraicNumbers_2) (_ : NumberField k₁), k₁ ≤ k ∧
  (∀ z ∈ k, (∀ s, intermediateFieldInProof k s Ω → s z = z) → z ∈ k₁) ∧ Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω
def CutOutInWeightRowCondition : Prop := ∀ (ι Z : Type) [Fintype ι] (x : Z → ι → Q) (β e : ℕ) (K : Set Z), (∀ a, x a ≠ 0) → (∀ a b, IdealIndRenameBindData (x a) (x b) → a = b) →
  CutOutInWeightImpl β x → rowInProof_2 e x K ⊆ K → K.Finite → K.encard ≤ ((e + β + 2) ^ (2 ^ card ι) : ℕ)
def MatrixLogAddSubgroupCondition : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L s, MatrixAckData x L →
  (∃ L', MatrixAckData (matrixLog x s) L') ∧ ∀ C, SubmoduleSpanCondition_3 x C → SubmoduleSpanCondition_3 (matrixLog x s) C
def AddSubgroupRowCondition : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (y : T → ι → Q) L (Γ : AddSubgroup T) e, MatrixAckData y L →
  ∃ H : AddSubgroup T, Γ ≤ H ∧ rowInProof_2 (4 * e) y H ⊆ H ∧ ∀ g ∈ H, ∀ n ≤ e, rowInProof_2 n y ((· + g) '' Γ) = rowInProof_2 n y Γ
def PrimeIsPrimitiveRootCondition_2 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (k : intermediateFieldAlgebraicNumbers_2) (l : ℕ) (b : T) (isOfFinOrderInProof_8 : Q), MatrixAckData x L →
  (∀ a a', IdealIndRenameBindData (x a) (x a') → a = a') → l.Prime → b ≠ 0 → l • b = 0 → IsPrimitiveRoot isOfFinOrderInProof_8 l → isOfFinOrderInProof_8 ∈ k → (∀ i, subalgebraInProof k (L i)) → subringMvPolynomial_3 k (x b) →
    ∃ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin (2 * l) → ι) Q), n ≤ (l * card ι + 1) ^ 3 ∧ (∀ j i, subalgebraInProof k (P j i)) ∧ ∀ a, ∃ (j : Fin n) (c ζ : Q),
      c ≠ 0 ∧ IsPrimitiveRoot ζ l ∧ IdealIndRenameBindData (P j *ᵥ optionEquivLeftEqZero _ (x a)) ![1, c] ∧ IdealIndRenameBindData (P j *ᵥ optionEquivLeftEqZero _ (x (a + b))) ![1, ζ * c] ∧
      ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) → ht ![1, c] ≤ l * (U + (l * card ι + 1) ^ 2)

def FiniteDimensionalFinrankCondition_3 : Prop := IsTranscendenceBasisSubringCondition fun _ R _ x _ => SubmoduleSpanCondition_3 x (mapDomainEqDegree 2 R)
def FiniteDimensionalFinrankCondition : Prop := IsTranscendenceBasisSubringCondition fun {_ T _} _ _ _ k _ _ x _ => ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, IdealIndRenameBindData (x (ρ a)) (γ ∘ x a)
def FiniteDimensionalFinrankCondition_4 : Prop := IsTranscendenceBasisSubringCondition fun k R _ x _ => ∀ (k' : intermediateFieldAlgebraicNumbers_2) s (l Z : ℕ) b (ζ : Q) S t U, k ≤ k' → FiniteDimensional ℚ k' → finrank ℚ k' + l ≤ Z →
  subringInProof_5 k' x S t U → Z ^ mapDomainEqDegree 4 R * (t + 1) ≤ U → intermediateFieldInProof k' s (U / Z) → l.Prime → l • b = 0 → IsPrimitiveRoot ζ l → ζ ∈ k' → subringMvPolynomial_3 k' (x b) →
  (∀ n ≤ Z ^ mapDomainEqDegree 3 R, rowInProof_2 n (matrixLog x s) (ringHomEqSupport (AddSubgroup.closure S) b) = rowInProof_2 n (matrixLog x s) (ringHomEqSupport (AddSubgroup.closure S) 0)) → b = 0
def FinrankSubringCondition : Prop := IsTranscendenceBasisSubringCondition fun k R _ x _ => ∀ s (Z : ℕ) S t U, AddSubgroupEncardCondition x R → finrank ℚ k + 1 ≤ Z → subringInProof_5 k x S t U → Z ^ mapDomainEqDegree 6 R * (t + 1) ≤ U →
  intermediateFieldInProof k s (U / Z) → MatrixLogIsOfFinAddOrderCondition x s (AddSubgroup.closure S)
def SubringAddSubgroupCondition : Prop := IsTranscendenceBasisSubringCondition fun {ι _ _} _ _ _ k R _ x _ => ∀ S t U, subringInProof_5 k x S t U → (∀ b, b ∈ isAlgClosedIsLocalRing x (AddSubgroup.closure S)) →
  ∃ g : (ι → Q) ≃ₗ[Q] ι → Q, (∀ y, ht (g y) ≤ ht y + mapDomainEqDegree 1 R * (t + U)) ∧ (∃ C, ∀ y, ht y ≤ ht (g y) + C) ∧ ∀ k₁ : intermediateFieldAlgebraicNumbers_2,
    (∀ z ∈ k, (∀ s, MatrixAddSubgroupCondition_6 x s (AddSubgroup.closure S) → s z = z) → z ∈ k₁) → ∀ a ∈ AddSubgroup.closure S, subringMvPolynomial_3 k₁ (g (x a))
def RowMatrixCondition : Prop := IsTranscendenceBasisSubringCondition fun {ι _ _} _ _ _ _ R β x ξ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : intermediateFieldAlgebraicNumbers_2) Y (H : ℝ), (∀ b, b ∈ rowInProof_2 (2 * R) x Y) →
  (∀ a ∈ Y, ∀ m ∈ ({1, 2} : Set ℕ), subringMvPolynomial_3 k₁ (g (x (m • a))) ∧ ht (g (x (m • a))) ≤ H) → numberFieldHeight β ξ (mapDomainEqDegree 2 R * (H + 1)) ∧
    ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, subalgebraInProof k₁ (F i)) ∧ ∀ a, IdealIndRenameBindData (F *ᵥ optionEquivLeftEqZero 4 (g (x a))) (g (x (2 • a)))
def SubringFinrankCondition : Prop := IsTranscendenceBasisSubringCondition fun k R _ x _ => ∀ (Z : ℕ) S t U, subringInProof_5 k x S t U → finrank ℚ k + U ≤ Z → (∀ b, b ∈ isAlgClosedIsLocalRing x (AddSubgroup.closure S)) →
  1 ≤ Z ^ mapDomainEqDegree 4 R * t
def NumberFieldMatrixCondition_24 : Prop := IsTranscendenceBasisSubringCondition fun {ι _ _} _ _ _ _ R _ x _ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : intermediateFieldAlgebraicNumbers_2) [NumberField k₁] (F : Matrix ι (Fin 4 → ι) Q)
  (κ : ℕ) (ω : ℝ), R ≤ κ → (∀ i, subalgebraInProof k₁ (F i)) → (∀ a, IdealIndRenameBindData (F *ᵥ optionEquivLeftEqZero 4 (g (x a))) (g (x (2 • a)))) →
  finrank ℚ k₁ + Real.log |(NumberField.discr k₁ : ℝ)| ≤ ω →
  (∀ b, b ∈ rowInProof_2 (ack 7 κ) x {a | subringMvPolynomial_3 k₁ (g (x a)) ∧ (ack 7 κ : ℕ) * subringMonomial (ht ∘ x) a ≤ ω}) →
  (∀ a, subringMonomial (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * ((ack 7 κ : ℕ) * ω)) → ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q,
    ∀ a, subringMvPolynomial_3 k₁ (g (x a)) → subringMonomial (ht ∘ x) a ≤ ω → ht (g' (x a)) ≤ (ack 7 κ : ℕ) * ω / κ
def FinrankAddSubgroupCondition : Prop := IsTranscendenceBasisSubringCondition fun k R _ x ξ => ∀ (d : ℕ) S (t : ℝ), finrank ℚ k ≤ d → 0 ≤ t → AddSubgroupEncardCondition x R →
  (∀ a ∈ S, subringMvPolynomial_3 k (x a) ∧ subringMonomial (ht ∘ x) a ≤ t) → (∀ b, b ∈ isAlgClosedIsLocalRing x (AddSubgroup.closure S)) →
  (∀ s, MatrixLogIsOfFinAddOrderCondition x s (AddSubgroup.closure S) → MatrixAddSubgroupCondition_6 x s (AddSubgroup.closure S)) →
    1 ≤ (2 * d) ^ ack 8 R * t ∧ mvPolynomialWittVector_2 ξ ((2 * d) ^ ack 8 R * t)

end CanonicalHeights
