import P.GaussianGeometryMethod.LiftsAndGenerators.HouseRank

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def TraceHouseCondition {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def HouseFinrankCondition {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, TraceHouseCondition b g ∧ house (x - g) ≤ ε
def HouseFinrankCondition_2 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def IdealLogCondition (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def mvPolynomialInProof_25 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def DegreeCoeffCondition {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def DegreeHouseCondition {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def DegreeOfCoeffCondition {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure EqnMonicCondition {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  matrixCard : NumberFieldLiftValueHouseData s Λ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logInProof_4 F + Real.log (expLog F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ HouseFinrankCondition_2 (fun i => valueImpl s (c i)) G ∧
    ∀ i, ExpCardCondition ℓ (c i) (2 * G)
end Defs

def NumberFieldIndicatorIdentity_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F ≤ g →
  ∃ (s : Fin (indicatorIdentity_2 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (indicatorIdentity_2 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    HouseFinrankCondition_2 (fun i => valueImpl s (c i)) ((2 * g) ^ indicatorIdentity_2 F * g) ∧
    ∀ i, ExpCardCondition (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ indicatorIdentity_2 F * g))
def NumberFieldFinrankCondition_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  HouseFinrankCondition_2 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logInProof_4 F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, TraceHouseCondition b g → HouseFinrankCondition b ((s : F) * g) ε → IdealLogCondition g (Real.exp (7 * D)) ε D
def NumberFieldLogCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * logInProof_4 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    IdealLogCondition (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, HouseFinrankCondition (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def NumberFieldHouseCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * indicatorIdentity_2 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExp F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - valueImpl t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ indicatorIdentity_2 F * (Real.exp A + 2)
def NumberFieldFinrankCondition_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → HouseFinrankCondition_2 b G → a ≠ 0 → house (a : F) ≤ Real.exp A → logInProof_4 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (indicatorIdentity_2 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (indicatorIdentity_2 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, valueImpl t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * indicatorIdentity_2 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * indicatorIdentity_2 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def MatrixMulVecCondition : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def ArithmeticAllDegreesFormCondition_26 : Prop := NumberFieldIndicatorIdentity_2 → NumberFieldFinrankCondition_59 → NumberFieldLogCondition_2 → NumberFieldHouseCondition_2 → NumberFieldFinrankCondition_50 →
  MatrixMulVecCondition → NumberFieldIndicatorIdentity_3

def evalEqZero_4 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def NumberFieldHouseCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, DegreeOfCoeffCondition ℓ k P B → DegreeHouseCondition ℓ m (mvPolynomialInProof_25 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', DegreeOfCoeffCondition (r := r) ℓ k P B → DegreeOfCoeffCondition ℓ k' P' B' → DegreeOfCoeffCondition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, ExpCardCondition ℓ c B → ∃ P, DegreeOfCoeffCondition ℓ 1 P B ∧ aeval s P = valueImpl s c
def NumberFieldExpCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), NumberFieldLiftValueHouseData s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → NumberFieldLiftValueHouseData s' (10 * Λ + 5)
def NumberFieldValueCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), EqnMonicCondition s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, valueImpl s c = x ∧ ExpCardCondition ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def NumberFieldMvPolynomialCondition_47 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  EqnMonicCondition s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = evalEqZero_4 s ∧
    ∀ j, DegreeOfCoeffCondition ℓ 2 (κ j) (Real.exp (8 * Λ))
def NumberFieldDifferentIdealCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  EqnMonicCondition s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ DegreeOfCoeffCondition ℓ 4 P (Real.exp (40 * Λ))
def NumberFieldSurjectiveCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (valueImpl s) → (∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (C (δ ^ m ^ 3) * η)
def IdealMvPolynomialCondition_19 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def NumberFieldIdealCondition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (valueImpl s) → M.IsMaximal → evalEqZero_4 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ evalEqZero_4 s) ∧ ∃ t ∉ M, ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)
def NumberFieldSurjectiveCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (valueImpl s) → (∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, DegreeCoeffCondition a (mvPolynomialInProof_25 s P) 0 → P ∈ evalEqZero_4 s ^ a
def NumberFieldMvPolynomialCondition_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), EqnMonicCondition s ℓ Λ →
  1 ≤ B → ∀ P, DegreeCoeffCondition a (mvPolynomialInProof_25 s P) 0 → DegreeHouseCondition ℓ (a + 1) (mvPolynomialInProof_25 s P) B →
    ∃ P', DegreeCoeffCondition (a + 1) (mvPolynomialInProof_25 s P') (mvPolynomialInProof_25 s P) ∧ DegreeOfCoeffCondition ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def NumberFieldMvPolynomialCondition_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), EqnMonicCondition s ℓ Λ →
  0 ≤ B → ∀ η, DegreeHouseCondition ℓ m η B → ∃ P, DegreeHouseCondition ℓ m (η - mvPolynomialInProof_25 s P) (Real.exp (10 * m * Λ)) ∧
    DegreeOfCoeffCondition ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F)) * B + Real.exp (3 * m * Λ))
def NumberFieldMvPolynomialCondition_52 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), EqnMonicCondition s ℓ Λ →
  0 ≤ B → ∀ P, DegreeHouseCondition ℓ m (mvPolynomialInProof_25 s P) B → ∃ P', DegreeCoeffCondition m (mvPolynomialInProof_25 s P') (mvPolynomialInProof_25 s P) ∧
    DegreeOfCoeffCondition ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def NumberFieldHouseCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (valueImpl s) → (∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (X i - C a * X i₁)

end Arithmetic.AllDegreesForm
