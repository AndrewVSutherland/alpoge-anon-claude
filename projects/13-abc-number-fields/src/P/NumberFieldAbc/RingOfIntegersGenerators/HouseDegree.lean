import P.GaussianGeometryMethod.LiftsAndGenerators.HouseRank

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def TraceHouseCondition {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def HouseFinrankCondition {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, TraceHouseCondition b g ∧ house (x - g) ≤ ε
def HouseFinrankCondition_2 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def IdealLogCondition (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
def mvPolynomialInProof_25 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def DegreeCoeffCondition {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def DegreeHouseCondition {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def DegreeOfCoeffCondition {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure EqnMonicCondition {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  matrixCard : NumberFieldLiftValueHouseData s Λ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logInProof_4 F + Real.log (expLog F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      HouseFinrankCondition_2 (fun i => valueImpl s (c i)) G ∧
    ∀ i, ExpCardCondition ℓ (c i) (2 * G)
end Defs

def NumberFieldIndicatorIdentity_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F ≤ g →
  ∃ (s : Fin (indicatorIdentity_2 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (indicatorIdentity_2 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    HouseFinrankCondition_2 (fun i => valueImpl s (c i)) ((2 * g) ^ indicatorIdentity_2 F * g) ∧
    ∀ i, ExpCardCondition (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ indicatorIdentity_2 F * g))
def NumberFieldFinrankCondition_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  HouseFinrankCondition_2 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logInProof_4 F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, TraceHouseCondition b g → HouseFinrankCondition b ((s : F) * g) ε → IdealLogCondition g (Real.exp (7 * D)) ε D
def NumberFieldLogCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * logInProof_4 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    IdealLogCondition (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      HouseFinrankCondition (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def NumberFieldHouseCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * indicatorIdentity_2 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExp F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - valueImpl t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ indicatorIdentity_2 F * (Real.exp A + 2)
def NumberFieldFinrankCondition_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → HouseFinrankCondition_2 b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      logInProof_4 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (indicatorIdentity_2 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (indicatorIdentity_2 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        valueImpl t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * indicatorIdentity_2 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * indicatorIdentity_2 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def MatrixMulVecCondition : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def ArithmeticAllDegreesFormCondition_26 : Prop := NumberFieldIndicatorIdentity_2 → NumberFieldFinrankCondition_59 → NumberFieldLogCondition_2 → NumberFieldHouseCondition_2 →
    NumberFieldFinrankCondition_50 →
  MatrixMulVecCondition → NumberFieldIndicatorIdentity_3

def evalEqZero_4 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def NumberFieldHouseCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, DegreeOfCoeffCondition ℓ k P B → DegreeHouseCondition ℓ m (mvPolynomialInProof_25 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', DegreeOfCoeffCondition (r := r) ℓ k P B → DegreeOfCoeffCondition ℓ k' P' B' →
      DegreeOfCoeffCondition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, ExpCardCondition ℓ c B → ∃ P, DegreeOfCoeffCondition ℓ 1 P B ∧ aeval s P = valueImpl s c
def NumberFieldExpCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), NumberFieldLiftValueHouseData s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      NumberFieldLiftValueHouseData s' (10 * Λ + 5)
def NumberFieldValueCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    EqnMonicCondition s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, valueImpl s c = x ∧ ExpCardCondition ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def NumberFieldMvPolynomialCondition_47 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  EqnMonicCondition s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      evalEqZero_4 s ∧
    ∀ j, DegreeOfCoeffCondition ℓ 2 (κ j) (Real.exp (8 * Λ))
def NumberFieldDifferentIdealCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  EqnMonicCondition s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      DegreeOfCoeffCondition ℓ 4 P (Real.exp (40 * Λ))
def NumberFieldSurjectiveCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (valueImpl s) → (∀ i, ∃ P,
      DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (C (δ ^ m ^ 3) * η)
def IdealMvPolynomialCondition_19 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
def NumberFieldIdealCondition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (valueImpl s) → M.IsMaximal →
      evalEqZero_4 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ evalEqZero_4 s) ∧ ∃ t ∉ M, ∀ P ∈ evalEqZero_4 s,
      t * P ∈ Ideal.span (Set.range f)
def NumberFieldSurjectiveCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (valueImpl s) → (∀ i, ∃ P,
      DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, DegreeCoeffCondition a (mvPolynomialInProof_25 s P) 0 → P ∈ evalEqZero_4 s ^ a
def NumberFieldMvPolynomialCondition_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), EqnMonicCondition s ℓ Λ →
  1 ≤ B → ∀ P, DegreeCoeffCondition a (mvPolynomialInProof_25 s P) 0 → DegreeHouseCondition ℓ (a + 1) (mvPolynomialInProof_25 s P) B →
    ∃ P', DegreeCoeffCondition (a + 1) (mvPolynomialInProof_25 s P') (mvPolynomialInProof_25 s P) ∧
        DegreeOfCoeffCondition ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def NumberFieldMvPolynomialCondition_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), EqnMonicCondition s ℓ Λ →
  0 ≤ B → ∀ η, DegreeHouseCondition ℓ m η B → ∃ P, DegreeHouseCondition ℓ m (η - mvPolynomialInProof_25 s P) (Real.exp (10 * m * Λ)) ∧
    DegreeOfCoeffCondition ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F)) * B + Real.exp (3 * m * Λ))
def NumberFieldMvPolynomialCondition_52 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), EqnMonicCondition s ℓ Λ →
  0 ≤ B → ∀ P, DegreeHouseCondition ℓ m (mvPolynomialInProof_25 s P) B → ∃ P', DegreeCoeffCondition m (mvPolynomialInProof_25 s P') (mvPolynomialInProof_25 s P) ∧
    DegreeOfCoeffCondition ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def NumberFieldHouseCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (valueImpl s) → (∀ i, ∃ P,
        DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (X i - C a * X i₁)

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

def addSubmonoidIffCoeff (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
def supportHouse_3 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def DegreeMvPoCondition {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def DegreeMvPolynomialCondition {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  DegreeMvPoCondition i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def mvPolynomialInProof_120 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def ConstantCoeffMvPolynomialCondition {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, DegreeCoeffCondition m (aeval Φ (aeval G η)) η ∧ DegreeCoeffCondition m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure MvPolynomialHouseExpHouseData (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  leSupMemUnivLe : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  hExpBound_3 : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  hTotalDegreeLtM : ∀ i, DegreeCoeffCondition 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (mvPolynomialInProof_120 i₁ a h i)
def MvPolynomialHouseExpHouseData.supportMemIdeal {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvPolynomialInProof_120 i₁ N.a N.h i)
def IdealSpanCondition {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure MvPolynomialRankRankInjHouseData (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, ConstantCoeffMvPolynomialCondition m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (addSubmonoidIffCoeff r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  finsuppDistinct : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  eNNRealLeMul : ∀ μ ∈ addSubmonoidIffCoeff r m, |wt μ| ≤ H
  shift : ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ N : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧ (aeval Φ (mvPolynomialInProof_25 s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, rank μ < rank ν → (aeval Φ (mvPolynomialInProof_25 s P)).coeff ν = 0) ∧
    DegreeOfCoeffCondition ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def NumberFieldMvPolynomialCondition_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (X i - C a * X i₁)) →
  finrankExp F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (MvPolynomialHouseExpHouseData s m i₁ i₂ β A)
def MvPolynomialMvPolynomialCondition_2 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, DegreeCoeffCondition 2 (h i) 0) → ∃ Φ,
      ConstantCoeffMvPolynomialCondition m Φ (mvPolynomialInProof_120 i₁ a h)
def NumberFieldMvPolynomialCondition_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.supportMemIdeal '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def NumberFieldSupportHouseCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, IdealSpanCondition m i₁ i₂ N.supportMemIdeal Γ ∧ supportHouse_3 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ supportHouse_3 ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ
def MvPolynomialDegreeCondition : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → ConstantCoeffMvPolynomialCondition m Φ G → IdealSpanCondition m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ DegreeMvPoCondition i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def NumberFieldMvPolynomialCondition_114 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → ConstantCoeffMvPolynomialCondition m Φ (mvPolynomialInProof_120 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (C γ * η)) →
      finrankExp F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ M : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧
    (aeval Φ (mvPolynomialInProof_25 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, ν ≠ μ → ¬ DegreeMvPolynomialCondition i₁ i₂ ν μ → (aeval Φ (mvPolynomialInProof_25 s P)).coeff ν = 0) ∧
    DegreeHouseCondition ℓ m (mvPolynomialInProof_25 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def RankInjOnCondition : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (addSubmonoidIffCoeff r m) ∧
    ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ ν ∈ addSubmonoidIffCoeff r m, DegreeMvPolynomialCondition i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (addSubmonoidIffCoeff r m).card ≤ (r + 1) ^ m ∧
  ((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def NumberFieldHouseCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), EqnMonicCondition s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logInProof_4 F) →
  (∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (X i - C a * X i₁)) →
  Nonempty (MvPolynomialRankRankInjHouseData s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + indicatorIdentity_2 F))
    (m ^ 5 * logInProof_4 F + 40 * m ^ 4 * (r + indicatorIdentity_2 F) * (r + 1) ^ m))
def NumberFieldFinProdFinEquivCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (MvPolynomialRankRankInjHouseData s m k' ℓ H E) →
  Nonempty (NumberFieldMatrixUnitHouseData (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def NumberFieldHouseCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logInProof_4 F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * indicatorIdentity_2 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    EqnMonicCondition s ℓ (2 * 10 ^ 6 * indicatorIdentity_2 F ^ 2 * (logInProof_4 F + Real.log (K + 1)))

def ArithmeticAllDegreesFormCondition_24 : Prop := NumberFieldIndicatorIdentity_3 → NumberFieldIndicatorIdentity_2 → NumberFieldExpCondition_4 →
    NumberFieldHouseCondition_8
def ArithmeticAllDegreesFormCondition_25 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldMvPolynomialCondition_47
def ArithmeticAllDegreesFormCondition_32 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldDifferentIdealCondition_2
def ArithmeticAllDegreesFormCondition_22 : Prop := IdealMvPolynomialCondition_19 → NumberFieldIdealCondition_9
def ArithmeticAllDegreesFormCondition_27 : Prop := NumberFieldIdealCondition_9 → NumberFieldSurjectiveCondition_2
def ArithmeticAllDegreesFormCondition_31 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldMvPolynomialCondition_47 → NumberFieldDifferentIdealCondition_2 →
    NumberFieldSurjectiveCondition_2 → NumberFieldMvPolynomialCondition_30
def ArithmeticAllDegreesFormCondition_30 : Prop := NumberFieldHouseCondition → NumberFieldMvPolynomialCondition_59
def ArithmeticAllDegreesFormCondition_23 : Prop := NumberFieldHouseCondition → NumberFieldMvPolynomialCondition_30 → NumberFieldMvPolynomialCondition_59 → NumberFieldMvPolynomialCondition_52
def ArithmeticAllDegreesFormCondition_50 : Prop := NumberFieldMvPolynomialCondition_38 → NumberFieldSupportHouseCondition
def ArithmeticAllDegreesFormCondition_47 : Prop := NumberFieldSupportHouseCondition → MvPolynomialDegreeCondition → NumberFieldMvPolynomialCondition_114
def ArithmeticAllDegreesFormCondition_39 : Prop := NumberFieldSurjectiveCondition → NumberFieldMvPolynomialCondition_52 → NumberFieldMvPolynomialCondition_44 → MvPolynomialMvPolynomialCondition_2 →
    NumberFieldMvPolynomialCondition_114 → RankInjOnCondition →
  NumberFieldHouseCondition_11
def ArithmeticAllDegreesFormCondition_20 : Prop := NumberFieldHouseCondition_8 → NumberFieldValueCondition → NumberFieldDifferentIdealCondition_2 →
    NumberFieldHouseCondition_3 → NumberFieldHouseCondition_11 →
  NumberFieldFinProdFinEquivCondition → NumberFieldIndicatorIdentity

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

def NumberFieldExpCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  TraceHouseCondition (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-cfInProof F) ≤ house x

def NumberFieldExpCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-cfInProof F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, TraceHouseCondition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def ArithmeticAllDegreesFormCondition_75 : Prop := NumberFieldExpCondition_7 → NumberFieldExpCondition_6

def NumberFieldFinrankExpCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExp F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def NumberFieldFinrankCondition_158 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), HouseFinrankCondition_2 b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, TraceHouseCondition b t) ∧
    ∀ g, TraceHouseCondition b g → ∃ t ∈ T, TraceHouseCondition (id : 𝓞 F → 𝓞 F) (g - t)

def NumberFieldIdealCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def NumberFieldHouseCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, TraceHouseCondition b l → ∃ t ∈ T, TraceHouseCondition (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ HouseFinrankCondition b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, TraceHouseCondition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def ArithmeticAllDegreesFormCondition_64 : Prop := NumberFieldFinrankExpCondition → NumberFieldFinrankCondition_158 → NumberFieldIdealCondition_7 →
  NumberFieldHouseCondition_4 → NumberFieldExpCondition_6 → NumberFieldFinrankCondition_59

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm

def MatrixLinearIndependentCondition_5 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def MatrixMulVecCondition_2 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def MatrixCondition_28 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def MatrixConditionCondition_10 : Prop := MatrixLinearIndependentCondition_5 → MatrixMulVecCondition_2 → MatrixCondition_28 →
  MatrixMulVecCondition

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

def NumberFieldBasisCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), BasisFinrankHouseGramSchmidtData F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * expLog F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def NumberFieldMvPolynomialCondition_78 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  DegreeCoeffCondition 2 (mvPolynomialInProof_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def MvPolynomialExpCondition_3 : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  DegreeOfCoeffCondition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, DegreeOfCoeffCondition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, DegreeOfCoeffCondition ℓ k P B → DegreeOfCoeffCondition ℓ k Q B' →
    DegreeOfCoeffCondition ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), DegreeOfCoeffCondition ℓ k P B →
    DegreeOfCoeffCondition ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → DegreeOfCoeffCondition ℓ k P B → DegreeOfCoeffCondition ℓ k' P B'

def ArithmeticAllDegreesFormCondition_62 : Prop :=
  NumberFieldBasisCondition_4 → NumberFieldMvPolynomialCondition_78 → MvPolynomialExpCondition_3 → ArithmeticAllDegreesFormCondition_32

end Arithmetic.AllDegreesForm

end
