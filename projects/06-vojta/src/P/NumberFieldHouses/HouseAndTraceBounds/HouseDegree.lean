import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

def addSubmonoidIffCoeff (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def supportHouse_3 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def DegreeMvPoCondition {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def DegreeMvPolynomialCondition {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  DegreeMvPoCondition i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def mvPolynomialInProof_120 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def ConstantCoeffMvPolynomialCondition {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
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
def MvPolynomialHouseExpHouseData.supportMemIdeal {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ} (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvPolynomialInProof_120 i₁ N.a N.h i)
def IdealSpanCondition {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r) (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧ Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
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
  shift : ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ N : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧ (aeval Φ (mvPolynomialInProof_25 s P)).coeff μ = N * step μ ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, rank μ < rank ν → (aeval Φ (mvPolynomialInProof_25 s P)).coeff ν = 0) ∧
    DegreeOfCoeffCondition ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def NumberFieldMvPolynomialCondition_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (X i - C a * X i₁)) →
  finrankExp F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (MvPolynomialHouseExpHouseData s m i₁ i₂ β A)
def MvPolynomialMvPolynomialCondition_2 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, DegreeCoeffCondition 2 (h i) 0) → ∃ Φ, ConstantCoeffMvPolynomialCondition m Φ (mvPolynomialInProof_120 i₁ a h)
def NumberFieldMvPolynomialCondition_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧ constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.supportMemIdeal '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def NumberFieldSupportHouseCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, IdealSpanCondition m i₁ i₂ N.supportMemIdeal Γ ∧ supportHouse_3 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ supportHouse_3 ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ
def MvPolynomialDegreeCondition : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r) (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → ConstantCoeffMvPolynomialCondition m Φ G → IdealSpanCondition m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m → ¬ DegreeMvPoCondition i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def NumberFieldMvPolynomialCondition_114 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → ConstantCoeffMvPolynomialCondition m Φ (mvPolynomialInProof_120 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (C γ * η)) → finrankExp F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ M : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧
    (aeval Φ (mvPolynomialInProof_25 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, ν ≠ μ → ¬ DegreeMvPolynomialCondition i₁ i₂ ν μ → (aeval Φ (mvPolynomialInProof_25 s P)).coeff ν = 0) ∧
    DegreeHouseCondition ℓ m (mvPolynomialInProof_25 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def RankInjOnCondition : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r), (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (addSubmonoidIffCoeff r m) ∧
    ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ ν ∈ addSubmonoidIffCoeff r m, DegreeMvPolynomialCondition i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (addSubmonoidIffCoeff r m).card ≤ (r + 1) ^ m ∧
  ((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def NumberFieldHouseCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), EqnMonicCondition s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logInProof_4 F) →
  (∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (X i - C a * X i₁)) →
  Nonempty (MvPolynomialRankRankInjHouseData s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + indicatorIdentity_2 F))
    (m ^ 5 * logInProof_4 F + 40 * m ^ 4 * (r + indicatorIdentity_2 F) * (r + 1) ^ m))
def NumberFieldFinProdFinEquivCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F) (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (MvPolynomialRankRankInjHouseData s m k' ℓ H E) →
  Nonempty (NumberFieldMatrixUnitHouseData (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def NumberFieldHouseCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logInProof_4 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * indicatorIdentity_2 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    EqnMonicCondition s ℓ (2 * 10 ^ 6 * indicatorIdentity_2 F ^ 2 * (logInProof_4 F + Real.log (K + 1)))

def ArithmeticAllDegreesFormCondition_24 : Prop := NumberFieldIndicatorIdentity_3 → NumberFieldIndicatorIdentity_2 → NumberFieldExpCondition_4 → NumberFieldHouseCondition_8
def ArithmeticAllDegreesFormCondition_25 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldMvPolynomialCondition_47
def ArithmeticAllDegreesFormCondition_32 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldDifferentIdealCondition_2
def ArithmeticAllDegreesFormCondition_22 : Prop := IdealMvPolynomialCondition_19 → NumberFieldIdealCondition_9
def ArithmeticAllDegreesFormCondition_27 : Prop := NumberFieldIdealCondition_9 → NumberFieldSurjectiveCondition_2
def ArithmeticAllDegreesFormCondition_31 : Prop := NumberFieldHouseCondition → NumberFieldValueCondition → NumberFieldMvPolynomialCondition_47 → NumberFieldDifferentIdealCondition_2 → NumberFieldSurjectiveCondition_2 → NumberFieldMvPolynomialCondition_30
def ArithmeticAllDegreesFormCondition_30 : Prop := NumberFieldHouseCondition → NumberFieldMvPolynomialCondition_59
def ArithmeticAllDegreesFormCondition_23 : Prop := NumberFieldHouseCondition → NumberFieldMvPolynomialCondition_30 → NumberFieldMvPolynomialCondition_59 → NumberFieldMvPolynomialCondition_52
def ArithmeticAllDegreesFormCondition_50 : Prop := NumberFieldMvPolynomialCondition_38 → NumberFieldSupportHouseCondition
def ArithmeticAllDegreesFormCondition_47 : Prop := NumberFieldSupportHouseCondition → MvPolynomialDegreeCondition → NumberFieldMvPolynomialCondition_114
def ArithmeticAllDegreesFormCondition_39 : Prop := NumberFieldSurjectiveCondition → NumberFieldMvPolynomialCondition_52 → NumberFieldMvPolynomialCondition_44 → MvPolynomialMvPolynomialCondition_2 → NumberFieldMvPolynomialCondition_114 → RankInjOnCondition →
  NumberFieldHouseCondition_11
def ArithmeticAllDegreesFormCondition_20 : Prop := NumberFieldHouseCondition_8 → NumberFieldValueCondition → NumberFieldDifferentIdealCondition_2 → NumberFieldHouseCondition_3 → NumberFieldHouseCondition_11 →
  NumberFieldFinProdFinEquivCondition → NumberFieldIndicatorIdentity

end Arithmetic.AllDegreesForm
