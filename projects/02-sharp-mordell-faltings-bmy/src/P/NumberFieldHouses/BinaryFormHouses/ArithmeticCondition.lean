import P.NumberFieldHouses.CandidateOrderBounds.BetaZeta

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F

def NumberFieldFinrankCondition_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcStatement.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def NumberFieldInfinitePlaceCondition_21 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ AbcStatement.ht ((a : F) / b) + logDiscr F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * logDiscr F

def NumberFieldInfinitePlaceCondition_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ AbcStatement.ht ((x : F) / y) + logDiscr F) →
  ∀ w : InfinitePlace F, AbcStatement.ht ((x : F) / y) - finrank ℚ F * logDiscr F ≤ Real.log (max (w (x : F)) (w (y : F)))

def NumberFieldMvPolynomialCondition_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ rangeCoeff G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def MvPolynomialIsHomogeneousCondition_17 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (mvPolynomialDvdAeval j G).IsHomogeneous q) ∧
  (∀ x y : R, rangeCoeff (mvPolynomialDvdAeval j G) (x + j * y) y = rangeCoeff G x y) ∧
  rangeCoeff (mvPolynomialDvdAeval j G) 0 1 = rangeCoeff G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (mvPolynomialDvdAeval j G) = mvPolynomialDvdAeval (f j) (map f G)) ∧
  mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j G) = G

def MvPolynomialSquarefreeCondition : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (mvPolynomialDvdAeval j G)

def NumberFieldMvPolynomialCondition_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) →
    ∀ i, varLocalHeight ((mvPolynomialDvdAeval (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def MvPolynomialIsHomogeneousCondition_21 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (polynomialInProof_7 G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), polynomialInProof_7 (map f G) = (polynomialInProof_7 G).map f

def CharZeroMvPolynomialCondition_23 : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → rangeCoeff G 0 1 ≠ 0 →
    (polynomialInProof_7 G).natDegree = q ∧ (polynomialInProof_7 G).Separable

def NumberFieldPolynomialCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, varLocalHeight (f.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)

def NumberFieldLogCondition_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧
    varLocalHeight (y * ζ ^ r) ≤ normFinrank y / finrank ℚ F + r * logDiscr F ∧
    varLocalHeight α ≤ (varLocalHeight y - normFinrank y / finrank ℚ F) / r + finrank ℚ F * logDiscr F

def NumberFieldMvPolynomialCondition_23 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → rangeCoeff G x y ≠ 0 →
    uniqueFactorizationMonoidInProof (Ideal.span {rangeCoeff G x y}) ≤
      finrank ℚ F * heightOneSpectrumIntValuation q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def NumberFieldMvPolynomialCondition_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    heightOneSpectrumIntValuation q G a₁ μ = heightOneSpectrumIntValuation q G a b

def NumberFieldMvPolynomialCondition_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), heightOneSpectrumIntValuation q (mvPolynomialDvdAeval (j : 𝓞 F) G) (x + j * y) y = heightOneSpectrumIntValuation q G x y

def NumberFieldMvPolynomialCondition_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) →
    varLocalHeight (rangeCoeff G x y) ≤ B + Real.log (q + 1) + q * max (varLocalHeight x) (varLocalHeight y)

def ArithmeticCondition_86 : Prop := NumberFieldFinrankCondition_62 → NumberFieldFinrankCondition_40
def ArithmeticCondition_376 : Prop := NumberFieldIdealCondition_8 → NumberFieldFinrankCondition_40 → NumberFieldInfinitePlaceCondition_21
def ArithmeticCondition_368 : Prop := NumberFieldFinrankCondition_40 → NumberFieldInfinitePlaceCondition_33
def ArithmeticCondition_184 : Prop := MvPolynomialIsHomogeneousCondition_17 → MvPolynomialSquarefreeCondition
def ArithmeticCondition_390 : Prop := NumberFieldIdealCondition_8 → MaxDerivationCondition → NumberFieldLogCondition_27
def ArithmeticCondition_166 : Prop := MvPolynomialIsHomogeneousCondition_17 → NumberFieldMvPolynomialCondition_28

end Arithmetic.BinaryForms
