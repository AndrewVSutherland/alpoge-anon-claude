import P.ArithmeticHyperbolicity.PluriformHeightBounds.Frames2

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height

namespace Arithmetic.BombieriLang

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ModelCountSizeEqnData.ValuationSubringValuationCondition_4 {Y : Model k K} (Δ : ModelCountSizeEqnData Y) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : Prop := ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) →
  (∃ l, 1 ≤ O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j)) ∨ ∃ x, O.valuation x < 1 ∧
    ∀ l, O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

def CharZeroModelCondition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (Δ : ModelCountSizeEqnData Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), (⊤ : IntermediateField ℚ k).FG → Δ.IndependentRatiosValuationSubring m τ f → c ≠ 0 →
  (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {v : Fin p → F | ∃ y, AdditiveToMulCondition Y y ∧ aeval y G ≠ 0 ∧ Δ.ValuationSubringValuationCondition_4 T y ∧
          ∀ i, v i * aeval y (q 0) = aeval y (q i.succ)}.Finite

def CharZeroFiniteDimensionalCondition_9 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : ProjVariety k) (F : Type) [Field F]
  [Algebra k F] [FiniteDimensional k F], (⊤ : IntermediateField ℚ k).FG → ¬ V.MvPolynomialIsHomogeneousCondition_27 F →
    IndependentRatiosValuationSubring_2 k V.functionFieldInProof

def CharZeroIntermediateFieldCondition_41 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : ProjVariety k) (n : ℕ),
  0 < n → (⊤ : IntermediateField ℚ k).FG → HasTrdegPluriFormCondition k V.functionFieldInProof n →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ G ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {x : Projectivization F (Fin (V.M + 1) → F) | V.IsPointInProof x.rep ∧ aeval x.rep G ≠ 0}.Finite

def CharZeroModelCondition_14 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (Δ : ModelCountSizeEqnData Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IndependentRatiosValuationSubring m τ f →
  AlgebraicIndependent k τ ∧ (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation k K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧ matrixDependent D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / matrixDependent D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.GroundMvPolynomialMonicDownData O j x ∧ y = x ^ Δ.weight j))

def ModelCountSizeEqnData.IsSmoothIsSaturatedCondition {Y : Model k K} (Δ : ModelCountSizeEqnData Y) {F : Type} [Field F] [NumberField F] (z : PointImpl K F)
    (w : FinitePlace F) : Prop := ∀ j b l, aeval Y.x (Δ.eqn j l) ≠ 0 →
  (∀ i, Y.x i / Y.x b ∈ z.A ∧ w (z.val (Y.x i / Y.x b)) ≤ 1) →
  (∀ l', aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) ∈ z.A ∧
    w (z.val (aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l))) ≤ 1) →
  aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j ∈ z.A → w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 →
    w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def ArithmeticCondition_305 {F : Type} [Field F] (z : PointImpl K F) (G : Finset K) : Prop :=
  ∀ a ∈ G, a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)

def CharZeroModelCondition_31 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (Δ : ModelCountSizeEqnData Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IndependentRatiosValuationSubring m τ f →
  ∃ (D : Fin p → Derivation k K K) (r : ℕ) (u : Fin r → Fin p → K) (G G₀ : Finset K) (S : Finset k) (C : ℝ),
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ (∀ β, matrixDependent D (u β) ≠ 0 ∧ ∀ i, u β i ∈ G₀) ∧
    (∀ a ∈ G₀, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K F) (T : Finset F), ArithmeticCondition_305 z G → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.IsSmoothIsSaturatedCondition z w) → ∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * infinitePlaceMult (fun β => z.val (matrixDependent D (u β))) (fun β i => z.val (u β i)) a b +
          C * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + ∑ c ∈ T, logHeight₁ c)

def CharZeroIsAlgebraicCondition_2 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (g : ι → K) (G₀ : Finset K),
  (∀ a ∈ G₀, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a) → ∃ (h : MvPolynomial ι ℤ) (C : ℝ),
    aeval g h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K F), (∀ i, g i ∈ z.A) → (aeval g h)⁻¹ ∈ z.A →
      ∀ a ∈ insert (aeval g h)⁻¹ (G₀ : Set K), a ∈ z.A →
        logHeight₁ (z.val a) ≤ C * (finrank ℚ F + ∑ i, logHeight₁ (z.val (g i)))

def CharZeroModelCondition_8 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (Δ : ModelCountSizeEqnData Y) (p m r : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (t : Fin r → k), (⊤ : IntermediateField ℚ k).FG →
  IsTranscendenceBasis ℚ t → Δ.IndependentRatiosValuationSubring m τ f → ∃ G G₀ : Finset K, (∀ i, f i / f 0 ∈ G₀) ∧ ∀ d, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K F) (T : Finset F), finrank ℚ F = d → ArithmeticCondition_305 z G →
      (∀ a ∈ G₀, a ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) → (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.IsSmoothIsSaturatedCondition z w) →
        ∀ a ∈ G₀, logHeight₁ (z.val a) ≤ C * (1 + Real.log |(discr F : ℝ)| +
          ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + ∑ c ∈ T, logHeight₁ c)

def ArithmeticCondition_4 {F E : Type} [Field F] [Field E] (π : PointImpl F E) : Prop := ∀ a, a ∈ π.A ∨ (a⁻¹ ∈ π.A ∧ π.val a⁻¹ = 0)

def CharZeroPolynomialCondition : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (r : ℕ) (t : Fin r → F)
  (θ : F) (P : Polynomial (MvPolynomial (Fin r) ℚ)) (t₀ : Fin r → ℚ) (realInProof_3 : E), AlgebraicIndependent ℚ t →
  IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤ → P.Monic → Irreducible P →
  P.eval₂ (aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0 →
  Polynomial.aeval realInProof_3 (P.map (eval t₀)) = 0 → Polynomial.aeval realInProof_3 (P.map (eval t₀)).derivative ≠ 0 →
    ∃ π : PointImpl F E, ArithmeticCondition_4 π ∧ θ ∈ π.A ∧ π.val θ = realInProof_3 ∧ ∀ i, t i ∈ π.A ∧ π.val (t i) = t₀ i

def MvPolynomialFractionRingCondition : Prop := ∀ (r : ℕ) (ι : Type) [Finite ι] (h : MvPolynomial (Fin r) ℚ) (C : ℝ), h ≠ 0 →
  {c : ι → FractionRing (MvPolynomial (Fin r) ℚ) | ∀ (a : ι → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ)
    (t₀ : Fin r → ℤ), (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) → eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
      ∀ i, logHeight₁ (eval (fun j => (t₀ j : ℚ)) (a i) / eval (fun j => (t₀ j : ℚ)) b) ≤
        C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))}.Finite

def CharZeroIntermediateFieldCondition_62 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (r : ℕ) (t : Fin r → F)
  (C : ℕ → ℝ), (⊤ : IntermediateField ℚ F).FG → IsTranscendenceBasis ℚ t →
  {σ : ι → F | ∀ (E : Type) [Field E] [NumberField E] (π : PointImpl F E), ArithmeticCondition_4 π → (∀ j, t j ∈ π.A) → (∀ i, σ i ∈ π.A) →
    ∀ i, logHeight₁ (π.val (σ i)) ≤
      C (finrank ℚ E) * (1 + Real.log |(discr E : ℝ)| + ∑ j, logHeight₁ (π.val (t j)))}.Finite

def ArithmeticCondition_598 : Prop := IsLocalRingValuationSubringCondition → PrimeCharPCondition_17 → CharZeroModelCondition_14

def ArithmeticCondition_453 : Prop := ValuationSubringValuationCondition_2 → PointAbsoluteValueCondition → CharZeroModelCondition_14 → CharZeroModelCondition_31

def FramesCondition_2 : Prop := FramesImpl → CharZeroModelCondition_14 → CharZeroModelCondition_31 → CharZeroIsAlgebraicCondition_2 → CharZeroModelCondition_8

def ArithmeticCondition_402 : Prop := CharZeroPolynomialCondition → MvPolynomialFractionRingCondition → CharZeroIntermediateFieldCondition_62

def ArithmeticCondition_361 : Prop :=
  PointAbsoluteValueCondition → ModelMvPolynomialCondition_2 → CharZeroIsAlgebraicCondition_2 → CharZeroModelCondition_8 → CharZeroIntermediateFieldCondition_62 → CharZeroModelCondition_3

def ArithmeticCondition_419 : Prop := CharZeroModelCondition_3 → CharZeroFiniteDimensionalCondition_9

def ArithmeticCondition_417 : Prop := CharZeroModelCondition_3 → CharZeroIntermediateFieldCondition_41

theorem imagePlace (frames : FramesImpl) (loc : IsLocalRingValuationSubringCondition) (ev : PrimeCharPCondition_17) (existsValuationSubringAlgebraMap : ValuationSubringValuationCondition_2)
    (place : PointAbsoluteValueCondition) (point : ModelMvPolynomialCondition_2) (alg : CharZeroIsAlgebraicCondition_2) (above : CharZeroPolynomialCondition)
    (rat : MvPolynomialFractionRingCondition) (bound : ArithmeticCondition_598) (rel : ArithmeticCondition_453) (height : FramesCondition_2)
    (affineHeightBound_3 : ArithmeticCondition_402) (image : ArithmeticCondition_361) (dense : ArithmeticCondition_419)
    (lang : ArithmeticCondition_417) : CharZeroModelCondition_3 ∧ CharZeroFiniteDimensionalCondition_9 ∧ CharZeroIntermediateFieldCondition_41 :=
  have h := image place point alg (height frames (bound loc ev) (rel existsValuationSubringAlgebraMap place (bound loc ev)) alg) (affineHeightBound_3 above rat)
  ⟨h, dense h, lang h⟩

end Arithmetic.BombieriLang
