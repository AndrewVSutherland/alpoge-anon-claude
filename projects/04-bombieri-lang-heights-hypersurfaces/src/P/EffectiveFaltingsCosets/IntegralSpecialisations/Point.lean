module
public import P.DiophantineApplications.AbcStatementSettings.Pair
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

@[expose] public section

noncomputable section
namespace Arithmetic.V
open NumberField Height Module AbcStatement

def matrixDet_2 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure PointImpl (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def PointImpl.val {K F : Type} [Field K] [Field F] (z : PointImpl K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def infinitePlaceMult {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure FieldCharZeroCharZeroContractionData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  contractionInProof : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] FieldCharZeroCharZeroContractionData.field FieldCharZeroCharZeroContractionData.charZero

def ArithmeticCondition_64 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, NumberFieldFinrankCondition_11 d ι κ n s k J₀ Q

def DualCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def CharZeroIntermediateFieldCondition_11 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, matrixDet_2 aevalEqPolynomial (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : PointImpl X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (matrixDet_2 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (matrixDet_2 aevalEqPolynomial (u a)))) ≤ N * μ * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (matrixDet_2 aevalEqPolynomial (u a)))) ≤ μ * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))))

def MatrixDetNumberFieldCondition (𝒟 : Set ℕ) : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : PointImpl X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def PairNumberFieldCondition_2 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDet (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : PointImpl P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def PairCondition_12 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) →
  ∀ ε > 0, ∃ U : P.SubalgebraPairData f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.NumberFieldFinrankCondition_43 m k U d ε fun L => C * (1 + L)

def UnivDualConditionCondition : Prop := ArithmeticCondition_64 → ∀ d, MatrixDetNumberFieldCondition {d}
def UnivDualConditionCondition_2 : Prop := ArithmeticCondition_64 → MatrixDetNumberFieldCondition Set.univ
def AbcRelativeFixedDegreeCondition : Prop := DualCondition_2 → CharZeroIntermediateFieldCondition_11 → ∀ 𝒟, MatrixDetNumberFieldCondition 𝒟 → PairNumberFieldCondition_2 𝒟 fun C L => C * (1 + L)
def GermCondition : Prop := ∀ 𝒟, (PairNumberFieldCondition_2 𝒟 fun C L => C * (1 + L)) → PairCondition_12 𝒟
def UniformCondition_4 : Prop := (∀ d, PairNumberFieldCondition_2 {d} fun C L => L + C) → PairCondition_3
def UniformCondition_15 : Prop := PairCondition_2 → IsCMConditionCurvesCondition
def UniformCondition_13 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_15
def MonotoneConditionExplicitCondition : Prop := IsCMConditionCurvesCondition → NumberFieldMvPolynomialCondition_32
def UniformCondition : Prop := (PairCondition_2 → UniformImpl) ∧ (PairCondition_3 → SharpInequalityAtCondition)

theorem dualContraction_3 (maxInProof_9 : ArithmeticCondition_64) (dual : DualCondition_2) (contraction : CharZeroIntermediateFieldCondition_11) (gate : UnivDualConditionCondition)
    (algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition) (valuationConditionIff : GermCondition) : PairCondition_2 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := valuationConditionIff _ (algebraicIndependentGtIdeal dual contraction _ (gate maxInProof_9 d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem dualContraction_2 (maxInProof_9 : ArithmeticCondition_64) (dual : DualCondition_2) (contraction : CharZeroIntermediateFieldCondition_11) (gate : UnivDualConditionCondition_2)
    (algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition) (valuationConditionIff : GermCondition) : PairCondition_4 := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := valuationConditionIff _ (algebraicIndependentGtIdeal dual contraction _ (gate maxInProof_9)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end Arithmetic.V
