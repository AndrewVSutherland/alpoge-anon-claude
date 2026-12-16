import P.TranscendenceValuations.ProjectiveLineMaps.ProjectiveLineEndomorphism
import P.TranscendenceValuations.ProjectiveLineMaps.CenterInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def abelianVarietyGrpProper (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def evalDistinct (f : ProjectiveLineEndomorphism K de) (x : Option K) : Option K := abelianVarietyGrpProper (f.arithmeticActionImpl (homogeneousCoords x))

def existsDifferentiableOnMetric (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def hvImpl (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n

def logHeightLeFinrank_2 (f : ProjectiveLineEndomorphism K de) : ℝ := finrank ℚ K + formsHeight de ![f.F, f.G]

theorem sizeIdentity_5 (f : ProjectiveLineEndomorphism K de) (x : Option K) : canonicalHeight f x = hvImpl f (homogeneousCoords x) := rfl

end Defs

def modelInProof_2 : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : ProjectiveLineEndomorphism K de),
  (existsDifferentiableOnMetric f.F).natDegree ≤ de ∧ (existsDifferentiableOnMetric f.G).natDegree ≤ de ∧ IsCoprime (existsDifferentiableOnMetric f.F) (existsDifferentiableOnMetric f.G) ∧
  ((existsDifferentiableOnMetric f.F).coeff de ≠ 0 ∨ (existsDifferentiableOnMetric f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), formCoeffs de ![f.F, f.G] (0, k) = (existsDifferentiableOnMetric f.F).coeff k ∧
    formCoeffs de ![f.F, f.G] (1, k) = (existsDifferentiableOnMetric f.G).coeff k) ∧
  (∀ v i, f.arithmeticActionImpl v i = ∑ k : Fin (de + 1), formCoeffs de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.arithmeticActionImpl ![x, 1] = ![(existsDifferentiableOnMetric f.F).eval x, (existsDifferentiableOnMetric f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.arithmeticActionImpl v ≠ 0) ∧ ∀ (c : K) v, f.arithmeticActionImpl (c • v) = c ^ de • f.arithmeticActionImpl v

def M1Impl : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def AlgebraicNumbersIsCMCondition : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.arithmeticActionImpl v) - de * logHeight v| ≤ C * logHeightLeFinrank_2 f

def M3Impl : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (hvImpl f v)) ∧
    0 ≤ hvImpl f v ∧ |hvImpl f v - logHeight v| ≤ C * logHeightLeFinrank_2 f ∧ hvImpl f (f.arithmeticActionImpl v) = de * hvImpl f v ∧
    (∀ c : K, c ≠ 0 → hvImpl f (c • v) = hvImpl f v) ∧ hvImpl f (homogeneousCoords (abelianVarietyGrpProper v)) = hvImpl f v

def NumberFieldValuationCondition : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (u : GL (Fin 2) K),
  ∃ g : ProjectiveLineEndomorphism K de, logHeightLeFinrank_2 g = finrank ℚ K + formsHeight de (conjugateForms u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.arithmeticActionImpl (u.1.mulVec v) = u.1.mulVec (f.arithmeticActionImpl v) ∧ (v ≠ 0 → hvImpl g (u.1.mulVec v) = hvImpl f v)

def NumberFieldValuationCondition_2 : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : ProjectiveLineEndomorphism K de),
  ∃ g : ProjectiveLineEndomorphism K (de ^ n), ∀ v, g.arithmeticActionImpl v = f.arithmeticActionImpl^[n] v

def NumberFieldLogHeightCondition_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : ProjectiveLineEndomorphism L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.arithmeticActionImpl ![x, 1]) ≤ 2 * U) → TruncCarrier U n A

def RedAlgebraMapMapAlgebraMapOnFunData {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : ProjectiveLineEndomorphism K de) (g : ProjectiveLineEndomorphism L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def NumberFieldCondition_34 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : ProjectiveLineEndomorphism K de), ∃ g : ProjectiveLineEndomorphism L de, RedAlgebraMapMapAlgebraMapOnFunData s f g

def NumberFieldFinrankCondition_161 : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : ProjectiveLineEndomorphism K de) (g : ProjectiveLineEndomorphism L de), RedAlgebraMapMapAlgebraMapOnFunData s f g →
    finrank ℚ K * logHeightLeFinrank_2 g = finrank ℚ L * logHeightLeFinrank_2 f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * hvImpl g (fun i => s (v i)) = finrank ℚ L * hvImpl f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.arithmeticActionImpl^[n] (fun i => s (v i)) = c • fun i => s (f.arithmeticActionImpl^[n] v i)

def NumberFieldFinrankCondition_9 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (U : ℝ),
  C * logHeightLeFinrank_2 f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → TruncCarrier (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * hvImpl f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : IdealIndRenameBindData) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.arithmeticActionImpl^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * hvImpl f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : NumberFieldCloseLogHeightSetupData L P (U * finrank ℚ L),
      A.SignIdentityWittVectorCondition s X fun x => f.arithmeticActionImpl^[J] ![x, 1] 0 / f.arithmeticActionImpl^[J] ![x, 1] 1

def MvPolynomialCondition_2 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ NumberFieldFinrankCondition_9 de C

def NumberFieldCardCondition_20 : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : ProjectiveLineEndomorphism K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', evalDistinct g (x.map s) = y.map s) → ∃ f : ProjectiveLineEndomorphism K' de, RedAlgebraMapMapAlgebraMapOnFunData s f g

def EvalDistinctCardCondition_2 : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : ProjectiveLineEndomorphism K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, evalDistinct f x = y) → T.card ≤ de

def hcoordEach : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, abelianVarietyGrpProper (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def NumberFieldLamCondition : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : IdealIndRenameBindData, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def ContainsSpecialLinearNumberField_3 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → NumberFieldFinrankCondition_9 de C → ContainsSpecialLinearImpl de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → logHeightLeFinrank_2 f ≤ 2 * size f → (∀ x ∈ T, canonicalHeight f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* AlgebraicNumbersImpl, σ ≠ σ' → ¬ SecNilIsNilpotentSecData σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def NumberFieldAlgebraicNumbersCondition_14 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → NumberFieldFinrankCondition_9 de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* AlgebraicNumbersImpl),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → logHeightLeFinrank_2 f ≤ 2 * size f → (∀ x ∈ T, canonicalHeight f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → SecNilIsNilpotentSecData σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : ProjectiveLineEndomorphism K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, canonicalHeight f x ≤ η * size f) → ∀ x ∈ T', canonicalHeight f' x ≤ η * size f'

def NumberFieldFinrankCondition_80 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : ProjectiveLineEndomorphism K de) (T' : Finset (Option K)), size g = size f ∧ logHeightLeFinrank_2 g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, canonicalHeight g x' = canonicalHeight f x

structure ModelSizeData : Prop where
  m0 : modelInProof_2
  m1 : M1Impl
  prodEqMul : logHeightDistinct → modelInProof_2 → AlgebraicNumbersIsCMCondition
  maxLeMaxRightMap : modelInProof_2 → AlgebraicNumbersIsCMCondition → M3Impl
  modelInProof : modelInProof_2 → M3Impl → NumberFieldValuationCondition
  sizeInProof : NumberFieldValuationCondition_2
  modelInProof_3 : modelInProof_2 → NumberFieldLogHeightCondition_2
  sizeInProof_9 : NumberFieldCondition_34
  modelInProof_10 : modelInProof_2 → M1Impl → M3Impl → NumberFieldFinrankCondition_161
  modelInProof_4 : modelInProof_2 → M3Impl → NumberFieldValuationCondition_2 → NumberFieldLogHeightCondition_2 → NumberFieldCondition_34 → NumberFieldFinrankCondition_161 → MvPolynomialCondition_2
  modelInProof_5 : modelInProof_2 → NumberFieldCardCondition_20
  modelInProof_8 : modelInProof_2 → EvalDistinctCardCondition_2
  f1 : hcoordEach
  f2 : NumberFieldLamCondition
  powBoundCardGtMap : NumberFieldAlgebraicNumbersCondition_3 → NumberFieldFinrankCondition_7 → NumberFieldFinrankCondition_80 → ContainsSpecialLinearNumberField_3
  centerInvariantModel : CenterInvariant → modelInProof_2 → M3Impl → NumberFieldValuationCondition → NumberFieldValuationCondition_2 → NumberFieldFinrankCondition_161 → NumberFieldCardCondition_20 → EvalDistinctCardCondition_2 → hcoordEach → NumberFieldLamCondition → NumberFieldFinrankCondition_80 → NumberFieldAlgebraicNumbersCondition_14
  mvPolynomialIInfNonnegMap : M3Impl → NumberFieldValuationCondition → NumberFieldFinrankCondition_80
  f3Impl : MvPolynomialCondition_2 → ContainsSpecialLinearNumberField_3 → NumberFieldAlgebraicNumbersCondition_14 → NumberFieldFinrankCondition_80 → ∀ de, ContainsSpecialLinearNumberField de

theorem powBoundCardGt (h : BinaryPolynomialSubIffPrimrecGtData) (t : ModelSizeData) (de : ℕ) : ContainsSpecialLinearNumberField de := by
  obtain ⟨powBoundInProof_23, cardGt, key⟩ := h.centerInvariant_2
  have maxLeMaxRightMap := t.maxLeMaxRightMap t.m0 (t.prodEqMul h.ofNatCond t.m0)
  have modelInProof := t.modelInProof t.m0 maxLeMaxRightMap
  have lieInProof_5 := t.modelInProof_10 t.m0 t.m1 maxLeMaxRightMap
  have c := t.mvPolynomialIInfNonnegMap maxLeMaxRightMap modelInProof
  exact t.f3Impl (t.modelInProof_4 t.m0 maxLeMaxRightMap t.sizeInProof (t.modelInProof_3 t.m0) t.sizeInProof_9 lieInProof_5) (t.powBoundCardGtMap powBoundInProof_23 cardGt c)
    (t.centerInvariantModel key t.m0 maxLeMaxRightMap modelInProof t.sizeInProof lieInProof_5 (t.modelInProof_5 t.m0) (t.modelInProof_8 t.m0) t.f1 t.f2 c) c de

end ProjectiveLineDynamics.mvPolynomialInProof_2
