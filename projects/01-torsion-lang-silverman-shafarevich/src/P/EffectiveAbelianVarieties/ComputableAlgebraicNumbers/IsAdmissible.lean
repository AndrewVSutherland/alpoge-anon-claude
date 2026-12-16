import P.EffectiveAbelianVarieties.RiemannForms.PrimcodableAlgebraicNumbersCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComputableEvalIdentityCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField

def denseInProof_2 (g k : ℕ) : ℕ := 16 * k * denseInProof g (16 * k)

def ContDiffOnContinuousOnCondition (n : ℕ) (u : AlgebraicNumbers) (v : Set AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def ToLexCondition_2 (n : ℕ) {g : ℕ} (y : toLexInProof (Fin g) 8 → AlgebraicNumbers) : Prop :=
  ∀ a b : toLexInProof (Fin g) 8, ContDiffOnContinuousOnCondition n (y a) (y '' {b' | ∃ t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + 2 • t})

def PrimeAlgebraicNumbersCondition_2 (n : ℕ) (z : AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (γ : RingAut AlgebraicNumbers),
  n < p → SubalgebraMatrixCondition ι 1 γ → γ z = z

def AlgebraicNumbersValuationIdentity {g N M s : ℕ} (w : toLexInProof (Fin g) s → toLexInProof (Fin g) N → AlgebraicNumbers) : Prop := ∃ (e : AlgebraicNumbers →+* ℂ) (Ω : _) (κ : ℂ),
  subringMvPolynomial Ω ∧ κ ≠ 0 ∧ ∀ l b, valuationIdentity_4 N Ω (nNeValuation M (SpanBoundArithmeticActionCondition.up l)) b = κ * e (w l b)

structure SpacePtsConditionCondition (g k m : ℕ) where
  classes : Set (toLexInProof (Fin g) k)
  table : toLexInProof (Fin g) (16 * k * denseInProof_2 g k) → toLexInProof (Fin g) (16 * k) → AlgebraicNumbers
  intermediateFieldInProof_3 : toLexInProof (Fin g) 8 → AlgebraicNumbers
  value : Fin m → toLexInProof (Fin g) (16 * k * denseInProof_2 g k) → AlgebraicNumbers
  origin : Fin m → AlgebraicNumbers
  formsImpl : List ((Fin (denseInProof g (16 * k)) → Fin m) → AlgebraicNumbers)

namespace SpacePtsConditionCondition
variable {g k m : ℕ} (c : SpacePtsConditionCondition g k m)

def ClassesCondition (b : toLexInProof (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ (SpanBoundArithmeticActionCondition.up a).2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ (SpanBoundArithmeticActionCondition.up a).1

structure IsAdmissibleImpl (K : snocLast) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, SpanBoundArithmeticActionCondition.up a = 0
  evalIdentityLtOfLtOfLe : AlgebraicNumbersValuationIdentity (M := denseInProof_2 g k) c.table
  genInProof : Submodule.span AlgebraicNumbers (Set.range c.value) = Submodule.span AlgebraicNumbers ((fun b l => c.table l b) '' {b | c.ClassesCondition b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔ v ∈ Submodule.span AlgebraicNumbers {Q | Q ∈ c.formsImpl}
  mvPolynomialDistinct : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.formsImpl, ∀ μ, Q μ ∈ K
  zero : ∀ l, SpanBoundArithmeticActionCondition.up l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', SpanBoundArithmeticActionCondition.up b' = (2 * k) • SpanBoundArithmeticActionCondition.up b → c.table l b' = c.intermediateFieldInProof_3 b
  distIdentity_20 : ToLexCondition_2 n c.intermediateFieldInProof_3
  formallyUnramifiedLocalization : ∀ l, ∀ a ∈ c.classes, ∀ t, SpanBoundArithmeticActionCondition.up l = (4 * denseInProof_2 g k) • (SpanBoundArithmeticActionCondition.up a + k • t) →
    ∀ i j, PrimeAlgebraicNumbersCondition_2 n (c.value i l / c.value j l)

def MatrixDerivationCondition (H : ℕ) : Prop := k + m + c.formsImpl.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.formsImpl, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def DenMinpolyCondition {K : snocLast} (A : OverSpecGrpGaloisData K) : Prop := ∃ ch : MatrixLinearIndependentCondition A.X (Fin m), ch.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus A).xIdentity_2 c.origin ∧
  ∀ y : Fin m → AlgebraicNumbers, (∃ P : MatrixMvPolynomialMatrixZeroLocus A, ch.AevalIdentityCondition P.xIdentity_2 y) ↔ y ≠ 0 ∧ ∀ Q ∈ c.formsImpl, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end SpacePtsConditionCondition

def NumberFieldIsAdmissibleCondition_2 : Prop := ∀ g k m (c : SpacePtsConditionCondition g k m) (K : snocLast) [NumberField K] n, 2 ≤ n → c.IsAdmissibleImpl K n →
  ∃ A : OverSpecGrpGaloisData K, DimCondition_2 g n A ∧ c.DenMinpolyCondition A

def ComputableNumberFieldCondition_7 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : snocLast) [NumberField K] n (A : OverSpecGrpGaloisData K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → DimCondition_2 (β n) n A →
    ∃ k m, ∃ c : SpacePtsConditionCondition (dim A) k m, c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (H n) ∧ c.DenMinpolyCondition A

def PrimcodableAlgebraicNumbersCondition_2 : Prop := ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition → ∃ R : (AlgebraicNumbers × ℕ) × ℕ × ℕ → List AlgebraicNumbersCarrier,
  Computable R ∧ ∀ α n g H, (∀ x ∈ R ((α, n), g, H), ∃ k m, ∃ c : SpacePtsConditionCondition g k m, c.IsAdmissibleImpl ℚ⟮α⟯ n ∧
    ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, c.DenMinpolyCondition A → XIdentityGetCondition x A) ∧ ∀ k m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl ℚ⟮α⟯ n → c.MatrixDerivationCondition H →
      ∃ x ∈ R ((α, n), g, H), ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, c.DenMinpolyCondition A → XIdentityGetCondition x A

def NumberFieldAlgebraicNumbersCondition_4 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) g (F : AlgebraicNumbersChartOpensComplex A e g) Ω k n
  (y : toLexInProof (Fin g) 8 → AlgebraicNumbers), 2 ≤ n → k ≠ 0 → ValuationSubringRegularOnCondition F.exp.ker Ω k → IdealSpanCondition e y (intermediateFieldInProof_3 8 Ω) →
  (DimCondition_2 g n A ↔ ToLexCondition_2 n y ∧ ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w) (s : DualCondition K) (P : MatrixMvPolynomialMatrixZeroLocus A), n < E.p →
    SubalgebraMatrixCondition E.e 1 s.1 → 4 • P = 0 → s • P = P)

def NumberFieldAlgebraicNumbersCondition_18 : Prop := ∀ (K : snocLast) [NumberField K] (e : AlgebraicNumbers →+* ℂ) (g m : ℕ) (f : (Fin g → ℂ) → Fin m → ℂ) Λ,
  AddSubgroupDifferentiableData f Λ → (∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K), (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') →
  ∃ (A : OverSpecGrpGaloisData K) (F : AlgebraicNumbersChartOpensComplex A e g) (c : MatrixLinearIndependentCondition A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
    (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, IdealSpanCondition e y (f z) → ∃ P, Pt.map A e rfl P = F.exp (T z)) ∧
      (∀ (P : MatrixMvPolynomialMatrixZeroLocus A) y z, Pt.map A e rfl P = F.exp (T z) → (c.AevalIdentityCondition P.xIdentity_2 y ↔ IdealSpanCondition e y (f z))) ∧
      ∀ (P : MatrixMvPolynomialMatrixZeroLocus A) (y : Fin m → AlgebraicNumbers) (s : DualCondition K), c.AevalIdentityCondition P.xIdentity_2 y →
        (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j)

def SubmoduleSpanCondition_9 : Prop := ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : UniformlyEncardCondition g k C Γ) F, X.AddSubmonoidModelCondition F →
  F ∈ Submodule.span ℂ (Set.range X.evalIdentity_10)

def NumberFieldPrimeCondition_4 : Prop := ∀ (L : snocLast) [NumberField L] (n : ℕ),
  (∀ z ∈ L, PrimeAlgebraicNumbersCondition_2 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

def finProdFinEquivFinFunctionFinEquiv {g r : ℕ} (b : toLexInProof (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

noncomputable def matrixIdentity_127 (t : ℕ) (w : List AlgebraicNumbers) (i : Fin t) : AlgebraicNumbers := w.getD i 0

structure PrimcodableAlgebraicNumbersTableData [Primcodable AlgebraicNumbers] : Prop where
  table : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧ x.1.2.1 ∣ x.1.2.2 ∧
    AlgebraicNumbersValuationIdentity (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (finProdFinEquivFinFunctionFinEquiv l) []).getD (finProdFinEquivFinFunctionFinEquiv b) 0
  existsDominatesLocalRing : ComputablePred fun x : ℕ × AlgebraicNumbers × List AlgebraicNumbers => ContDiffOnContinuousOnCondition x.1 x.2.1 {z | z ∈ x.2.2}
  formallyUnramifiedLocalization : ComputablePred fun x : ℕ × AlgebraicNumbers => PrimeAlgebraicNumbersCondition_2 x.1 x.2
  rootIff_2 : ComputablePred fun x : AlgebraicNumbers × AlgebraicNumbers => x.2 ∈ ℚ⟮x.1⟯
  span : ComputablePred fun x : ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers) =>
    matrixIdentity_127 x.1 x.2.1 ∈ Submodule.span AlgebraicNumbers (matrixIdentity_127 x.1 '' {r | r ∈ x.2.2})
  kernel : ComputablePred fun x : ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers) => ∀ v : Fin x.1 → AlgebraicNumbers,
    (∀ r ∈ x.2.1, v ⬝ᵥ matrixIdentity_127 x.1 r = 0) ↔ v ∈ Submodule.span AlgebraicNumbers (matrixIdentity_127 x.1 '' {r | r ∈ x.2.2})

end ExplicitAbelianVarieties
