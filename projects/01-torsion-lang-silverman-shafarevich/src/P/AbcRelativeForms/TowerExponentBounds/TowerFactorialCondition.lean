import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight
import P.AbcRelativeForms.EtaleCharts.AbcStatementTowerCondition
import P.AbcRelativeForms.TowerExponentBounds.ArithmeticRelativeFormCondition
import P.AbcPolynomialMethod.AbcStatements.RelativeAt

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht tower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def LamAevalCondition : Prop := AevalPderivCondition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def UnivDerivationCondition (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, derivationInProof_2 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def ArithmeticRelativeFormCondition_2 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  LamAevalCondition 𝓛 c a → ∃ v, UnivDerivationCondition 𝓛 c a v

def MvPolynomialAevalCondition_18 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  AevalPderivCondition T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def NumberFieldCardCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.CardNatAbsCondition g → LamAevalCondition 𝓛 c a → MvPolynomialAevalCondition_2 g h (a ∘ 𝓛.e) → ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c' : renameInProof_8.γ → k),
    renameInProof_8.CardNatAbsCondition ((g + 2) ^ (d + 3)) ∧ LamAevalCondition renameInProof_8 c' a ∧ renameInProof_8.s + 1 = 𝓛.s ∧ heightImpl c' ≤ heightImpl c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def NumberFieldHeightCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.CardNatAbsCondition g → LamAevalCondition 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * heightImpl c

def NumberFieldMatrixCondition_15 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.CardNatAbsCondition g → LamAevalCondition 𝓛 c a →
  UnivDerivationCondition 𝓛 c a v → (∀ i, Bounded g (ξ i)) → MvPolynomialAevalCondition_2 (G g) (G g * heightImpl c) (a ∘ 𝓛.e) ∨ PowerSeriesCoeffCondition_3 ξ a v

def NumberFieldMatrixCondition_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.CardNatAbsCondition g →
  LamAevalCondition 𝓛 c a → UnivDerivationCondition 𝓛 c a v → (∀ i, Bounded e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (renameInProof_8 : IsAlgClosedCharZeroCondition_2 (Fin 𝓛.s) r) (c' : renameInProof_8.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ renameInProof_8.s = 𝓛.s ∧ renameInProof_8.CardNatAbsCondition (2 * g + 1) ∧
    heightImpl c' = heightImpl c ∧ EtalePointTangentFrames renameInProof_8 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded e P ∧ x l = aeval a P

def NumberFieldFinrankCondition_26 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (lmulCharpoly k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded e P → ht (aeval (lmulCharpoly k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def NumberFieldMatrixCondition_3 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → FinitePlaceInfinitePlaceCondition (x ∘ f) (V.submatrix id f) g → FinitePlaceInfinitePlaceCondition x V g'

def NumberFieldFinrankCondition_24 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.CardNatAbsCondition (2 ^ 2 ^ L) →
  LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L : ℕ) * (heightImpl c + logFinrank (2 ^ 2 ^ factorialInProof_18 d n L) k) ≤ ht x₀ →
  MvPolynomialAevalCondition_2 (2 ^ 2 ^ factorialInProof_18 d n L) (ht x₀ / (Q + 1)) (lmulCharpoly k d x₀ ∘ 𝓛.e)

def valuationEqAlgebraMap (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => existsLogCard d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ factorialInProof_18 d n L + 1) ^ d * valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3) + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L

def arithmeticRelativeForm_2 (d n : ℕ) : ℕ := 2 * valuationEqAlgebraMap d n d (d + n + 2)
def arithmeticRelativeForm_3 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => factorialInProof_18 d n L + d + 3)^[d] (d + n + 2)

def LiftCardConditionCondition : Prop := PrimeCharPCondition.CutOutInWeightImpl → NumberFieldCardCondition_2
def LangCondition_7 : Prop := ∀ b G G', GrowthSteps.MatrixTranslateIsSymmPhaseCases b G G' → LangImpl.NumberFieldPolynomialCondition G → CharZeroMvPolynomialCondition_4 b G → NumberFieldHeightCondition_2 b G'
def ArithmeticRelativeFormCondition_6 : Prop := MvPolynomialAevalCondition_18 → ∀ b G G', GrowthSteps.MatrixTranslateIsSymmPhaseCases b G G' → NumberFieldQuotOfSizeCondition G → CharZeroMvPolynomialCondition_4 b G →
  NumberFieldMatrixCondition_15 b G'
def AbcRelativeFixedDegreeCondition_2 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → ArithmeticRelativeFormCondition_2 → (∀ d, NumberFieldMatrixCondition_15 d (existsLogCard d 3)) → NumberFieldMatrixCondition_6 →
  NumberFieldFinrankCondition_26 → NumberFieldMatrixCondition_3 → MvPolynomialEffectiveFormCondition → NumberFieldRelativeInequalityAt → NumberFieldFinrankCondition_24
def AbcRelativeFixedDegreeCondition : Prop := NumberFieldLogFinrankCondition → NumberFieldCardCondition_2 → (∀ d, NumberFieldHeightCondition_2 d (existsLogCard d 3)) → NumberFieldFinrankCondition_26 → NumberFieldFinrankCondition_24 →
  ∀ d n : ℕ, RelativeAt d n (arithmeticRelativeForm_2 d n) (arithmeticRelativeForm_3 d n)
def TowerFactorialCondition : Prop := MonotoneConditionCondition → ∀ d n : ℕ,
  arithmeticRelativeForm_2 d n ≤ tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  arithmeticRelativeForm_3 d n ≤ tower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end Arithmetic.RelativeForm
