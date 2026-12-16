import P.TranscendenceValuations.TrdegIntermediateFields.ContainsSpecialLinear
import P.TranscendenceValuations.TrdegIntermediateFields.SubfieldCountableCondition2
import P.TranscendenceValuations.TrdegIntermediateFields.IdealMvPolynomialBaseDenData

set_option autoImplicit false
noncomputable section
namespace UniformPoints.P
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (FrameElimCondition_2 BGtPrimePrimeSetoidData subringInProof_4 IntermediateFieldCharZeroCondition TwoFamGenSymData subalgebraInProof_8 ratFuncSubmodule Box AdjoinDerivationCondition NumberFieldHeightOneSpectrum LeadInlCarrier ht finrankLeMinpoly)
open SmoothHypersurfaces.EffectiveFormImpl (affineHeightIdeal)
open ValuationHeightToolkit (Over)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
section uniformMordellCountSharpEqRoot
variable {k : Type} (K : Type) {N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
def subringInProof_35 [Fintype σ] [DecidableEq σ] (D : σ → Derivation k N N) (m : ℕ) : Submodule k K := Submodule.span k {g | algebraMap K N g ∈ ratFuncSubmodule D m}
variable (k N)
def MulNeZeroMapMulCondition (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), subringInProof_4 (k := k) (algebraMap K N ∘ z) D ∧
  ∃ g ≠ (0 : K), TwoFamGenSymData D m (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N g)
end uniformMordellCountSharpEqRoot
def SubmoduleCharZeroCondition (p : ∀ (k K N : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N], Prop) : Prop := BGtPrimePrimeSetoidData fun k K N _ _ _ _ _ _ => IsGalois K N → p k K N
def ValuationSubringIsTranscendenc (p : ∀ (k K N σ : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k N N) → Prop) : Prop :=
  SubmoduleCharZeroCondition fun k K N _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, subringInProof_4 (k := k) (algebraMap K N ∘ z) D → p k K N σ z D
def SubringSubalgebraCondition_2 : Prop := ValuationSubringIsTranscendenc fun k K N _ _ _ _ _ _ _ _ _ z D => ∃ D₀ μ, subringInProof_4 (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g,
  subalgebraInProof_8 D₀ μ m (fun O => ht x O ^ c) g ↔ TwoFamGenSymData D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g)
def TraceSubringCondition : Prop := ValuationSubringIsTranscendenc fun k K N _ _ _ _ _ _ _ _ _ _ D => (∀ m, (∀ g ∈ ratFuncSubmodule D m, Algebra.trace K N g ∈ subringInProof_35 K D m) ∧ (subringInProof_35 K D m).FG ∧ (∀ j > 0, MulNeZeroMapMulCondition k K N m → MulNeZeroMapMulCondition k K N (j * m)) ∧
  (MulNeZeroMapMulCondition k K N m ↔ subringInProof_35 K D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ subringInProof_35 K D m, ∃ g' ∈ subringInProof_35 K D m, a = g / g'}) K)) ∧
    (GeneralType k N → ∀ (ι : Type) [Fintype ι] (x : ι → N), ∃ m > 0, ∃ g ≠ (0 : K), TwoFamGenSymData D m (fun O => (ht x O)⁻¹) (algebraMap K N g))
def LamBoxCondition_2 : Prop := ValuationSubringIsTranscendenc fun k K N _ _ _ _ _ _ _ _ _ _ D => ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [Algebra F N] [IsScalarTower k F K] [IsScalarTower F K N] [Algebra AlgebraicClosureCarrier k] lam W, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k →
  NumberFieldHeightOneSpectrum k N → 0 < W → Box k F (subringInProof_35 K D (lam * W) : Set K) (2 * W + 1) → (Function.Surjective (algebraMap F K) → MulNeZeroMapMulCondition k K N (lam + 1)) ∧ (GeneralType k N → ∀ m > 0, ∀ d : ℕ, MulNeZeroMapMulCondition F K N m →
    Algebra.trdeg F K = d → ∃ w, ∀ J, (W * J + d).choose d ≤ finrankLeMinpoly F (subringInProof_35 K D ((lam + 1) * m * W * J + w) : Set K))
def TrdegGeneralTypeCondition (v : Prop) (n m : ℕ) : Prop := SubmoduleCharZeroCondition fun k K N _ _ _ _ _ _ => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → (v → NumberFieldHeightOneSpectrum k N) → Algebra.trdeg k N = n → GeneralType k N → MulNeZeroMapMulCondition k K N m
def SubmodulePiecewiseCondition : Prop := ∀ n m, TrdegGeneralTypeCondition True n m → TrdegGeneralTypeCondition False n m
def ComputableGeneralTypeCondition : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, TrdegGeneralTypeCondition True d m) → ValuationSubringIsTranscendenc fun k K N σ _ _ _ _ _ _ _ _ _ D => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k N → GeneralType k N →
  card σ = n → ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (subringInProof_35 K D w) → ∃ l > 0, l ≤ C n m * μ ∧ MulNeZeroMapMulCondition k K N l
def CardSubalgebraCondition_2 : Prop := FrameElimCondition_2 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra AlgebraicClosureCarrier k] μ, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → (∀ O, 0 < μ O) → ∀ l > 0, freeAlgebraLePow D μ z l 0 ≠ ⊥ → ValuationSubringRelativeInequality D μ (card σ + 1) z
def IsAlgClosedMvPolynomialCondition : Prop := affineHeightIdeal fun s a => FrameElimCondition_2 fun k K σ _ _ _ _ _ z D => ∀ μ, ∀ l > 2, ∀ u ≠ (0 : K), card σ ≤ s → subalgebraInProof_8 D μ l (fun O => (ht z O)⁻¹) u → ValuationSubringRelativeInequality D μ s z →
  (∀ j > 0, (freeAlgebraLePow D μ z (l * j) 0).FG ∧ finrank k (freeAlgebraLePow D μ z (l * j) 0) ≤ (s * j) ^ card σ) → ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → u ∈ O
def IntermediateFieldAdjoinCondition_20 : Prop := ValuationSubringIsTranscendenc fun k K N σ _ _ _ _ _ _ _ _ z D => NumberFieldHeightOneSpectrum k N → ∀ (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : N →ₐ[k] L), LeadInlCarrier F j →
  ∀ K' : IntermediateField F L, K' = adjoin F (range (j ∘ algebraMap K N)) → IsGalois K' L ∧ (∀ m, MulNeZeroMapMulCondition F K' L m ↔ MulNeZeroMapMulCondition k K N m) ∧ ∀ D' : σ → Derivation F L L, subringInProof_4 (j ∘ algebraMap K N ∘ z) D' → ∀ m,
    (subringInProof_35 K' D' m).map K'.val.toLinearMap = Submodule.span F (j ∘ algebraMap K N '' subringInProof_35 K D m) ∧ (AdjoinDerivationCondition F (subringInProof_35 K' D' m : Set K') ↔ AdjoinDerivationCondition k (subringInProof_35 K D m : Set K))
def NumberFieldSubalgebraCondition_3 : Prop := affineHeightIdeal fun s B => SubmoduleCharZeroCondition fun k K N _ _ _ _ _ _ => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k N → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D, ∀ l > 0, ∀ u ≠ (0 : K), 0 < n →
  subringInProof_4 (k := k) (algebraMap K N ∘ z ∘ Fin.succ) D → z 0 ≠ 0 → adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) →
    TwoFamGenSymData D l (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N u) → (∀ b > 0, finrank k (subringInProof_35 K D (l * b)) ≤ (s * b) ^ n) → l ≤ B
def SubringSubCondition : Prop := affineHeightIdeal fun n m => 0 < m ∧ TrdegGeneralTypeCondition True n m
def IntermediateFieldIsGaloisCondition : Prop := SubmoduleCharZeroCondition fun k K N _ _ _ _ _ _ => ∀ [Algebra AlgebraicClosureCarrier k] [Algebra AlgebraicClosureCarrier N] [IsScalarTower AlgebraicClosureCarrier k N], IntermediateFieldCharZeroCondition k N → NumberFieldHeightOneSpectrum k N → ∃ (k₁ : IntermediateField AlgebraicClosureCarrier k) (N₁ : IntermediateField k₁ N)
  (K₁ : IntermediateField k₁ N₁), IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k₁ ∧ IntermediateFieldCharZeroCondition k₁ N₁ ∧ NumberFieldHeightOneSpectrum k₁ N₁ ∧ LeadInlCarrier k N₁.val ∧ IsGalois K₁ N₁ ∧ (adjoin k (range (N₁.val ∘ algebraMap K₁ N₁)) : Set N) = range (algebraMap K N)
def submoduleSize : Prop := SubringSubCondition → AddSubmonoidEuclideanSpaceCondition
def subalgebraExpSym : Prop := UniformBounds.IdealMvPolynomialBaseDenData → AddSubmonoidEuclideanSpaceCondition → SubfieldCountableCondition_4
end UniformPoints.P
