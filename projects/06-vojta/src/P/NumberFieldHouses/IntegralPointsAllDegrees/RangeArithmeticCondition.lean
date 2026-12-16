import P.NumberFieldHouses.EffectiveCurveHeights.AllDegreesFormRange
import P.NumberFieldHouses.PlaneModels.OverModel
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldFinrank

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Polynomial Module ArithmeticProofFramework Arithmetic.D modularFormCard
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def abcStatementLam {F : Type} [Field F] [NumberField F] (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : ℝ :=
  supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam

def NumberFieldSubringCondition_7 (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → AbcStatement.ht t ≤ B * abcStatementLam G α β lam + sizeMvPolynomial B F

def ArithmeticAllDegreesFormCondition_66 (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, NumberFieldSubringCondition_7 a N (B a N)

def NumberFieldPlaneModelCondition (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ B δ * H + sizeMvPolynomial (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure FormSizeCoeffLamData : Prop where
  nonneg : 0 ≤ Λ
  form : MvPolynomialMonicMonicWittVectorData a N G
  size : ∀ i m, varLocalHeight ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 G) (derivative (subringInProof_40 G))) ≠ 0
structure LamMvPolynomialDataLamData (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends FormSizeCoeffLamData a N Λ G where
  data : DataImpl a N (subringInProof_40 G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : varLocalHeight α ≤ Λ ∧ varLocalHeight β ≤ Λ ∧ ∀ m, varLocalHeight (lam.coeff m) ≤ Λ
structure NumberFieldDenMvPolynomialCofData (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (matrixZMod G m₀ i).totalDegree ≤ primeWittVector_2 a N ∧ (∀ m, varLocalHeight ((matrixZMod G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (matrixZMod G m₀ i) = 0
  castNonnegDivNonneg : varLocalHeight m₀ ≤ Λ
  size : ∀ l, varLocalHeight (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ normFinrank (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (finrankBound (subringInProof_40 G) (derivative (subringInProof_40 G))) ≠ 0
end Integral

def NumberFieldSubringCondition_5 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) (Λ : ℝ), DataImpl a N G α β lam →
    Λ = c a N * (abcStatementLam G α β lam + cfInProof_2 F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcStatement.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (mvPolynomialInProof_1020 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      LamMvPolynomialDataLamData a N Λ G' α' β' mvPolynomialInProof_1020 ∧
      MvPolynomial.eval ![1, t'] (finrankBound (subringInProof_40 G') (derivative (subringInProof_40 G'))) ≠ 0 ∧
      (subringInProof_40 G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ AbcStatement.ht t ≤ AbcStatement.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def NumberFieldMvPolynomialCondition (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    FormSizeCoeffLamData a N Λ G → MvPolynomial.eval ![1, t] (finrankBound (subringInProof_40 G) (derivative (subringInProof_40 G))) ≠ 0 →
    (subringInProof_40 G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, NumberFieldDenMvPolynomialCofData a N (c a N * (Λ + cfInProof_2 F)) G (AbcStatement.ht t) m₀ z

def NumberFieldMatrixCondition_37 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, varLocalHeight (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ varLocalHeight E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def NumberFieldMvPolynomialCondition_138 (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (subringInProof_4 (PrimeFieldClosure p))[X] → PrimeFieldClosure p → PrimeFieldClosure p → subringInProof_4 (PrimeFieldClosure p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), LamMvPolynomialDataLamData a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ varLocalHeight E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ E) → primeWittVector_2 a N < p →
      Q a N p (subringSubfield σ G) (isReducedIdeal (σ α)) (isReducedIdeal (σ β)) (lam.map (isReducedIdeal.comp σ))

def IrreducibleLamCondition (c : ℕ → ℕ → ℕ) : Prop := NumberFieldMvPolynomialCondition_138 c fun _ _ _ _ G _ _ _ => Irreducible G
def LamFinrankBoundCondition (c : ℕ → ℕ → ℕ) : Prop := NumberFieldMvPolynomialCondition_138 c fun a N _ _ G α β lam =>
  ∀ h, h ∣ finrankBound G (derivative G) → h ∣ finrankBound G (mvPolynomialLam G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def LamCondition_13 (c : ℕ → ℕ → ℕ) : Prop := NumberFieldMvPolynomialCondition_138 c fun a N _ _ G α β lam => SubringLamFormWittVectorData a N G α β lam

def NumberFieldMvPolynomialCondition_68 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), FormSizeCoeffLamData a N Λ G → NumberFieldDenMvPolynomialCofData a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ varLocalHeight E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ E) → MvPolynomialMonicMonicWittVectorData a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (finrankBound (subringSubfield σ G) (derivative (subringSubfield σ G))) ≠ 0 ∧
        MvPolynomial.eval ![isReducedIdeal (σ (z 0)), isReducedIdeal (σ (z 2))] (finrankBound (subringSubfield σ G) (derivative (subringSubfield σ G))) ≠ 0 ∧
        isReducedIdeal (σ (z 0)) ≠ 0 ∧ isReducedIdeal (σ m₀) ≠ 0

def NumberFieldPlaneModelCondition_2 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ (M : PlaneModel.ModelInProof K δ ((δ + 2) ^ 16 * (H + cfInProof_2 K))) (Ω : Type) (_ : Field Ω) (_ : Algebra PlaneModel.AlgebraicNumbers Ω)
      (C : PlaneModel.MvPolynomialPolynomialConstBallData Ω) (y : Ω) (g : ℕ), M.FilterCondition i C y ∧ C.PlaceExpCondition ∧ 2 ≤ g ∧ PlaneModel.Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, PlaneModel.valueImpl (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t₀)

def NumberFieldPlaneModelCondition_3 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (subringInProof_4 K)[X]) (α β : K) (lam : subringInProof_4 K), DataImpl (28 * δ ^ 9) N G' α β lam ∧
      abcStatementLam G' α β lam ≤ (δ + 2) ^ 210 * (H + cfInProof_2 K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 210 * (H + cfInProof_2 K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t)
end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open Arithmetic.D
def rangeInProof_3 (cm isAdicCompleteIdeal cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * primeWittVector_2 a N * (cm a N + 1) * (isAdicCompleteIdeal a N + 1) * (cd a N + cp a N + 1) * (B (primeWittVector_2 a N) + 1)
def rangeInProof_9 (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def LamConditionRangeCondition : Prop := ∀ ci cg, IrreducibleLamCondition ci → LamFinrankBoundCondition cg → LamCondition_13 fun a N => ci a N + cg a N
def LamConditionRangeCondition_2 : Prop := ∀ cm isAdicCompleteIdeal cd cp B, NumberFieldLogCondition → NumberFieldSubringCondition_5 cm → NumberFieldMvPolynomialCondition isAdicCompleteIdeal → LamCondition_13 cd →
  NumberFieldMvPolynomialCondition_68 cp → PrimeMvPolynomialCondition_2 → HouseConditionCondition B → ArithmeticAllDegreesFormCondition_66 (rangeInProof_3 cm isAdicCompleteIdeal cd cp B)
def FactorialPlaneModelCondition : Prop := ∀ B, NumberFieldFactorialCondition_2 → ArithmeticAllDegreesFormCondition_66 B →
  ArithmeticCondition_5 fun a N _ => 9 * B a N * (B a N).factorial
def PlaneModelRangeCondition : Prop := NumberFieldPlaneModelCondition_2 → PlaneModel.NumberFieldFinitePlaceCondition_2 → PlaneModel.NumberFieldModelCondition_2 →
  PlaneModel.NumberFieldModelCondition → PlaneModel.AlgebraicNumbersGenusCondition → PlaneModel.NumberFieldAlgebraicNumbersCondition_5 → NumberFieldPlaneModelCondition_3
def RangeArithmeticCondition : Prop := ∀ B, NumberFieldLogCondition → NumberFieldPlaneModelCondition_3 → ArithmeticAllDegreesFormCondition_66 B → NumberFieldPlaneModelCondition (rangeInProof_9 B)
end Arithmetic.AllDegreesForm
