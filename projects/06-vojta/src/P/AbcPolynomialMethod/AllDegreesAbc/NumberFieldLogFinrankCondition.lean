import P.AbcPolynomialMethod.AllDegreesAbc.AllDegrees

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def ArithmeticAllDegreesFormCondition_5 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E) (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def NormedAddCommGroupInnerProduct_8 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d → LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖

def SubmoduleSpanCondition_26 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def NormedAddCommGroupInnerProduct_11 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      SubmoduleSpanCondition_26 b'

def NormedAddCommGroupInnerProduct_12 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ), LinearIndependent ℝ b →
    SubmoduleSpanCondition_26 b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      ArithmeticAllDegreesFormCondition_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def NormedAddCommGroupInnerProduct_10 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    SubmoduleSpanCondition_26 b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def NormedAddCommGroupInnerProduct_17 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def ArithmeticAllDegreesFormCondition_18 {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def MatrixCastCondition_3 : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), ArithmeticAllDegreesFormCondition_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ, ArithmeticAllDegreesFormCondition_18 U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def finrankExp : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)

def expLog : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure BasisFinrankHouseGramSchmidtData (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  normLeHeight : ∀ j, house ((ω j : 𝓞 F) : F) ≤ expLog F * Real.exp (cfInProof F)
  hReprLeExpLog : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ expLog F * house (a : F)
end Field

def NumberFieldFractionalIdealCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F, ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ finrankExp F * N w

def NumberFieldFractionalIdealCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp F * N w ≤ w u ∧ w u ≤ 3 * finrankExp F * N w

def NumberFieldInfinitePlaceCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExp F * w (u : F)

def NumberFieldCondition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, BasisFinrankHouseGramSchmidtData F ω

def phaseInProof {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev CardCarrier_2 (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

structure ComputableMatrixCondition_4 (F : Type) [Field F] [NumberField F] (n K : ℕ) (H : ℝ) where
  r : ℕ
  r_le : (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (finrank ℚ F))
  s : Fin r → 𝓞 F
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp H
  off : ∀ i (w : InfinitePlace F), 2 * (K : ℝ) + 4 ≤ w (s i)
  rel : CardCarrier_2 n r → Finset (Fin r) → ℤ
  relLeLab : ∀ A J, |(rel A J : ℝ)| ≤ Real.exp H
  relEqZero_3 : ∀ A, ∑ J, (rel A J : 𝓞 F) * phaseInProof s ∅ J = 0
  matrixNeZero_11 : (Matrix.of fun I A : CardCarrier_2 n r => ∑ J, (rel A J : 𝓞 F) * phaseInProof s I.1 J).det ≠ 0
  hCIdentity : ∀ (Λ : Type) [Fintype Λ] (z : Λ → 𝓞 F), ∃ (m : 𝓞 F) (c : Λ → Finset (Fin r) → ℤ), m ≠ 0 ∧
    house (m : F) ≤ Real.exp ((Fintype.card Λ + 1) * H) ∧
    ∀ l, m * z l = ∑ J, (c l J : 𝓞 F) * phaseInProof s ∅ J ∧ (z l = 0 → c l = 0) ∧
      ∀ J, |(c l J : ℝ)| ≤ Real.exp ((Fintype.card Λ + 1) * H) * max 1 (house ((z l : 𝓞 F) : F))

def logFinrank_11 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  400 * n ^ 4 * (1 + Real.log (finrank ℚ F)) ^ 3 * (1 + cfInProof F + Real.log (K + 1))

def PairwiseSymmDiffCondition : Prop := ∀ n r d : ℕ, d * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r →
  ∃ v : Fin d → Finset (Fin r), Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card

def PairwiseSymmDiffCondition_2 : Prop := ∀ (n r d : ℕ) (v : Fin d → Finset (Fin r)),
  (Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card) →
  LinearIndependent ℂ fun (x : Fin d × {I : Finset (Fin r) // I.card < n}) (J : Finset (Fin r)) =>
    phaseInProof (fun i => if i ∈ v x.1 then (1 : ℂ) else 0) x.2.1 J

def CardPhaseCondition {F : Type} [Field F] [NumberField F] (n : ℕ) {r : ℕ} (s : Fin r → 𝓞 F) : Prop :=
  ∀ y : {I : Finset (Fin r) // I.card < n} → F, ∃ c : Finset (Fin r) → ℚ,
    ∀ I, ∑ J, (c J : F) * ((phaseInProof s I.1 J : 𝓞 F) : F) = y I

def NumberFieldBasisCondition_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r → ∃ s : Fin r → 𝓞 F, CardPhaseCondition n s ∧
      ∀ i j, |ω.repr (s i) j| ≤ (finrank ℚ F * (r + 1) ^ n : ℕ)

def NumberFieldCondition_61 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (s : Fin r → 𝓞 F) (c : ℤ), CardPhaseCondition n s → CardPhaseCondition n fun i => s i + (c : 𝓞 F)

def NumberFieldLogFinrankCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n → Nonempty (ComputableMatrixCondition_4 F n K (logFinrank_11 F n K))

end Arithmetic.AllDegreesForm
