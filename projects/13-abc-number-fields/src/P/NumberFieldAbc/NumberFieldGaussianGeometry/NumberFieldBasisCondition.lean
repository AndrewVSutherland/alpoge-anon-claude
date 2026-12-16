import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

def logFinrank_6 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def InfinitePlaceDiscrCondition {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def NumberFieldFractionalIdealCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), InfinitePlaceDiscrCondition x ε I ∧ InfinitePlaceDiscrCondition x ε I'

def NormedAddCommGroupInnerProduct_5 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithmeticAllDegreesFormCondition_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def ReprExpCondition {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def NumberFieldBasisCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCondition e

section Laws
variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F]

structure BasisFinrankSubMixedEmbeddingData {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : NumberFieldPrimesPlaceDegData A F) extends NumberFieldBasisFinrankActData_2 (ω := ω) B where
  pow : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  hGrpOverIdentity_5 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.grpOver ℓ S) = A.realize ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (funcGtCardIdentity ω t)

namespace NumberFieldPrimesPlaceDegData
variable (B : NumberFieldPrimesPlaceDegData A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def relGrpOver_4 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.grpOver ℓ (S.map (mvPolynomialFractionRing t))) (B.op ℓ t (B.grpOver ℓ S))
def MatrixCondition_4 (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end NumberFieldPrimesPlaceDegData

structure RelMatrixSubMixedEmbeddingData (B : NumberFieldPrimesPlaceDegData A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  hMulIdentity_2 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.MatrixCondition_4 ℓ n → B.grpOverPrimes ℓ (S.map (mvPolynomialFractionRing t) : B.M.Sub ι) n = B.grpOverPrimes ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.RangeStepCondition y → B.MatrixCondition_4 ℓ ((B.pl ℓ).isUnitIffEval y)

def MatrixSubCondition_2 {d : ArakelovDegree A} {B : NumberFieldPrimesPlaceDegData A F} (dg : NumberFieldDegSubDegData d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.IsStepGenerated S →
    0 ≤ c → (∀ k i, varLocalHeight (t k i) ≤ c) → (∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (mvPolynomialFractionRing t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal ≤ FiniteMassSubmoduleSystem.rank (S.map (mvPolynomialFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEntropy (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def NumberFieldCondition_23 : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (F : Type) [Field F] [NumberField F], PrimesMatrixCondition A →
  ∃ (B : NumberFieldPrimesPlaceDegData A F) (dg : NumberFieldDegSubDegData d B), RelMatrixSubMixedEmbeddingData B ∧ MatrixSubCondition_2 dg

def ClosedConditionSubConditionCondition : Prop := NormedAddCommGroupInnerProduct_11 → NormedAddCommGroupInnerProduct_12 → NormedAddCommGroupInnerProduct_10 → MatrixCastCondition_3 →
  NormedAddCommGroupInnerProduct_5
def NumberFieldBasisCondition_6 : Prop := NumberFieldFractionalIdealCondition_4 → NormedAddCommGroupInnerProduct_5 → NumberFieldBasisCondition_7
def NumberFieldBasisCondition : Prop := ClosedCondition_3 → ClosedSubgroupEquivCondition → NumberFieldBasisCondition_5 fun {A} {𝔽} _ _ {ω} E => E.SubCondition_3 →
  (E.PrimesSubCondition_9 fun _ _ _ => True) → E.PairSubCondition → E.PairSubCondition_2 → E.PrimesMatrixCondition_9 →
  ∃ B : NumberFieldPrimesPlaceDegData A 𝔽, Nonempty (BasisFinrankSubMixedEmbeddingData (ω := ω) B)
def NumberFieldBasisCondition_8 : Prop := ∀ (A : ArithmeticGaussianGeometry) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : NumberFieldPrimesPlaceDegData A F), BasisFinrankSubMixedEmbeddingData (ω := ω) B → RelMatrixSubMixedEmbeddingData B
def NumberFieldBasisCondition_3 : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : NumberFieldPrimesPlaceDegData A F), ReprExpCondition e → BasisFinrankSubMixedEmbeddingData (ω := ω) B → ∃ dg : NumberFieldDegSubDegData d B, MatrixSubCondition_2 dg

theorem frobBasis (finsuppEqAdd : NumberFieldBasisCondition_7) (power : ClosedCondition_3) (act : ClosedSubgroupEquivCondition) (intermediateFieldAlgebraicNumbers : BasisCondition)
    (filterLocal : BasisConditionNumberFieldCondition) (char : NumberFieldNormFinrankCondition_2) (prime : NumberFieldPrimesCondition_2) (uniformMordellCountSharpEqRoot : SubConditionCondition) (equivPerm : ArithmeticAllDegreesFormCondition_48)
    (mulBoundInProof : ArithmeticAllDegreesFormCondition_43) (pderivGt : ArithmeticAllDegreesFormCondition_42) (rw : ArithmeticAllDegreesFormCondition_38) (submoduleInProof_2 : ArithmeticAllDegreesFormCondition_49) (powers : NumberFieldBasisCondition)
    (mixedEmbeddingInProof : NumberFieldBasisCondition_8) (degree : NumberFieldBasisCondition_3) : NumberFieldCondition_23 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := filterLocal intermediateFieldAlgebraicNumbers A.toGaussianGeometry F ω
  have index := mulBoundInProof uniformMordellCountSharpEqRoot (equivPerm char uniformMordellCountSharpEqRoot)
  obtain ⟨B, ⟨parInProof_2⟩⟩ := powers power act A F ω E (uniformMordellCountSharpEqRoot A F ω E) (index A F ω E) (pderivGt prime index A F ω E frob)
    (rw A F ω E) (submoduleInProof_2 prime A F ω E)
  obtain ⟨e, he⟩ := finsuppEqAdd F
  obtain ⟨dg, torsionPoints⟩ := degree A d F ω e B he parInProof_2
  exact ⟨B, dg, mixedEmbeddingInProof A F ω B parInProof_2, torsionPoints⟩

end Arithmetic.AllDegreesForm
