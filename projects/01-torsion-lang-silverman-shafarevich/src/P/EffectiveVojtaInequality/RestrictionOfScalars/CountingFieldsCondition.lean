module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.AtMostFinrankCondition
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace CountingFields.EvalDistinctExpSymCondition
open NumberField Module IsDedekindDomain

open Classical in
def multisetEquiv (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L) (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def ValuationCondition_9 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def HeightOneSpectrumAsIdealCondition_2 {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z = w.valuation K y ^ l

def NumberFieldPrimeCondition_6 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def NumberFieldIsGaloisCondition_35 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, ValuationCondition_9 w σ ∧ multisetEquiv K σ ≠ 0

def NumberFieldIsGaloisCondition_41 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal → ValuationCondition_9 w σ →
    (p : ℤ) ^ multisetEquiv K σ ∣ discr K

def SubfieldsPrimeCondition : Prop := ∀ (K : Subfields) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def NumberFieldAlgebraMapCondition_2 : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z → IntermediateField.adjoin K {θ} = ⊤ →
    HeightOneSpectrumAsIdealCondition_2 m l z → p.Prime → (p : ℤ) ∣ discr M → p ∣ l * m ∨ (p : ℤ) ∣ discr K

def CharZeroFiniteDimensionalCondition_3 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def NumberFieldFinrankCondition_274 : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ HeightOneSpectrumAsIdealCondition_2 m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C * (m : ℝ) ^ ε

def CountingFieldsCondition : Prop := NumberFieldPrimeCondition_6 → AtMostFinrankCondition_3 → AtMostFinrankCondition_4
def CountingFieldsCondition_4 : Prop := AtMostFinrankCondition_4 → AtMostFinrankCondition_6 ∧ AtMostFinrankCondition_2
def CountingFieldsCondition_5 : Prop := NumberFieldIsGaloisCondition_35 → NumberFieldIsGaloisCondition_41 → SubfieldsPrimeCondition
def CountingFieldsCondition_3 : Prop := SubfieldsPrimeCondition → AtMostFinrankCondition_4 → AtMostFinrankCondition_5
def CountingFieldsCondition_6 : Prop := NumberFieldAlgebraMapCondition_2 → CharZeroFiniteDimensionalCondition_3 → AtMostFinrankCondition_4 → NumberFieldFinrankCondition_274
def CountingFieldsCondition_2 : Prop := NumberFieldFinrankCondition_274 → NumberFieldFinrankCondition_170

theorem hyperbolicGtAck (core : AtMostFinrankCondition_3) (dvd : NumberFieldPrimeCondition_6) (atTopAlgebraMap : NumberFieldIsGaloisCondition_35) (le : NumberFieldIsGaloisCondition_41) (root : NumberFieldAlgebraMapCondition_2)
    (roots : CharZeroFiniteDimensionalCondition_3) (formallyUnramifiedLocalization : CountingFieldsCondition) (multiplicity : CountingFieldsCondition_4) (index : CountingFieldsCondition_5)
    (multiplicityInProof : CountingFieldsCondition_3) (classes : CountingFieldsCondition_6) (torsion : CountingFieldsCondition_2) :
    AtMostFinrankCondition_4 ∧ AtMostFinrankCondition_6 ∧ AtMostFinrankCondition_2 ∧ AtMostFinrankCondition_5 ∧ NumberFieldFinrankCondition_170 :=
  have h := formallyUnramifiedLocalization dvd core
  ⟨h, (multiplicity h).1, (multiplicity h).2, multiplicityInProof (index atTopAlgebraMap le) h, torsion (classes root roots h)⟩

end CountingFields.EvalDistinctExpSymCondition
