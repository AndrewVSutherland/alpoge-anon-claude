module
public import P.DiophantineApplications.AbcStatementSettings.IsSquareCondition
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module AbcStatement IsAlgClosedValuationPrimesCondition

namespace ContinuousOnIccCondition

section FieldOfModuli

variable {F : Type} [Field F] [NumberField F]

def ValuationCondition_11 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v, v ∉ S → v.valuation F x = 1

def charZeroAlgebraicClosure (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def valuationCondition_76 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) :
    Set (Fin n → F) :=
  {x | (∀ i, ValuationCondition_11 S (x i)) ∧ ∑ i, a i * x i = 1 ∧ IsSquareCondition_3 fun i => a i * x i}

open scoped Classical in
def primesInProof_7 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (t : Fin n → F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.filter fun v => ∃ i, v.valuation F (t i) ≠ 1

def heightOneSpectrumValuation_6 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S ∧ ∃ i, v.valuation F (a i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def valuationCondition_35 {n : ℕ} (subringMvPolynomial : Finset (HeightOneSpectrum (𝓞 F))) (V κ : ℝ) :
    Set (Fin n → F) :=
  {t | (∀ i, ValuationCondition_11 subringMvPolynomial (t i)) ∧ ∑ i, t i = 1 ∧ V ≤ logHeightCons_3 t ∧ logHeightCons_3 t ≤ κ * V}

end FieldOfModuli

def GaussianIntCondition {K : Type} [Field K] {n : ℕ} (T : Set (Fin n → K)) (B : ℕ) : Prop :=
  ∃ γ : Fin B → Fin n → K, (∀ j, γ j ≠ 0) ∧ ∀ t ∈ T, ∃ j, ∑ i, γ j i * t i = 0

def gaussianInt_4 (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter fun z => z.norm = m

def GaussianIntCondition_3 {ι R : Type} [AddCommMonoid R] (x : ι → R) (b : Finset ι) : Prop :=
  b.Nonempty ∧ ∑ i ∈ b, x i = 0 ∧ ∀ c ⊂ b, c.Nonempty → ∑ i ∈ c, x i ≠ 0

def EquivPermCondition_13 {R : Type} [AddCommGroup R] {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ ∀ i, x (σ i) = -x i

open scoped Classical in
def gaussianInt (l m : ℕ) : Finset (Fin (2 * l) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussianInt_4 m).filter fun x => ∑ j, x j = 0 ∧ ¬ EquivPermCondition_13 x

def primeFactorsFilter_4 (m : ℕ) : ℕ := (m.primeFactors.filter fun p => p % 4 = 1).card

open scoped Classical in
def gaussianInt_2 (k m : ℕ) (z : GaussianInt) : Finset (Fin (k + 1) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussianInt_4 m).filter fun x => x 0 = z ∧ GaussianIntCondition_3 x .univ

open scoped Classical in
def gaussianInt_3 {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ) :
    Finset (Fin r → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussianInt_4 m).filter fun x => ∀ b ∈ P.parts, GaussianIntCondition_3 x b

def HeightOneSpectrumValuationCondition_4 (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ) : Prop :=
  ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (valuationCondition_76 S a).Finite ∧ ((valuationCondition_76 S a).ncard : ℝ) ≤ C * (1 + η) ^ S.card

end ContinuousOnIccCondition

open ContinuousOnIccCondition

def NumberFieldCondition_53 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∀ η > (0 : ℝ), ∃ C : ℝ, HeightOneSpectrumValuationCondition_4 F n η C

def GaussianIntCardCondition : Prop :=
  ∀ (l : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ m : ℕ,
    ((gaussianInt l m).card : ℝ) ≤ C * ((gaussianInt_4 m).card : ℝ) ^ ((l : ℝ) - 2 + e)

def PairConditionCondition_19 : Prop := PairCondition_2 → NumberFieldCondition_53

def PairConditionCondition_23 : Prop := PairCondition_2 → GaussianIntCardCondition

namespace ContinuousOnIccCondition

def NumberFieldHeightOneSpectrum_96 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (κ : ℝ), ∃ B : ℕ,
    ∀ (V : ℝ) (subringMvPolynomial : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ V → charZeroAlgebraicClosure subringMvPolynomial ≤ κ * V →
      GaussianIntCondition (valuationCondition_35 (n := n) subringMvPolynomial V κ) B

def PairConditionCondition_35 : Prop := PairCondition_2 → NumberFieldHeightOneSpectrum_96

def LabCardCondition : Prop :=
  ∀ β > (0 : ℝ), ∀ (ι α : Type) (S : Finset ι) (ω : ι → ℝ), (∀ i ∈ S, 0 < ω i) →
    ∀ T : α → Finset ι, (∀ x, T x ⊆ S) →
      ∃ (m : ℕ) (lab : α → Fin m) (V : Fin m → ℝ) (U : Fin m → Finset ι),
        m ≤ 1 + S.card ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * S.card⌋₊ + 1), S.card.choose j ∧
        ∀ j, 0 ≤ V j ∧ ∑ i ∈ U j, ω i ≤ (2 + 1 / β) * V j ∧
          ∀ x, lab x = j → V j ≤ ∑ i ∈ T x, ω i ∧ T x ⊆ U j

def RangeCondition_20 : Prop :=
  ∀ η > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, ∀ s : ℕ,
    ((1 + s ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * s⌋₊ + 1), s.choose j : ℕ) : ℝ) ≤ C * (1 + η) ^ s

def NumberFieldCondition_62 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    heightOneSpectrumValuation_7 t ≤ 2 * n * logHeightCons_3 t

def NumberFieldHeightOneSpectrum_131 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a x : Fin n → F)
    (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ i, a i ≠ 0) → (∀ i, ValuationCondition_11 S (x i)) →
      heightOneSpectrumValuation_7 (fun i => a i * x i) =
        heightOneSpectrumValuation_6 S a + charZeroAlgebraicClosure (primesInProof_7 S fun i => a i * x i)

def NumberFieldCondition_54 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | logHeightCons_3 t ≤ H}.Finite

def NumberFieldHeightOneSpectrum_111 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n → ∀ β > (0 : ℝ), ∃ B : ℕ,
    ∀ (a : Fin n → F) (S U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℝ), 0 ≤ V →
      charZeroAlgebraicClosure U ≤ (2 + 1 / β) * V →
      GaussianIntCondition {x | x ∈ valuationCondition_76 S a ∧
        V ≤ charZeroAlgebraicClosure (primesInProof_7 S fun i => a i * x i) ∧
        primesInProof_7 S (fun i => a i * x i) ⊆ U} B

def GaussianIntCondition_4 : Prop :=
  IsSquareCondition_2 → NumberFieldHeightOneSpectrum_96 → NumberFieldCondition_62 → NumberFieldHeightOneSpectrum_131 → NumberFieldCondition_54 → NumberFieldHeightOneSpectrum_111

def NumberFieldHeightOneSpectrum_115 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ), 0 < η →
    (∀ k < n, HeightOneSpectrumValuationCondition_4 F k η C) →
    ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))) (γ : Fin n → F), γ ≠ 0 →
      {x | x ∈ valuationCondition_76 S a ∧ ∑ i, γ i * x i = 0}.Finite ∧
        (({x | x ∈ valuationCondition_76 S a ∧ ∑ i, γ i * x i = 0}.ncard : ℕ) : ℝ) ≤
          2 ^ n * n * C ^ 2 * (1 + η) ^ (2 * S.card)

def RangeConditionCondition_9 : Prop :=
  NumberFieldHeightOneSpectrum_111 → LabCardCondition → RangeCondition_20 → NumberFieldHeightOneSpectrum_115 → NumberFieldCondition_53

def FinpartitionUnivCondition_2 : Prop :=
  ∀ (R : Type) [AddCommGroup R] (r : ℕ) (x : Fin r → R), ∑ i, x i = 0 →
    ∃ P : Finpartition (Finset.univ : Finset (Fin r)), ∀ b ∈ P.parts, GaussianIntCondition_3 x b

def GaussianIntNormCondition_2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (ι : Type) (b : Finset ι) (x : ι → GaussianInt),
    (∀ i ∈ b, (x i).norm = m) → Odd b.card → ∑ i ∈ b, x i ≠ 0

def GaussianIntNormCondition : Prop :=
  ∀ (m : ℕ) (ι : Type) (b : Finset ι) (x : ι → GaussianInt), (∀ i ∈ b, (x i).norm = m) →
    b.card = 4 → ¬ GaussianIntCondition_3 x b

def GaussianIntCardCondition_2 : Prop :=
  ∀ m : ℕ, 0 < m → (gaussianInt_4 m).Nonempty → 2 ^ primeFactorsFilter_4 m ≤ (gaussianInt_4 m).card

def NumberFieldGaussianIntCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : GaussianInt →+* K) (m : ℕ), 0 < m →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ finrank ℚ K * primeFactorsFilter_4 m ∧
      ∀ z ∈ gaussianInt_4 m, ∀ w ∈ gaussianInt_4 m, ValuationCondition_11 S (φ z / φ w)

def GaussianIntGaussianIntCondition : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ (m : ℕ) (z : GaussianInt),
    ((gaussianInt_2 k m z).card : ℝ) ≤ C * ((gaussianInt_4 m).card : ℝ) ^ e

def GaussianIntCondition_2 : Prop := NumberFieldCondition_53 → GaussianIntCardCondition_2 → NumberFieldGaussianIntCondition → GaussianIntGaussianIntCondition

def FinpartitionUnivCondition : Prop :=
  ∀ (r : ℕ) (e : ℝ), 0 < r → 0 < e → ∃ C : ℝ,
    ∀ (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ),
      ((gaussianInt_3 P m).card : ℝ) ≤ C * ((gaussianInt_4 m).card : ℝ) ^ ((P.parts.card : ℝ) + e)

def GaussianIntCondition_5 : Prop := GaussianIntGaussianIntCondition → FinpartitionUnivCondition

def GaussianIntCondition_6 : Prop :=
  FinpartitionUnivCondition_2 → GaussianIntNormCondition_2 → GaussianIntNormCondition → FinpartitionUnivCondition →
    GaussianIntCardCondition

end ContinuousOnIccCondition

end Corollaries
