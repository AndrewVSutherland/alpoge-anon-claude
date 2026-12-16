import P.EffectiveVojtaInequality.RestrictionOfScalars.AtMostFinrankCondition
import P.EffectiveVojtaInequality.RestrictionOfScalars.CountingFieldsCondition
import Mathlib.Computability.Partrec

section

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.Torsion
open NumberField Module CountingFields

def AtMostFinrankCondition (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m M : ℕ, 0 < m → m ≤ M →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (M : ℝ) ^ (1 / (g + 1 : ℝ)))

def UnramifiedOutsideWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

def DiscriminantMultiplicityWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

def NearlyLinearWith (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

def MalleUpperWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

def NumberFieldFinrankCondition_207 (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l → ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ EvalDistinctExpSymCondition.HeightOneSpectrumAsIdealCondition_2 m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C d l g * (m : ℝ) ^ (1 / (g + 1 : ℝ))

def ClassGroupTorsionWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

def arithmeticVariants_10 (C : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := C d ((d ^ 2 + 1) * (g + 1) - 1)

def rangeInProof_29 (C : ℕ → ℕ → ℕ) (d l g : ℕ) : ℕ := l ^ l * l * ∑ j ∈ Finset.range (l + 1), C (d * j) g

def ComputableCondition_144 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (arithmeticVariants_10 C)

def ComputableRangeCondition_4 : Prop := ∀ C : ℕ → ℕ → ℕ, Computable₂ C →
  Computable fun p : ℕ × ℕ × ℕ => rangeInProof_29 C p.1 p.2.1 p.2.2

end Arithmetic.Variants.ExplicitInequalities.Torsion
