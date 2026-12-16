module
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldFormHeightCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ a b : K, formHeight ![a * b] ≤ formHeight ![a] + formHeight ![b]) ∧
    (∀ (a : K) (i : ℤ), a ≠ 0 → formHeight ![a ^ i] = |(i : ℝ)| * formHeight ![a]) ∧
    (∀ a b : K, formHeight ![a + b] ≤ formHeight ![a] + formHeight ![b] + Real.log 2) ∧
    (∀ (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 → formHeight ![x i / x j] ≤ affineHeight x) ∧
    (∀ a : K, a ≠ 0 → (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight ![a])

def CardCondition_42 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (y : Fin k → K), ∑ i, y i = 0 → y ≠ 0 →
    ∃ I : Finset (Fin k), 2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧
      ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def instIsUltrametricDistMatrix {K : Type} [Field K] [NumberField K] (u v : K) : ℝ := logRadical ![1, u, v]

def rangeSup (A : ℕ → ℕ → ℕ → ℕ) (k d : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def NumberFieldFinrankCondition_266 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (k : ℕ) (u v : K), u ≠ 0 → v ≠ 0 → ∀ (e : Fin k → ℤ × ℤ), Function.Injective e →
    ∀ c : Fin k → K, c ≠ 0 → ∑ m, c m * u ^ (e m).1 * v ^ (e m).2 = 0 →
      ∃ m m', m ≠ m' ∧
        formHeight ![u ^ ((e m).1 - (e m').1) * v ^ ((e m).2 - (e m').2)] ≤
          ((k : ℝ) ^ 2 / 2) * instIsUltrametricDistMatrix u v + ((k : ℝ) ^ 3 + 1) * affineHeight c +
            rangeSup A k d * (1 + Real.log |(discr K : ℝ)|)

def ComputableConditionCondition_25 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, ManyTermAbcWith A → NumberFieldFinrankCondition_266 A

end Arithmetic.Roth.Subspace
