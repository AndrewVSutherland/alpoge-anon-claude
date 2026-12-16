module
public import P.DiophantineApplications.CurveFunctionFields.IsModel

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
open NumberField Module Polynomial IntermediateField AbcStatement Corollaries.Curves

def CharZeroDegreeLeCondition_4 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), IsModel G t y → DegreeLe G n →
    (pointsImpl k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (pointsImpl k K).encard + c) ∧ functionFieldGenus k K ≤ c

def NormedAddCommGroupInnerProduct_3 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ functionFieldGenus k K → ∃ (G : k[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G (n (functionFieldGenus k K))

def toAffinePoint_2 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def NumberFieldFinrankCondition_285 (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∃ C₁ : ℝ, ∀ η > (0 : ℝ), ∃ N : ℕ,
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → IsCurveFunctionField F K → functionFieldGenus F K = g →
    IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe G (n g) → height G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), IsModel (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe G' (n g) ∧
        height G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def NumberFieldFinrankCondition_20 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def ErrMonotoneCondition_3 : Prop := ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Arithmetic.V.PairNumberFieldCondition_2 𝒟 err → toAffinePoint_2 𝒟 err

def ErrMonotoneCondition (n : ℕ → ℕ) : Prop :=
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Arithmetic.V.PairNumberFieldCondition_2 𝒟 err → NumberFieldFinrankCondition_285 n 𝒟 err

def CenterInvariantUnivCondition : Prop := CharZeroDegreeLeCondition_4 → NumberFieldFinrankCondition_20 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (∀ d, toAffinePoint_2 {d} fun C L => C * (1 + L)) → (∀ d, NumberFieldFinrankCondition_285 n {d} fun C L => C * (1 + L)) → NumberFieldGenusCondition_5

def UnivCenterInvariantCondition : Prop := CharZeroDegreeLeCondition_4 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (toAffinePoint_2 Set.univ fun C L => C * (1 + L)) → (NumberFieldFinrankCondition_285 n Set.univ fun C L => C * (1 + L)) → NumberFieldFinrankCondition_67

def ArithmeticCondition_311 : Prop := NumberFieldFinrankCondition_20 → NumberFieldFinrankCondition_67 → NumberFieldGenusCondition_6

def CenterInvariantCondition : Prop := CharZeroDegreeLeCondition_4 → NumberFieldFinrankCondition_20 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (∀ d, toAffinePoint_2 {d} fun C L => L + C) → (∀ d, NumberFieldFinrankCondition_285 n {d} fun C L => L + C) → NumberFieldFinrankCondition_33

def ArithmeticCondition_79 : Prop := CharZeroDegreeLeCondition_4 → NumberFieldFinrankCondition_33 → NumberFieldFinrankCondition_63

end Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
