import P.NumberFieldHouses.CandidateOrderBounds.ComputableRangeCondition
import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.TowerConstants.SizeMax
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

namespace Arithmetic.AllDegreesForm.KeepKeepData
open E Arithmetic.BinaryForms BinaryForms.MonicCondition
def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExponentTheory.maxInProof_5 n * 530) ^ 2
def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
def constantFamilyComparisonConstant_3 (n a k : ℕ) : ℕ := constantFamilyComparisonConstant n (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def towerConstantsMax (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (RationalAbc.towerConstantsSize_2 a a n k) + 1) * RationalAbc.towerConstantsSize_2 a a n k
def towerConstantsMax_2 (n a : ℕ) : ℕ → ℕ := arithmeticAllDegreesForm_9
    (TowerConstantsImpl.arithmeticInProof_16 (towerConstantsMax n (constantFamilyComparisonConstant_3 n)) (3 * a))
def maxMaxCandidateOrder (q t : ℕ) : ℕ := sizeDepthFactorial q (cardMaxCandidateOrder (arithmeticMonicCondition q) q t) + 1
def maxMaxCandidateOrder_2 (q t : ℕ) : ℕ := max (maxCandidateOrder q t ^ 2 + 11) (maxMaxCandidateOrder q t)
def expFactorialFactorial_3 (q t : ℕ) : ℕ := BinaryForms.factorialInProof_48
    (towerConstantsMax_2 (maxMaxCandidateOrder q t) (maxMaxCandidateOrder_2 q t)) q t
def expFactorial (t : ℕ) : ℕ := expFactorialFactorial_3 3 (t + 1)
def expFactorialFactorial_2 (t : ℕ) : ℕ := maxConstantFamily (maxMaxCandidateOrder 3 (t + 1))
def expFactorialFactorial (t : ℕ) : ℕ := 9 * expFactorial t * (expFactorialFactorial_2 t).factorial
end Arithmetic.AllDegreesForm.KeepKeepData

noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open NumberField Module
def existsLogCard (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + cfInProof F)
def NumberFieldAbcStatementCondition_2 (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.ht x ≤ (1 + ε) * AbcStatement.logarithmicRadical x + existsLogCard E C F
def NumberFieldMvPolynomialCondition_15 (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + existsLogCard E C F ≤
        AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ heightOneSpectrumIntValuation_2 q G a b
def NumberFieldCardCondition_4 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → existsLogCard E (B k) F ≤ J → P F ι κ n s k (B k) J
def CardCondition_10 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinDecDepRulesData) (J : ℝ), T.ArithmeticBoundConditionCondition → RulesCondition T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → existsLogCard E (B T.k) F ≤ J → NormFinrankPrimeCondition_3 F T (B T.k) J

theorem logBound_18 (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F ∧
    (∀ C C' : ℕ, C ≤ C' → existsLogCard E C F ≤ existsLogCard E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ existsLogCard E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + cfInProof F) ≤ existsLogCard E C F) ∧
    ∀ C : ℕ, 0 ≤ existsLogCard E C F := by
  have hD : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + cfInProof F) ≤
      existsLogCard E C F := fun C c h => by
    rw [existsLogCard]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold existsLogCard
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold existsLogCard
    positivity

end Arithmetic.AllDegreesForm.KeepKeepData
