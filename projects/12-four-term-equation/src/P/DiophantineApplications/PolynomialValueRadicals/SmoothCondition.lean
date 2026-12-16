import P.DiophantineApplications.PolynomialValueRadicals.Frame
import P.DiophantineApplications.TwoAdicOcticApproximation.ChoiceOne

noncomputable section
namespace Arithmetic.LevelSeven.ExplicitInequalitiesImpl
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

def UnivGcdCondition_20 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, IsNondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * tendstoGtCompletion_2 s ^ (2 * boundRangeBound_2 ((e 3 + 3) ^ 3))
def UnivGcdCondition_17 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → IsNondegenerateZeroSum (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * boundRangeBound_2 ((e 3 + 3) ^ 3) + 1)

def CharZeroBoxConditionCondition : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), IsNondegenerateZeroSum u →
  ¬ TwoAdicEighthPowers.BoxCondition_2 fun i => (u i : R)
def UniformlyEncardCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F → PairSpaceCondition D → (∀ i, u i ≠ 0) → u 0 = 1 →
  PlacePrimrecSuccCondition K u (fun _ e => 8 ∣ e) → PlaceImpl K v → (∃ t, primrecSucc (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ functionFieldGenus K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ pointsImpl K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def PolynomialFrameCondition_2 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → CellData Ψ a b d L x y → Squarefree p → p.natDegree = 3 → TranscendentalAevalCondition p t z →
  ¬ LowStepFtopData (natDegreeNeEval c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def FrameElimConditionCondition : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  ElimCondition_2 n Ψ c f → CellData Ψ a b d L x y → FormsNcardCondition Ψ c f x y

def ModelCondition_13 : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → OverBaseConditionCondition → PolynomialFrameCondition → SubmonoidEndBaseConditionCondition_2 → UniformlyEncardCondition →
  BinaryPolynomialNatDegreeCondition → TwoAdicEighthPowers.PadicAlgClCharZeroCondition → FourTermEighthPowers.FrameGenusCondition → FourTermEighthPowers.CharZeroDerivationCondition_12 → TwoAdicEighthPowers.ForAllDataBoxConditionCondition → CharZeroBoxConditionCondition → PolynomialFrameCondition_2
def SmoothCondition : Prop := NumberFieldFinrankCondition_16 → BinaryPolynomialNatDegreeCondition → PolynomialFrameCondition_2 → FrameElimConditionCondition
def SmoothCondition_2 : Prop := ∀ e K G ρ, UnivGcdCondition_2 e K → CastRingHomSeparableCondition_3 ρ → MvPolynomialCardCondition_15 G → ValuationFilterCondition → AnalyticOnNhdSubfieldCondition → SmoothImpl →
  FrameElimConditionCondition → CharZeroIsAlgClosedCondition_9 → ConeConeCondition → RangeBoundTopCondition_2 → DepMatrixCondition → UnivGcdCondition_20 e K G ρ ∧ UnivGcdCondition_17 e K G ρ

end Arithmetic.LevelSeven.ExplicitInequalitiesImpl
