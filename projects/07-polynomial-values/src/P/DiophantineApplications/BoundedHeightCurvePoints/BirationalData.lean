module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
open NumberField Height Real Module Polynomial IntermediateField Arithmetic.V.EffectiveForm Arithmetic.SuperellipticCurves Corollaries.Curves

def CountConditionCondition (P : ℚ[X][X]) (J : ℝ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J ∧ P.evalEval z.1 z.2 = 0

def GenusDegreeLeCondition (Q : ℚ[X][X] → Prop) (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (K : Type) [Field K] [Algebra ℚ K]
  (P : ℚ[X][X]) (x y : K) (T : Finset (ℚ × ℚ)), 0 ≤ J → IsCurveFunctionField ℚ K → 1 ≤ functionFieldGenus ℚ K → IsModel P x y → DegreeLe P n →
    P.IsPrimitive → Q P → CountConditionCondition P J T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

def CorollariesCondition_256 (G : ℕ → ℕ) : Prop := GenusDegreeLeCondition (fun _ => True) G

def InjectiveCardCondition {k : Type} [Field k] (S : k → Prop) (d n : ℕ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℚ), ArithmeticAbelianHeightsCondition_14 S d n A B ∧ ArithmeticAbelianHeightsCondition_14 S d n A' B ∧
    (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z.1 ∉ E →
      B.eval (z.1 : k) ≠ 0 ∧ (A'.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)) ^ 2 =
        ∏ a, (A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k) - e a)

def GenusCondition_7 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (s : K), IsCurveFunctionField ℚ K → ℚ⟮s⟯ = ⊤ → functionFieldGenus ℚ K = 0

def NumberFieldWeierstrassCurveCondition_32 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (n : ℕ) (J : ℝ)
  (T : Finset (ℚ × ℚ)), P.Monic → IsModel P x y → functionFieldGenus ℚ K = 1 → DegreeLe P n → P.evalEval x₀ y₀ = 0 →
    (derivative P).evalEval x₀ y₀ ≠ 0 → CountConditionCondition P J T →
      InjectiveCardCondition (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def TendstoIdealMembershipCondition (G : ℕ → ℕ) : Prop := ∀ (d n : ℕ) (J : ℝ) (T : Finset (ℚ × ℚ)), d ≤ n → 1 ≤ J →
  (∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J) → InjectiveCardCondition (k := AlgebraicClosure ℚ) (fun _ => True) d n T →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), NumberFieldFinrankCondition_76 (G n) (G n * J) F ∧
      InjectiveCardCondition (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def CharZeroMonicCondition : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0}.encard ≤ (16 * n ^ 3 : ℕ)

def NumberFieldMonicCondition (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (ℚ × ℚ)) (F : Type) [Field F]
  [NumberField F], 1 ≤ J → P.Monic → Irreducible P → DegreeLe P n → CountConditionCondition P J T → NumberFieldFinrankCondition_76 n J F →
    InjectiveCardCondition (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure BirationalData : Prop where
  line : CharZeroTranscendentalCondition_3 → GenusCondition_7
  model : MonicEvalEvalCondition → LaurentSeriesMonicCondition → SquarefreeNatDegreeCondition → MonicDegreeLeCondition → GenusCondition_7 → NumberFieldWeierstrassCurveCondition_32
  arithmeticEffectiveForm_3 : ∀ G G', Lift G G' → MvPolynomialCardCondition_15 G → TendstoIdealMembershipCondition G'
  common : CharZeroMonicCondition
  natDegreeLtOfLeOfLt : CharZeroMonicCondition → NumberFieldAevalIdentityCondition → ∀ G G', Lift G G' → NumberFieldLogHeightCondition_10 G → NumberFieldMonicCondition G'
  monic : NumberFieldWeierstrassCurveCondition_32 → CharZeroMonicCondition → ∀ G G', Lift G G' → NumberFieldGenusCondition G → TendstoIdealMembershipCondition G → NumberFieldMonicCondition G →
    GenusDegreeLeCondition Monic G'
  mvPolynomialDvdAeval : ∀ G G', Lift G G' → GenusDegreeLeCondition Monic G → CorollariesCondition_256 G'

theorem BirationalData.valuationSubringInProof_22 (s : BirationalData) (degreeLeGenus : CharZeroTranscendentalCondition_3) (branch : MonicEvalEvalCondition) (rangeMemNonunits : LaurentSeriesMonicCondition)
    (crossProductInProof : SquarefreeNatDegreeCondition) (fraction : MonicDegreeLeCondition) (meet : NumberFieldAevalIdentityCondition) {G : ℕ → ℕ} (h : ValuationCondition G) (zero : MvPolynomialCardCondition_15 G)
    (count : NumberFieldLogHeightCondition_10 G) (high : ChainLiftValidData G NumberFieldGenusCondition) : ChainLiftValidData (jump^[3] G) CorollariesCondition_256 := by
  have up : ∀ i {G'}, (∀ b, jump^[i + 1] G b ≤ G' b) → Lift (jump^[i] G) G' := fun i _ hG => ClosedConditionDimCondition.lift (i := 0)
    ⟨h.valuationConditionEffectiveForm i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump]; exact hG b⟩
  have u₁ := up 0 (h.jumpLeRoot 1 0)
  exact fun _ hG => s.mvPolynomialDvdAeval _ _ (up 2 hG) (s.monic (s.model branch rangeMemNonunits crossProductInProof fraction (s.line degreeLeGenus))
    s.common _ _ (up 1 (h.jumpLeRoot 2 0)) (high _ (h.jumpLeRoot 0 1)) (s.arithmeticEffectiveForm_3 _ _ u₁ zero)
      (s.natDegreeLtOfLeOfLt s.common meet _ _ u₁ count))

end Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
