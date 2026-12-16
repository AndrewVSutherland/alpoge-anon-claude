import P.MilnorWoodMethod.HurwitzSystems.UnivConditionClosedCondition
import P.MilnorWoodMethod.HurwitzSystems.TopologicalSpaceIsPreconnected
import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.MarkedCurves
open Order TranspositionSystems RootMonodromy Complex

variable {k d n : ℕ}

def valuationLtOne_7 (D : ℕ) (u : TopologicalSpaceCarrier k d n) (i : Fin D) : ℂ := (orderEqLeadingCoeff u.1.2 * ∏ i, (X - C (u.2 i).1)).coeff i

abbrev AtTopMeasureCondition (k d n : ℕ) : Type := {u : TopologicalSpaceCarrier k d n // u.ValuationCondition}

def AtTopMeasureCondition.aevalEqAlgebraMap (u : AtTopMeasureCondition k d n) : RootMonodromy.ValuationCondition k d := ⟨u.1.1, u.2.1⟩

def TendstoCondition (S : Frame k d) (u : ComputableIrreducibleCondition k d) (z : ℂ × ℂ) (v : Fin k) : Prop :=
  Tendsto (fun b => S.Y v (u, b, z.1.im)) (𝓝[>] z.1.re) (𝓝 z.2)

def AnalyticOnNhdUnivCondition_4 : Prop := ∀ k d n D : ℕ, 0 < k → D = d + n → AnalyticOnNhd ℂ (valuationLtOne_7 D : TopologicalSpaceCarrier k d n → _) univ ∧
  ∀ u : TopologicalSpaceCarrier k d n, orderEqLeadingCoeff (valuationLtOne_7 D u) = orderEqLeadingCoeff u.1.2 * ∏ i, (X - C (u.2 i).1) ∧ (u.ValuationCondition → (orderEqLeadingCoeff (valuationLtOne_7 D u)).Separable) ∧
    ∀ (κ : ℂ) (y : Fin D → ℂ), orderEqLeadingCoeff (valuationLtOne_7 D u) = ∏ i, (X - C (y i)) →
      orderEqLeadingCoeff (valuationLtOne_7 D (u.evalIff κ)) = ∏ i, (X - C (κ ^ k * y i))

def AnalyticOnNhdEvalIffCondition : Prop := ∀ k d n : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × TopologicalSpaceCarrier k d n => w.2.evalIff w.1) univ ∧
  ∀ (u : TopologicalSpaceCarrier k d n) (κ : ℂ), u.evalIff 1 = u ∧ (∀ κ', u.evalIff (κ' * κ) = (u.evalIff κ).evalIff κ') ∧
    (κ ≠ 0 → ((u.evalIff κ).SubMatrixLowRelEqCases ↔ u.SubMatrixLowRelEqCases) ∧ ((u.evalIff κ).ValuationCondition ↔ u.ValuationCondition) ∧ ((u.evalIff κ).CharZeroIntermediateFieldCondition ↔ u.CharZeroIntermediateFieldCondition)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → TopologicalSpaceCarrier k d n, TopologicalSpaceCarrier.TopologicalSpaceCondition (fun s => (v s).evalIff κ) → TopologicalSpaceCarrier.TopologicalSpaceCondition v)

def FrameUnivCondition : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : ComputableIrreducibleCondition k d), 0 < k → ∀ z ∈ u.aevalEqAlgebraMap univ,
  (∃! v, TendstoCondition S u z v) ∧ ∀ v, TendstoCondition S u z v → ∀ᶠ b in 𝓝[>] z.1.re, ∀ᶠ w in 𝓝 (u, z), w.2 ∈ w.1.aevalEqAlgebraMap univ →
    ∀ v', TendstoCondition S w.1 w.2 v' → ∀ᶠ b' in 𝓝[>] w.2.1.re, IntegralIdentityLogCondition w.1 b' b w.2.1.im ∧ S.M w.1 b' b w.2.1.im v' = v

structure AllAllEqColData (k d n : ℕ) extends SchemeBranchSmoothCurveIntegralData k (d + 2) where
  R' : LamCountableCondition (d + n + 2)
  all : AtTopMeasureCondition k (d + 2) n → SubmoduleColIdentityCondition (d + n + 2)
  all_eq : ∀ u, (all u).1 = valuationLtOne_7 _ u.1
  j : AtTopMeasureCondition k (d + 2) n → Fin (d + 2) ↪o Fin (d + n + 2)
  m : AtTopMeasureCondition k (d + 2) n → Fin n → Fin (d + n + 2)
  ε' : AtTopMeasureCondition k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k)
  branch : ∀ u i, R'.y (all u) (j u i) = R.y u.aevalEqAlgebraMap.aevalIdentity_17 i
  point : ∀ u i, R'.y (all u) (m u i) = (u.1.2 i).1 ∧ ∃ v, TendstoCondition S u.1.1 (u.1.2 i) v ∧ ε' u (m u i) = s(v, v)
  cover : ∀ u p, p ∉ range (j u) ↔ p ∈ range (m u)
  extend : ∀ u, StrictDerivationCondition (j u) (ε u.aevalEqAlgebraMap) (ε' u)

def ArithmeticGeneratorsCondition_33 : Prop := ∀ k d n : ℕ, 0 < k → k ≤ d + 2 → Nonempty (AllAllEqColData k d n)

open Classical in
def ContinuousAllCondition : Prop := ∀ (k d n : ℕ) (Q : AllAllEqColData k d n), Continuous Q.all ∧ ∀ u, UnivCondition_3 (Q.ε' u) ∧
  (∀ v, ¬ClosedImpl (Q.ε u.aevalEqAlgebraMap) .univ v ∧ ¬ClosedImpl (Q.ε' u) .univ v) ∧ ∀ a b h v, IntegralIdentityLogCondition u.1.1 a b h → Q.S.M u.1.1 a b h v =
    subalgebraMatrixInl (Q.ε' u) v (cardLeAdd {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})

def NullConditionAllCondition : Prop := ∀ (k d n : ℕ) (Q : AllAllEqColData k d n),
  (∀ u, ∀ᶠ u' in 𝓝 u, NullCondition (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u')) ∧ ∀ (x : ℝ → AtTopMeasureCondition k (d + 2) n) φ,
    Continuous x → OpensDifferentiableAtToMulData Q.R'.K (Q.all ∘ x) φ → NullCondition φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi)))

def AllAllEqColData.ProdCoeSortCondition_2 (Q : AllAllEqColData k d n) (A : TowerConstantsImpl (AtTopMeasureCondition k (d + 2) n)) (Ω : Set (AtTopMeasureCondition k (d + 2) n)) (v : Fin k) : Prop :=
  IsClopen Ω ∧ ∀ (x : ℝ → AtTopMeasureCondition k (d + 2) n) φ g, Continuous x → x 0 ∈ Ω → OpensDifferentiableAtToMulData Q.R'.K (Q.all ∘ x) φ → ContinuousCondition A x g →
    (g = 1 ↔ ArithmeticAbelianHeightsCondition_2 φ (Q.ε' (x 0))) ∧ ∀ w (l : ℤ), subalgebraMvPolynomial (Q.ε' (x 0)) .univ v w →
      φ w = (cardLeAdd .univ ^ (k * l))⁻¹ * w * cardLeAdd .univ ^ (k * l) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - l

def ArithmeticGeneratorsCondition_24 : Prop := ∀ (k d n : ℕ) (Q : AllAllEqColData k d n) u v, ∃ A Ω, u ∈ Ω ∧ Q.ProdCoeSortCondition_2 A Ω v

def ArithmeticGeneratorsCondition (u : TopologicalSpaceCarrier k d n) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := SubalgebraEndTopIntIdemData u.1 L a β ∧ ∀ i, ∃ t < L, (u.2 i).1 = β t

def EvalIffExpCondition_2 : Prop := ∀ (k d n : ℕ) (u : TopologicalSpaceCarrier k d n), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  ArithmeticGeneratorsCondition (u.evalIff (exp (η * I))) L a β

def MonotoneColCondition (y : Fin d → ℂ) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (y i).re ∈ Ioo (a (col i)) (a (col i + 1))

def ColStrictMonoCondition : Prop := ∀ (d : ℕ) (R : LamCountableCondition d) (x : ℝ → SubmoduleColIdentityCondition d) L (a : ℕ → ℝ) col φ, StrictMono a → Continuous x →
  (∀ θ, ∃ col', MonotoneColCondition (R.y (x θ)) L a col') → MonotoneColCondition (R.y (x 0)) L a col → OpensDifferentiableAtToMulData R.K x φ → ∀ t,
    φ (cardLeAdd {i | col i ≤ t}) = cardLeAdd {i | col i ≤ t} ∧ φ (cardLeAdd {i | col i = t}) = cardLeAdd {i | col i = t}

def CondSuccCondition (P : ∀ {k d n : ℕ}, AllAllEqColData k d n → TopologicalSpaceCarrier k (d + 2) n → ℕ → (ℕ → ℝ) → (ℕ → ℂ) → AtTopMeasureCondition k (d + 2) n → Prop) :
    Prop := ∀ (k d n : ℕ) (Q : AllAllEqColData k d n) u₀ L a β, ArithmeticGeneratorsCondition u₀ L a β → ∃ O ∈ 𝓝 u₀, ∀ u, u.1 ∈ O → P Q u₀ L a β u

def ColAllCondition : Prop := CondSuccCondition fun Q u₀ L a β u => (∃ col, MonotoneColCondition (Q.R'.y (Q.all u)) L a col) ∧
  ∀ col, MonotoneColCondition (Q.R'.y (Q.all u)) L a col → LawsCondition Q.R u.aevalEqAlgebraMap L a (col ∘ Q.j u) ∧
    (∀ i, β (col (Q.m u i)) = (u₀.2 i).1) ∧
    ∀ t < L, (u₀.1.InlLeadCondition (β t) ↔ ∀ v, ClosedImpl (Q.ε u.aevalEqAlgebraMap) {i | col (Q.j u i) = t} v)

def ColAllCondition_3 : Prop := CondSuccCondition fun Q u₀ L a _ u => ∀ col t i i', MonotoneColCondition (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t →
  col (Q.m u i') = t → ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ intermediateFieldGt {p | col p = t}, subalgebraMatrixInl (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
    u₀.2 i = u₀.2 i'

def SeparableCondition_5 : Prop := CondSuccCondition fun Q u₀ _ _ _ u => ∀ i i', (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
  Q.ε' u (Q.m u i) = Q.ε' u (Q.m u i')

def ColAllCondition_2 : Prop := CondSuccCondition fun Q u₀ L a _ u => ∀ col, MonotoneColCondition (Q.R'.y (Q.all u)) L a col →
  (u₀.SubMatrixLowRelEqCases → ∀ p v, ClosedImpl (Q.ε' u) (elimEqMatrix col p) v) ∧ (u₀.CharZeroIntermediateFieldCondition → (∀ p v, ClosedImpl (Q.ε' u) (elimEqMatrix col p) v) → u₀.SubMatrixLowRelEqCases)

def ContinuousAtColCondition : Prop := ∀ (k d n : ℕ) (Q : AllAllEqColData k d n) (u : ℂ → TopologicalSpaceCarrier k (d + 2) n) L a β v, ContinuousAt u 0 →
  ArithmeticGeneratorsCondition (u 0) L a β → ¬TopologicalSpaceCarrier.TopologicalSpaceCondition u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w col, w.1 = u s → MonotoneColCondition (Q.R'.y (Q.all w)) L a col →
    ∃ l t : ℕ, subalgebraMvPolynomial (Q.ε' w) .univ v (cardLeAdd .univ ^ l * cardLeAdd {p | col p ≤ t})

def ArithmeticGeneratorsCondition_38 (P : ∀ {k d n : ℕ}, TowerConstantsImpl (AtTopMeasureCondition k d n) → Set (AtTopMeasureCondition k d n) → Prop) : Prop :=
  ∀ (k d n : ℕ) (Q : AllAllEqColData k d n) A Ω v, Q.ProdCoeSortCondition_2 A Ω v → P A Ω

def ContinuousConditionCondition_2 : Prop := ArithmeticGeneratorsCondition_38 fun {k d n} A Ω => ∀ u₀ : TopologicalSpaceCarrier k d n, u₀.SubMatrixLowRelEqCases → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → ContinuousCondition A x g → g = 1

def ContinuousValuationCondition_2 : Prop := ArithmeticGeneratorsCondition_38 fun {k d n} A Ω => ∀ (H : ℝ × ℂ → TopologicalSpaceCarrier k d n) x x' g, Continuous H →
  (∀ w, (H w).SubMatrixLowRelEqCases) → (∀ l, H (2 * Real.pi, l) = H (0, l)) →
  (∀ θ, {l | ¬(H (θ, l)).ValuationCondition}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) → x 0 ∈ Ω → ContinuousCondition A x g →
    x' 0 ∈ Ω ∧ ContinuousCondition A x' g

def AnalyticAtCircleMapCondition : Prop := ArithmeticGeneratorsCondition_38 fun {k d n} A Ω => ∀ (u : ℂ → TopologicalSpaceCarrier k d n) (e : ℤ), AnalyticAt ℂ u 0 →
  ¬TopologicalSpaceCarrier.TopologicalSpaceCondition u → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = (u (circleMap 0 r θ)).evalIff (circleMap 0 r θ ^ e)) → ContinuousCondition A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def AnalyticAtValuationCondition_2 : Prop := ArithmeticGeneratorsCondition_38 fun {k d n} A Ω => ∀ u : ℂ → TopologicalSpaceCarrier k d n, AnalyticAt ℂ u 0 → (u 0).CharZeroIntermediateFieldCondition →
  ¬(u 0).SubMatrixLowRelEqCases → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).ValuationCondition) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = u (circleMap 0 r θ)) → ContinuousCondition A x g → g ≠ 1

def ContinuousAtCondition_2 : Prop := ArithmeticGeneratorsCondition_38 fun {k d n} A Ω => ∀ (y : ℂ → AtTopMeasureCondition k d n) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → TopologicalSpaceCarrier.IdealMvPolynomialCutMoveData (fun s => (y s).1) N e u →
    A.MonoFamIsClosedIInterData y (A.TowerConstantsCondition_2 (-(e / N))) ∧ A.MonoFamIsClosedIInterData y fun g => g = 1 ↔ e = 0 ∧ (u 0).SubMatrixLowRelEqCases

end Arithmetic.MilnorWood.MarkedCurves
