import P.PointedCurveHeights.CurvesDiscsAndForms.Frame

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy
open Order TranspositionSystems Complex

def ContinuousCondition {B : Type} [TopologicalSpace B] (A : TowerConstantsImpl B) (x : ℝ → B) (g : A.G) : Prop :=
  ∃ γ : ℝ → A.Z, Continuous γ ∧ (∀ θ, A.π (γ θ) = x θ) ∧ γ (2 * Real.pi) = g • γ 0

def TopologicalSpaceTowerConstants : Prop := ∀ (B : Type) [TopologicalSpace B] (A : TowerConstantsImpl B) (g : A.G),
  (∀ x : ℝ → B, Continuous x → (∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ) → γ (2 * Real.pi) = g • γ 0 → ContinuousCondition A x g) ∧
    (Function.Periodic x (2 * Real.pi) → ContinuousCondition A x g → ∀ (ω : ℝ) (n : ℕ), ContinuousCondition A (fun θ => x (ω + n * θ)) (g ^ n))) ∧
  ∀ x : ℝ × ℝ → B, Continuous x → (∀ t, x (2 * Real.pi, t) = x (0, t)) → ContinuousCondition A (fun θ => x (θ, 0)) g →
    ContinuousCondition A (fun θ => x (θ, 1)) g

def TopologicalSpaceTowerConstants_2 : Prop := ∀ (B X : Type) [TopologicalSpace B] [TopologicalSpace X] (A : TowerConstantsImpl B) (y : X → B),
  Continuous y → ∃ A' : TowerConstantsImpl X, ∀ σ, (∀ m, A.MonoFamIsClosedIInterData (y ∘ σ) (A.TowerConstantsCondition_2 m) → A'.MonoFamIsClosedIInterData σ (A'.TowerConstantsCondition_2 m)) ∧
    ∀ p : Prop, (A.MonoFamIsClosedIInterData (y ∘ σ) fun g => g = 1 ↔ p) → A'.MonoFamIsClosedIInterData σ fun g => g = 1 ↔ p

abbrev ValuationCondition (k d : ℕ) : Type := {u : ComputableIrreducibleCondition k d // u.ValuationCondition}

variable {k d : ℕ}

def ValuationCondition.aevalIdentity_17 (u : ValuationCondition k d) : SubmoduleColIdentityCondition d := ⟨u.1.2, u.2.2⟩

open Classical in
def LamCountableCondition.at (R : LamCountableCondition d) (u : ValuationCondition k d) (O : Set ℂ) : Finset (Fin d) := {i | R.y u.aevalIdentity_17 i ∈ O}

def AevalIdentitySeparableCondition (R : LamCountableCondition d) (S : Frame k d) (u : ValuationCondition k d) (ε : Fin d → Sym2 (Fin k)) : Prop := IsDiagUnivCondition ε ∧
  (∀ i, ¬(u.1.F (R.y u.aevalIdentity_17 i)).Separable) ∧ ∀ a b h v, IntegralIdentityLogCondition u.1 a b h →
    S.M u.1 a b h v = subalgebraMatrixInl ε v (cardLeAdd (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))

def FrameValuationConditionCondition : Prop := ∀ (k d : ℕ) (R : LamCountableCondition (d + 2)) (S : Frame k (d + 2)) (u : ValuationCondition k (d + 2)), 0 < k →
  ∃ ε, AevalIdentitySeparableCondition R S u ε

structure SchemeBranchSmoothCurveIntegralData (k d : ℕ) where
  R : LamCountableCondition d
  S : Frame k d
  ε : ValuationCondition k d → Fin d → Sym2 (Fin k)
  edges : ∀ u, AevalIdentitySeparableCondition R S u (ε u)
  pos : 0 < k
  genusImpl : k ≤ d

def NullConditionAevalIdentityCondition : Prop := ∀ (k d : ℕ) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)),
  (∀ u, ∀ᶠ u' in 𝓝 u, NullCondition (Q.R.K u.aevalIdentity_17 u'.aevalIdentity_17) (Q.ε u) (Q.ε u')) ∧ ∀ (x : ℝ → ValuationCondition k (d + 2)) φ,
    Continuous x → OpensDifferentiableAtToMulData Q.R.K (fun θ => (x θ).aevalIdentity_17) φ → NullCondition φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi)))

def SchemeBranchSmoothCurveIntegralData.ProdCoeSortCondition_2 (Q : SchemeBranchSmoothCurveIntegralData k d) (A : TowerConstantsImpl (ValuationCondition k d)) (Ω : Set (ValuationCondition k d)) (v : Fin k) : Prop := IsClopen Ω ∧
  ∀ (x : ℝ → ValuationCondition k d) φ g, Continuous x → x 0 ∈ Ω → OpensDifferentiableAtToMulData Q.R.K (fun θ => (x θ).aevalIdentity_17) φ → ContinuousCondition A x g →
    (g = 1 ↔ ArithmeticAbelianHeightsCondition_2 φ (Q.ε (x 0))) ∧ ∀ w (n : ℤ), subalgebraMvPolynomial (Q.ε (x 0)) .univ v w →
      φ w = (cardLeAdd .univ ^ (k * n))⁻¹ * w * cardLeAdd .univ ^ (k * n) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - n

def ValuationConditionCondition_10 : Prop := ∀ (k d : ℕ) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ValuationCondition k (d + 2)) (v : Fin k),
  ∃ A Ω, u ∈ Ω ∧ Q.ProdCoeSortCondition_2 A Ω v

def SubalgebraEndTopIntIdemData (u : ComputableIrreducibleCondition k d) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := StrictMono a ∧
  (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ T, ¬(u.F T).Separable ∨ (orderEqLeadingCoeff u.2).IsRoot T → ∃ t < L, T = β t

def EvalIffExpCondition : Prop := ∀ (k d : ℕ) (u : ComputableIrreducibleCondition k d), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  SubalgebraEndTopIntIdemData (ComputableIrreducibleCondition.evalIff (exp (η * I)) u) L a β

def LawsCondition (R : LamCountableCondition d) (u : ValuationCondition k d) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (R.y u.aevalIdentity_17 i).re ∈ Ioo (a (col i)) (a (col i + 1))

def ValuationConditionColCondition : Prop := ∀ (k d : ℕ) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u₀ : ComputableIrreducibleCondition k (d + 2)) L a β, SubalgebraEndTopIntIdemData u₀ L a β →
  (∀ T, (∀ t < L, T ≠ β t) → u₀.InlLeadCondition T) ∧ ∃ O ∈ 𝓝 u₀, ∀ u : ValuationCondition k (d + 2), u.1 ∈ O → ∃ col, LawsCondition Q.R u L a col ∧
    ∀ t < L, Finset.card {i | col i = t} = (orderEqLeadingCoeff u₀.2).rootMultiplicity (β t) ∧
      u₀.CardConnectedComponentsCondition (β t) (cardQuotInProof_2 (Q.ε u) {i | col i = t}) ∧ (u₀.InlLeadCondition (β t) ↔ ∀ v, ClosedImpl (Q.ε u) {i | col i = t} v)

def ValuationConditionColCondition_2 : Prop := ∀ (k d : ℕ) (R : LamCountableCondition d) (x : ℝ → ValuationCondition k d) L (a : ℕ → ℝ) col φ, StrictMono a →
  Continuous x → (∀ θ, ∃ col', LawsCondition R (x θ) L a col') → LawsCondition R (x 0) L a col →
  OpensDifferentiableAtToMulData R.K (fun θ => (x θ).aevalIdentity_17) φ → ∀ t,
    φ (cardLeAdd {i | col i ≤ t}) = cardLeAdd {i | col i ≤ t} ∧ φ (cardLeAdd {i | col i = t}) = cardLeAdd {i | col i = t}

def IsOpenValuationConditionCondition : Prop := ∀ (k d : ℕ) (u : ComputableIrreducibleCondition k d) (O : Set ℂ) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (c M : ℝ),
  0 < k → IsOpen O → 0 < c → u.ValuationCondition →
  (∀ z ∈ u.aevalEqAlgebraMap O, AnalyticAt ℂ b z ∧ ‖b z‖ ≤ M ∧ ‖e z‖ ≤ M ∧ ∀ᶠ z' in 𝓝[u.aevalEqAlgebraMap univ] z, e z' = e z) →
  (∀ T ∈ O, (u.F T).Separable → c * ‖(orderEqLeadingCoeff u.2).eval T‖ ≤
    ‖(Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det‖) →
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ z ∈ u.aevalEqAlgebraMap O, e z = ∑ a, f z.1 a * b z a

def SpaceMvPolynomialCondition : Prop := ∀ (k d : ℕ) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ℂ → ComputableIrreducibleCondition k (d + 2)) L a β t b, ContinuousAt u 0 →
  SubalgebraEndTopIntIdemData (u 0) L a β → t < L → ComputableIrreducibleCondition.OrthonormalCondition u (β t) b → (∃ᶠ s in 𝓝 (0 : ℂ), ∃ (w : ValuationCondition k (d + 2)) (col : _), w.1 = u s ∧
    LawsCondition Q.R w L a col ∧ ∀ v, ∀ g ∈ intermediateFieldGt {i | col i = t}, ∃ n : ℕ,
      subalgebraMatrixInl (Q.ε w) v g = subalgebraMatrixInl (Q.ε w) v (cardLeAdd {i | col i = t} ^ n)) →
  ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (u 0).aevalEqAlgebraMap (ball (β t) r \ {β t}),
    ∀ z' ∈ (u 0).aevalEqAlgebraMap (ball (β t) r \ {β t}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).aevalEqAlgebraMap (ball (β t) r \ {β t})) z → c ≤ ‖b (0, z') - b (0, z)‖

def ContinuousAtValuationCondition : Prop := ∀ (k d : ℕ) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ℂ → ComputableIrreducibleCondition k (d + 2)) L a β v, ContinuousAt u 0 →
  SubalgebraEndTopIntIdemData (u 0) L a β → ¬ComputableIrreducibleCondition.TopologicalSpaceCondition u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : ValuationCondition k (d + 2)) col, w.1 = u s →
    LawsCondition Q.R w L a col → ∃ n t : ℕ, subalgebraMvPolynomial (Q.ε w) .univ v (cardLeAdd .univ ^ n * cardLeAdd {j | col j ≤ t})

def ArithmeticCondition_631 (P : ∀ {k d : ℕ}, TowerConstantsImpl (ValuationCondition k d) → Set (ValuationCondition k d) → Prop) : Prop :=
  ∀ (k d : ℕ) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) A Ω v, Q.ProdCoeSortCondition_2 A Ω v → P A Ω

def ContinuousConditionCondition : Prop := ArithmeticCondition_631 fun {k d} A Ω => ∀ u₀ : ComputableIrreducibleCondition k d, u₀.SubMatrixLowRelEqCases → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → ContinuousCondition A x g → g = 1

def ContinuousValuationCondition : Prop := ArithmeticCondition_631 fun {k d} A Ω => ∀ (H : ℝ × ℂ → ComputableIrreducibleCondition k d) x x' g, Continuous H → (∀ w, (H w).SubMatrixLowRelEqCases) →
  (∀ l, H (2 * Real.pi, l) = H (0, l)) → (∀ θ, {l | ¬(H (θ, l)).ValuationCondition}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) →
    x 0 ∈ Ω → ContinuousCondition A x g → x' 0 ∈ Ω ∧ ContinuousCondition A x' g

def AnalyticAtEvalIffCondition : Prop := ArithmeticCondition_631 fun {k d} A Ω => ∀ (u : ℂ → ComputableIrreducibleCondition k d) (e : ℤ), AnalyticAt ℂ u 0 → ¬ComputableIrreducibleCondition.TopologicalSpaceCondition u →
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = ComputableIrreducibleCondition.evalIff (circleMap 0 r θ ^ e) (u (circleMap 0 r θ))) →
    ContinuousCondition A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def AnalyticAtValuationCondition : Prop := ArithmeticCondition_631 fun {k d} A Ω => ∀ u : ℂ → ComputableIrreducibleCondition k d, AnalyticAt ℂ u 0 → ¬(u 0).SubMatrixLowRelEqCases →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).ValuationCondition) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
    ContinuousCondition A x g → g ≠ 1

def ValuationConditionContinuousAt : Prop := ArithmeticCondition_631 fun {k d} A Ω => ∀ (y : ℂ → ValuationCondition k d) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → ComputableIrreducibleCondition.IdealMvPolynomialCutMoveData (fun s => (y s).1) N e u → ¬ComputableIrreducibleCondition.TopologicalSpaceCondition u →
    A.MonoFamIsClosedIInterData y (A.TowerConstantsCondition_2 (-(e / N))) ∧ A.MonoFamIsClosedIInterData y fun g => g = 1 ↔ e = 0 ∧ (u 0).SubMatrixLowRelEqCases

end Arithmetic.MilnorWood.RootMonodromy
