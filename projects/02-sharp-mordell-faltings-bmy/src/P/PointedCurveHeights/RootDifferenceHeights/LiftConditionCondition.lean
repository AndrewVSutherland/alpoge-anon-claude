import P.PointedCurveHeights.CurvesDiscsAndForms.AckCondition
import P.PointedCurveHeights.RootDifferenceHeights.FinitePlaceDiscr
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

noncomputable section

open NumberField Height Module Polynomial Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.TupleHeightInequality
open CoversAndRothBounds

def ArithmeticCondition_3 (P : ℕ → ℕ → ℝ → ℝ → Prop) (G : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → P d g (1 / (g + 1)) (G g)

def LiftCondition_210 (P Q : ℕ → ℕ → ℝ → ℝ → Prop) : Prop := ∀ G G', Lift G G' → ArithmeticCondition_3 P G → ArithmeticCondition_3 Q G'

def expIdentity (d : ℕ) : ℝ := 2 ^ (d + 2) ^ 3

def NatDegreeDiscrCondition_5 (d : ℕ) (ε B : ℝ) : Prop := ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    AlgebraMapLeadingCoeffCondition f α → w (q : K) ≤ matrixIdentity_59 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * idealMembership (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def SizeDepthCondition : Prop := ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree = d →
  |(f.discr : ℝ)| ≤ expIdentity d * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ expIdentity d * size f) ∧
    (∀ α : Fin d → ℂ, AlgebraMapLeadingCoeffCondition f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ expIdentity d * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ expIdentity d * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def MaxIoiCondition : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ expIdentity d * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def MvPolynomialIsHomogeneousCondition_39 : Prop := ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ expIdentity d * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def LiftConditionCondition_8 : Prop := LiftCondition_210 NumberFieldFinrankCondition_157 NumberFieldFinrankCondition_190
def LiftConditionCondition_11 : Prop := LiftCondition_210 NumberFieldFinrankCondition_157 fun d _ => InjectiveUnivCondition_2 d
def LiftConditionCondition_10 : Prop := LiftCondition_210 NumberFieldFinrankCondition_190 fun d _ => NatDegreeDiscrCondition_5 d
def LiftConditionCondition_7 : Prop := LiftCondition_210 (fun d _ => NatDegreeDiscrCondition_5 d) fun d _ => NatDegreeDiscrCondition d
def LiftConditionCondition_20 : Prop := LiftCondition_210 (fun d _ => NatDegreeDiscrCondition d) fun d _ => MonicNatDegreeCondition_14 d
def LiftConditionProCondition : Prop := SizeDepthCondition → LiftCondition_210 (fun d _ => NatDegreeDiscrCondition d) fun d _ ε B => NatDegreeDiscrCondition_6 d ε B⁻¹
def LiftConditionCurvesCondition_2 : Prop := SizeDepthCondition → MaxIoiCondition →
  LiftCondition_210 (fun d _ => NatDegreeDiscrCondition d) fun d _ ε B => 3 ≤ d → NatDegreeDiscrCondition_3 d ε B
def LiftConditionCurvesCondition : Prop := SizeDepthCondition → MvPolynomialIsHomogeneousCondition_39 →
  LiftCondition_210 (fun d _ ε B => 3 ≤ d → NatDegreeDiscrCondition_3 d ε B) fun d _ ε B => 3 ≤ d → MvPolynomialIsHomogeneousCondition_31 d ε B
def CurvesLiftConditionCondition : Prop := CurvesImpl.NumberFieldInjectiveCondition_2 → CurvesImpl.NumberFieldInjectiveCondition_4 →
  LiftCondition_210 NumberFieldFinrankCondition_190 fun d r ε B => ∀ m, m ∣ d → d < m * (d - 2) → NumberFieldFinrankCondition_246 d m r ε B
def LiftConditionCondition_19 : Prop :=
  LiftCondition_210 (fun d _ ε B => 3 ≤ d → MvPolynomialIsHomogeneousCondition_31 d ε B) fun d _ ε B => 3 ≤ d → ∀ m, 0 < m → MvPolynomialIsHomogeneousCondition_58 d m ε B

end Arithmetic.MilnorWood.TupleHeightInequality
