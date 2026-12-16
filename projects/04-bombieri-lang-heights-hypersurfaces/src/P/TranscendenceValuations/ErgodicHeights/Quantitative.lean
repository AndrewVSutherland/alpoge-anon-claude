import P.TranscendenceValuations.ErgodicHeights.Height

set_option autoImplicit false
noncomputable section
namespace EqvSymCondition
open MvPolynomial DynamicalSetting Filter Topology

section maps
variable {k : Type} [Field k] {N d : ℕ}

abbrev ProjectiveVarietiesCondition (N d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (N + 1))) d
abbrev LstSubgroupCondition (N d : ℕ) : Type := Fin (N + 1) × ProjectiveVarietiesCondition N d
def formsImpl (f : LstSubgroupCondition N d → k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k := ∑ α : ProjectiveVarietiesCondition N d, monomial α.1 (f (i, α))
def eNNRealIdentity (f : LstSubgroupCondition N d → k) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (formsImpl f i)
def mvPolynomialMatrix (N d : ℕ) (k : Type) [Field k] : Set (LstSubgroupCondition N d → k) := {f | ∀ x, eNNRealIdentity f x = 0 → x = 0}
def ClosedConditionDimCondition_2 (f g : LstSubgroupCondition N d → k) : Prop :=
  ∃ γ : (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k), ∀ x, eNNRealIdentity g (γ x) = γ (eNNRealIdentity f x)
def arithmeticEqMvPolynomial (f : LstSubgroupCondition N d → k) : MvPolynomial (Fin (N + 1)) k := (Matrix.of fun i j => pderiv j (formsImpl f i)).det
def MvPolynomialEvalCondition_33 (f : LstSubgroupCondition N d → k) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) k, P ≠ 0 ∧ ∀ x, eval x (arithmeticEqMvPolynomial f) = 0 → ∀ n, eval ((eNNRealIdentity f)^[n] x) P = 0
def EvalPushCondition (f : LstSubgroupCondition N d → k) (P Q : MvPolynomial (Fin (N + 1)) k) : Prop :=
  ∀ x, (∀ y, eNNRealIdentity f y = x → eval y (arithmeticEqMvPolynomial f) ≠ 0) → eval x Q = ∏ᶠ y ∈ {y | eNNRealIdentity f y = x}, eval y P
def push (f : LstSubgroupCondition N d → k) (P : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  Classical.epsilon (EvalPushCondition f P)
def spec (f : LstSubgroupCondition N d → k) (n : ℕ) : Set k :=
  {J | ∃ x, x ≠ 0 ∧ (eNNRealIdentity f)^[n] x = x ∧ J = ∏ i ∈ Finset.range n, eval ((eNNRealIdentity f)^[i] x) (arithmeticEqMvPolynomial f)}
def IrredDimCondition (Y : Set (LstSubgroupCondition N d → k)) : Prop :=
  Irred (mvPolynomialMatrix N d k) Y ∧ dim Y = 1 ∧ (∀ f ∈ Y, ∀ g ∈ Y, spec f = spec g) ∧ ∃ f ∈ Y, ∃ g ∈ Y, ¬ ClosedConditionDimCondition_2 f g
def matrixInProof_322 (N d : ℕ) (k : Type) [Field k] : Set (LstSubgroupCondition N d → k) := ⋃₀ {Y | IrredDimCondition Y}
def existsSubalgebraAlgebraicIndependent (N d : ℕ) (k : Type) [Field k] : LstSubgroupCondition N d → k := fun p => if p.2.1 = Finsupp.single p.1 d then 1 else 0
def MvPolynomialIsHomogeneousCondition_59 (f : LstSubgroupCondition 1 d → k) : Prop := ∃ q : MvPolynomial (Fin 2) k,
  q.IsHomogeneous 4 ∧ Squarefree q ∧ arithmeticEqMvPolynomial f ^ 2 * q = C ((d : k) ^ 3) * bind₁ (formsImpl f) q
end maps

section heights
variable {N d : ℕ}
def heightPush (f : LstSubgroupCondition N d → AlgebraicClosureCarrier) (n : ℕ) : ℝ :=
  heightImpl (fun α : ((push f)^[n] (arithmeticEqMvPolynomial f)).support => ((push f)^[n] (arithmeticEqMvPolynomial f)).coeff α) / (d : ℝ) ^ ((N + 1) * n)
def hcrit (f : LstSubgroupCondition N d → AlgebraicClosureCarrier) : ℝ := limUnder atTop (heightPush f)
def hmodImpl (f : LstSubgroupCondition N d → AlgebraicClosureCarrier) : ℝ := sInf (heightImpl '' {g | ClosedConditionDimCondition_2 f g})
def IntermediateFieldFiniteDimensional (f : LstSubgroupCondition N d → AlgebraicClosureCarrier) (D : ℕ) : Prop := ∃ T : Fin D → LstSubgroupCondition N d → AlgebraicClosureCarrier, ∀ σ : AlgebraicClosureCarrier ≃+* AlgebraicClosureCarrier, ∃ j, ClosedConditionDimCondition_2 (σ ∘ f) (T j)
end heights

def TendstoHeightPushCondition : Prop := ∀ N d, 2 ≤ d → ∀ f ∈ mvPolynomialMatrix N d AlgebraicClosureCarrier, (∀ P, ∃! Q, EvalPushCondition f P Q) ∧
  Tendsto (heightPush f) atTop (𝓝 (hcrit f)) ∧ (∀ g, ClosedConditionDimCondition_2 f g → hcrit g = hcrit f) ∧ (MvPolynomialEvalCondition_33 f → hcrit f = 0)
def MvPolynomialEvalCondition_18 : Prop := ∀ N d, 2 ≤ d → ∀ (m : ℕ) (P : Fin (m + 1) → MvPolynomial (LstSubgroupCondition N d) AlgebraicClosureCarrier),
  (∀ f ∈ mvPolynomialMatrix N d AlgebraicClosureCarrier, eval f (P 0) ≠ 0 ∧ (∀ g, ClosedConditionDimCondition_2 f g → ∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) ∧
    ∃ T : Finset (LstSubgroupCondition N d → AlgebraicClosureCarrier), ∀ g ∈ mvPolynomialMatrix N d AlgebraicClosureCarrier,
      (∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) → ∃ t ∈ T, ClosedConditionDimCondition_2 g t) →
  ∃ C : ℝ, ∀ f ∈ mvPolynomialMatrix N d AlgebraicClosureCarrier,
    hmodImpl f ≤ C * heightImpl (fun j => eval f (P j)) + C ∧ heightImpl (fun j => eval f (P j)) ≤ C * hmodImpl f + C
def IsAlgClosedCharZeroCondition_2 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ), 2 ≤ d →
  Closed (mvPolynomialMatrix N d k) (matrixInProof_322 N d k) ∧ existsSubalgebraAlgebraicIndependent N d k ∈ mvPolynomialMatrix N d k \ matrixInProof_322 N d k
def HcritMatrixCondition : Prop := ∀ N d, 2 ≤ d → ∃ C : ℝ, ∀ f ∈ mvPolynomialMatrix N d AlgebraicClosureCarrier,
  hcrit f ≤ C * hmodImpl f + C ∧ (f ∉ matrixInProof_322 N d AlgebraicClosureCarrier → hmodImpl f ≤ C * hcrit f + C)
def CosSinDistCondition : Prop := ∀ N d, 2 ≤ d → ∀ Y : Set (LstSubgroupCondition N d → AlgebraicClosureCarrier), IrredDimCondition Y → ∀ C : ℝ, {f ∈ Y | C * hcrit f + C < hmodImpl f}.Infinite
def MatrixHcritCondition : Prop := ∀ N d, 2 ≤ d → ∀ (D : ℕ) (b : ℝ), ∃ T : Finset (LstSubgroupCondition N d → AlgebraicClosureCarrier),
  ∀ f ∈ mvPolynomialMatrix N d AlgebraicClosureCarrier \ matrixInProof_322 N d AlgebraicClosureCarrier, IntermediateFieldFiniteDimensional f D → (hcrit f ≤ b ∨ MvPolynomialEvalCondition_33 f) → ∃ t ∈ T, ClosedConditionDimCondition_2 f t

def QuantitativeImpl : Prop := TendstoHeightPushCondition ∧ MvPolynomialEvalCondition_18 ∧ IsAlgClosedCharZeroCondition_2 ∧ HcritMatrixCondition ∧ CosSinDistCondition ∧ MatrixHcritCondition

def TendstoHeightCondition_2 : Prop := ∀ d, 2 ≤ d → ∀ f ∈ mvPolynomialMatrix 1 d AlgebraicClosureCarrier, ∀ (c : Fin (2 * d - 2) → Fin 2 → AlgebraicClosureCarrier),
  arithmeticEqMvPolynomial f = ∏ j, (C (c j 1) * X 0 - C (c j 0) * X 1) →
  Tendsto (fun n : ℕ => ∑ j, heightImpl ((eNNRealIdentity f)^[n] (c j)) / (d : ℝ) ^ n) atTop (𝓝 (hcrit f))
def IsAlgClosedCharZeroCondition : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → ∀ f ∈ matrixInProof_322 1 d k, MvPolynomialIsHomogeneousCondition_59 f

end EqvSymCondition
