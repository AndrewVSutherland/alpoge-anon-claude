import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin

set_option autoImplicit false
noncomputable section
namespace PointwiseStopTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set UniformBounds Classical Pointwise
open DynamicalSetting (AlgebraicClosureCarrier)
section uniformMordellCountSharpEqRoot
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def rootsInProof (T : Finset R) : Prop := ∃ a ∈ T, a ≠ 0
def zModMatrix (O : ValuationSubring R) (T : Finset R) : O.ValueGroup := T.sup O.valuation
variable (Ω) in
structure SubmoduleMemInsertOverData (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) (U : Submodule Ω R) : Prop where
  mem : insert 1 (range y) ⊆ range x
  ne : θ ≠ 0
  cert : span Ω {θ} * aevalIdentity_2 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ submoduleInProof_53 Ω D x ^ e * U * aevalIdentity_2 Ω x ^ N
def KerIsOfFinAddOrderRangeKerData (D : κ → Derivation Ω R R) (T : Finset R) (e : ℕ) : Prop := 0 < e ∧ rootsInProof T ∧ ∃ θ ≠ 0, ∃ S : Finset R, 1 ∈ S ∧ adjoin Ω (S : Set R) = ⊤ ∧ ∀ a ∈ S, TwoFamGenSymData D e (zModMatrix · T) (θ * a)
def IsAlgebraicCoeffCondition [Algebra k L] (D : τ → Derivation k L L) (s : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) (q : ValuationSubring L → Prop) (g : L) : Prop :=
  ∀ O, KillKillData k O → (∀ β, w O < O.valuation β ^ s → BoundedByJacobianPower D O 1 g (O.valuation β)) ∧ (q O → BoundedByJacobianPower D O 1 g 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (t : τ → Ω) (y : κ → R) (j : I → R →ₐ[Ω] L)
variable (k) in
def EvalBallCondition (m : ℕ) (b : Finset Ω) (T : Finset R) (g : L) : Prop :=
  ∀ D, subringInProof_4 (k := k) (Z t y j) D → TwoFamGenSymData D m (fun O => zModMatrix O (b.image (algebraMap Ω L)) * ∏ i, zModMatrix O (T.image (j i))) g
variable (k) in
def SubringAlgebraMapCondition (s : ℕ) (b₀ : Finset Ω) (w a b : Finset R) (g : L) : Prop := ∀ D, subringInProof_4 (k := k) (Z t y j) D →
  IsAlgebraicCoeffCondition D s (fun O => ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, zModMatrix O (w.image (j i)))
    (fun O => (∀ c ∈ b₀, algebraMap Ω L c ∈ O) ∧ ∀ i, zModMatrix O (b.image (j i)) ≤ zModMatrix O (a.image (j i))) g
variable (Ω) in
structure submoduleInProof_3 (D : κ → Derivation Ω R R) (s : ℕ) (w a b : Finset R) (V : Submodule Ω R) : Prop where
  top : adjoin Ω (range y) = ⊤
  pos : 0 < s
  gen : adjoin Ω {c | ∃ g ∈ w, ∃ g' ∈ w, c = g / g'} = ⊤
  factorialBound : ∃ ρ ≠ 0, ∀ O, Over Ω O → O.valuation ρ * ht y O ^ ((Fintype.card κ + 3) * s) ≤ zModMatrix O w
  off : ∃ ρ ≠ 0, ∀ O, Over Ω O → zModMatrix O b ≤ zModMatrix O a → zModMatrix O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1
  fg : V.FG
  mem : ∀ g, IsAlgebraicCoeffCondition D s (zModMatrix · w) (fun O => zModMatrix O b ≤ zModMatrix O a) g → g ∈ V
end uniformMordellCountSharpEqRoot
def SubalgebraEndCondition (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, IntermediateFieldCharZeroCondition k Ω → IsTranscendenceBasis k t → subringInProof_4 y D → NumberFieldHeightOneSpectrum Ω R → p Ω R τ κ t y D

def OverRelativeInequalityAtCondition_2 : Prop := FrameElimCondition_2 fun k _ _ _ _ _ _ _ _ D => ∀ m w g, rootsInProof w → TwoFamGenSymData D m (zModMatrix · w) g → ∀ O, Over k O → BoundedByJacobianPower D O m g (zModMatrix O w)
def FullCondition_2 : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (y : κ → R) D, subringInProof_4 (k := Ω) y D → ∀ m w (G : Finset R), rootsInProof w → (∀ g ∈ G, TwoFamGenSymData D m (zModMatrix · w) g) →
  ∃ b : Finset Ω, 1 ∈ b ∧ ∀ O, Over k O → ∀ g ∈ G, BoundedByJacobianPower D O m g (zModMatrix O (b.image (algebraMap Ω R)) * zModMatrix O w)
def UpdateFielCondition : Prop := CharZeroCondition_7 fun k _ => SubalgebraEndCondition k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 k Ω R I fun L _ _ _ _ j =>
  ∀ D', subringInProof_4 (k := k) (Z t y j) D' → ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, BoundedByJacobianPower D (O.comap (j i : R →+* L)) m (g i) ((O.comap (j i : R →+* L)).valuation (a i))) →
    BoundedByJacobianPower D' O m (∏ i, j i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, j i (a i)))
def IsAlgClosedCondition_2 : Prop := UniformBoundsCondition_2 fun k F _ K _ _ _ _ _ _ _ _ j => NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', subringInProof_4 (k := k) z D → subringInProof_4 (k := F) (j ∘ z) D' →
  ∀ m T, (∀ g, TwoFamGenSymData D' m (zModMatrix · (T.image j)) (j g) ↔ TwoFamGenSymData D m (zModMatrix · T) g) ∧ ∀ g, TwoFamGenSymData D' m (zModMatrix · (T.image j)) g → g ∈ span F (j '' {g | TwoFamGenSymData D m (zModMatrix · T) g})
def BaseClosedCondition : Prop := CharZeroCondition_7 fun k _ => SubalgebraEndCondition k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 k Ω R I fun _ _ _ _ _ j =>
  ∀ m b T g, EvalBallCondition k t y j m b T g → g ∈ ∏ i, (span Ω {g | TwoFamGenSymData D m (zModMatrix · T) g}).map (j i).toLinearMap
def SpanCardCondition : Prop := FrameElimCondition_2 fun Ω R _ _ _ _ _ _ y D => ∀ T e, KerIsOfFinAddOrderRangeKerData D T e → ∃ l > 0, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), SubmoduleMemInsertOverData Ω y (D ·) x θ (e * l) N (span Ω T ^ l)
def SpanCardCondition_2 : Prop := FrameElimCondition_2 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N (T : Finset R), SubmoduleMemInsertOverData Ω y (D ·) x θ e N (span Ω T) → ∀ a, Fintype.card κ + 1 ≤ a →
  submoduleAddSubmonoid Ω (D ·) x θ a 1 ≠ ⊥ ∧ ∀ g ∈ submoduleAddSubmonoid Ω (D ·) x θ a 1, TwoFamGenSymData D (e * a + 1) (zModMatrix · (T ^ a)) g
def SubmoduleCondition_75 : Prop := SubalgebraEndCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ T e, KerIsOfFinAddOrderRangeKerData D T e → ∃ A > 0, ∃ b : Finset Ω,
  ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun _ _ _ _ _ j => ∃ g ≠ 0, EvalBallCondition AlgebraicClosureCarrier t y j (e * A + 1) b (T ^ A) g
def IsHomogeneousAdjoinCondition : Prop := FrameElimCondition_2 fun Ω R κ _ _ _ _ _ y D => ∀ s w a b V, submoduleInProof_3 Ω y D s w a b V → ∃ N > 1, ∃ ρ ≠ 0,
  span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * (s * N)) ≤ span Ω (w : Set R) ^ N
def AdjoinRangeCondition_13 : Prop := FrameElimCondition_2 fun Ω R _ _ _ _ _ _ y _ => adjoin Ω (range y) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (W : Submodule Ω R) (ρ : R) n c,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → W.FG → ρ ≠ 0 → ∃ (A : ℕ) (K : ℕ → Submodule Ω R), MvPolynomialReflMoveIntegerCases (δ ·) W K n ∧
    ∀ i ≤ n, K i ≠ ⊥ ∧ K i ≤ span Ω {ρ ^ (A + c)} * span Ω (insert 1 (range y)) ^ A
def SubmoduleLinearIndependentCondition_2 : Prop := SubalgebraEndCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, submoduleInProof_3 Ω y D s w a b V → ∃ (r : ℕ) (ψ : Fin r → R) (h : R) (b₀ : Finset Ω),
  LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧ (∀ c ∈ insert 1 (range y), h * c ∈ aevalIdentity_2 Ω ψ) ∧
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Λ × Fin r) fun _ _ _ _ _ j => SubringAlgebraMapCondition AlgebraicClosureCarrier t y j s b₀ w a b (g • colIdentity ψ j)
def SubmodulePiecewiseCondition : Prop := CharZeroCondition_7 fun k _ => SubalgebraEndCondition k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ s > 0, ∀ (b₀ : Finset Ω) (w a b a' b' : Finset R), rootsInProof w → a ⊆ b → a' ⊆ b' →
  (∀ O, Over Ω O → zModMatrix O b ≤ zModMatrix O a → zModMatrix O a' ≤ zModMatrix O w * zModMatrix O b') → ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 k Ω R I fun _ _ _ _ _ j =>
    ∀ g, SubringAlgebraMapCondition k t y j s b₀ w a b g → ∀ c : I → R, (∀ i, c i ∈ a ^ s * a') → EvalBallCondition k t y j s b₁ (w * b ^ s * b') (g ^ s * ∏ i, j i (c i))
def SubringContainsSpecialLinear : Prop := CharZeroCondition_7 fun k _ => SubalgebraEndCondition k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ m (b₀ : Finset Ω) (T a b : Finset R), rootsInProof T → rootsInProof a → a ⊆ b →
  (∀ g, TwoFamGenSymData D m (zModMatrix · T) g → ∀ c ∈ b, TwoFamGenSymData D m (zModMatrix · (T * a)) (g * c)) → ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 k Ω R I fun _ _ _ _ _ j => ∀ g, EvalBallCondition k t y j m b₀ T g →
    ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ c : I → R, (∀ i, c i ∈ b ∪ a * b₁.image (algebraMap Ω R)) → EvalBallCondition k t y j m (insert 1 b₀) (T * (a * b₁.image (algebraMap Ω R))) (g * ∏ i, j i (c i))
end PointwiseStopTheory
