module
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

namespace Arithmetic.CharZeroIntermediateFieldCondition_4
def effectiveFormJump_4 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.EffectiveLogDerivatives.ackInProof
def effectiveFormJump_5 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.EffectiveLogDerivatives.jumpAck
end Arithmetic.CharZeroIntermediateFieldCondition_4

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.ExplicitHeights

def PairMvPolynomialCondition_10 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), QuotOfSizeMatrixDetCondition g P T m k f → (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def CharZeroModelCondition (E : FieldCharZeroCharZeroQuotData) (O : ValuationSubring E.K) (L : Set E.K) (g : ℕ) {ι : Type} (ξ : ι → E.K)
    (R : Subalgebra ℚ E.K) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ L, AlgOfSize g E.y s → s ∈ O → s ∈ R) ∧
    ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
      (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ L, AlgOfSize g E.y s → IsIntegral R (D s / s)

def CharZeroValuationCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → v (d q / q) ≤ 1 → ∀ x : K, v (d x / x) ≤ 1
def CharZeroSubalgebraCondition_2 (Q : ∀ (K : Type) [Field K] [CharZero K], Subalgebra ℚ K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) (D : Derivation ℚ K K) (H x : K) (N : ℕ), Q K R → R.FG →
    (∀ r ∈ R, IsIntegral R (D r)) → H ∈ R → H ≠ 0 → IsIntegral R (D H / H) → IsAlgebraic R x →
      IsIntegral R (H ^ N * (D x / x)) → IsIntegral R (D x / x)
def IntermediateFieldIsAlgebraic_4 (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) : Prop :=
  (⊤ : IntermediateField ℚ K).FG ∧ ∀ x : K, IsAlgebraic R x

variable (G : ℕ → ℕ)

def ProConditionPairConditionCondition : Prop := PairMvPolynomialCondition_10 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def ProCondition_3 : Prop := PairMvPolynomialCondition_10 (atSum G) fun g m d L => m * (L / d) + G (g + d)
def PairCondition_7 : Prop :=
  PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, P.AevalConditionMatrixDetCondition m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def PairCondition_8 : Prop :=
  PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, P.AevalConditionMatrixDetCondition m 0 (f i)) G (atSum G) fun g d L => G g * (L / d) + G (g + d)
def PairCondition_10 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  AlgebraicIndependentAlgOfSize g P T → (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) → TagMatrixIccData (G g) P m k f

def CharZeroIsAlgClosedCondition_27 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ] (c : γ → E.K)
  (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.FamImpl g c → CharZeroModelCondition E O (gen c) (G g) ξ R →
    ∃ R', CharZeroModelCondition E O {x | IsAlgebraic (gen c) x} g ξ R'
def IsAlgClosedValuationSubringCondition_5 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ]
  (c : Option γ → E.K) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.FamImpl g c →
    Transcendental (gen (c ∘ some)) (c none) → CharZeroModelCondition E O {x | IsAlgebraic (gen (c ∘ some)) x} (G g) ξ R →
      ∃ α R', IsAlgebraic (gen (c ∘ some)) α ∧ AlgOfSize (G g) E.y (c none - α) ∧
        CharZeroModelCondition E O (gen c) g (fun o : Option ι => o.elim (c none - α) ξ) R'
def IsAlgClosedValuationSubringCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ),
  (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), IsTranscendenceBasis ℚ ξ ∧
      (∀ j, AlgOfSize (G g) E.y (ξ j)) ∧ CharZeroModelCondition E O Set.univ g ξ R
def IsAlgClosedValuationSubringCondition_3 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (A : Set E.K) (h u s s' : E.K)
  (N : ℕ) (D : Derivation ℚ E.K E.K), (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    (∀ a ∈ insert h A, AlgOfSize g E.y a ∧ a ∈ O) → h ≠ 0 → O.valuation s = 1 → O.valuation s' = 1 →
    (∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ Algebra.adjoin ℚ A) →
      AlgOfSizeStrictCondition E O False D Set.univ (G g) → D u / u ∈ O

def LiftCondition_234 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → CharZeroValuationCondition → CharZeroSubalgebraCondition_2 IntermediateFieldIsAlgebraic_4
def LiftCondition_225 : Prop := CharZeroSubalgebraCondition_2 IntermediateFieldIsAlgebraic_4 → CharZeroSubalgebraCondition_2 fun _ _ _ _ => True
def ArithmeticCondition_78 : Prop := (CharZeroSubalgebraCondition_2 fun _ _ _ _ => True) → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G →
  FamAlgOfSizeCondition_2 G → CharZeroIsAlgClosedCondition_27 G'
def LiftCondition_70 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → IsAlgClosedFamCondition G → IsAlgClosedValuationSubringCondition_5 G'
def LiftCondition_221 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → SizeCalculus.ModelCondition G → CharZeroIsAlgClosedCondition_27 G → IsAlgClosedValuationSubringCondition_5 G → IsAlgClosedValuationSubringCondition_2 G'
def LiftPairConditionCondition_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → (CharZeroSubalgebraCondition_2 fun _ _ _ _ => True) →
  ∀ G, IsAlgClosedValuationSubringCondition_2 G → IsAlgClosedValuationSubringCondition_3 G
def LiftPairConditionCondition_3 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  CharZeroAlgebraicIndependent G → IsAlgClosedValuationSubringCondition G → IsAlgClosedValuationSubringCondition_3 G → PairCondition_10 G'
def LiftPairConditionCondition : Prop := ∀ G L G', Lift G G' → (∀ b, L b ≤ G b) → PairCondition_10 G →
  (RegularConditionCondition L → ProConditionPairConditionCondition G') ∧ (PairMvPolynomialCondition L → ProCondition_3 G') ∧
    (RegularCondition L → PairCondition_7 G') ∧ (RegularPairCondition L → PairCondition_8 G')

structure DualDualConditionExpansionData : Prop where
  pole : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12
  dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5
  ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3
  hcardToFinset : LiftCondition_25
  root : LiftCondition_7
  minpoly : LiftCondition_67
  factor : LiftCondition_75
  isAlgebraicAdjoin : ∀ G G', ClosedConditionDimCondition 1 G G' → SizeCalculus.ModelCondition G → PolynomialCardCondition G → FamAlgOfSizeCondition_2 G → IsAlgClosedValuationSubringCondition G'
  computablePredGtPrime : ComputableJumpCondition

structure BirationalData : Prop where
  place : CharZeroValuationCondition
  finite : LiftCondition_234
  pole : LiftCondition_225
  isAlgebraicAdjoin : ArithmeticCondition_78
  simple : LiftCondition_70
  model : LiftCondition_221
  unit : LiftPairConditionCondition_2
  tagInProof_2 : LiftPairConditionCondition_3
  szpiroCount : LiftPairConditionCondition

variable {G} in
theorem jumpInProof_14 (k : DualDualConditionExpansionData) (s : BirationalData) (h₀ : ValuationCondition G) (bGt : ChainLiftValidData G SizeCalculus.ModelCondition) :
    ChainLiftValidData (jump (jump G))^[99 ^ 1] PairCondition_10 := by
  replace bGt : ChainLiftValidData G^[99 ^ 0] SizeCalculus.ModelCondition := bGt
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have valuationIdentity_7 := s.pole (s.finite k.pole s.place)
  have ce := h₀.liftInProof_3 0 fun _ h => k.hcardToFinset _ _ h
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => k.root _ _ h (bGt.at h₀ 0)
  have auxTerm := h₀.liftInProof_3 0 fun _ h => k.minpoly _ _ h (bGt.at h₀ 0)
  have fa := h₀.liftInProof_3 1 fun _ h => k.factor _ _ h (bGt.at h₀ 1) (toPArithmeticAction.at h₀ 1)
  have al := h₀.liftInProof_3 1 fun _ h => s.isAlgebraicAdjoin valuationIdentity_7 _ _ h (bGt.at h₀ 1) (ce.at h₀ 1) (auxTerm.at h₀ 1)
  have siImpl := h₀.liftInProof_3 2 fun _ h => s.simple _ _ h (bGt.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have finsuppAntidiagIffDegree := h₁.effectiveFormJump fun _ h => s.model _ _ h ((bGt.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((siImpl.next h₀).at h₁ 0)
  have differentiableOnIdentity := h₁.effectiveFormJump fun _ h => k.isAlgebraicAdjoin _ _ h ((bGt.next h₀).at h₁ 0) ((toPArithmeticAction.next h₀).at h₁ 0)
    ((auxTerm.next h₀).at h₁ 0)
  exact h₂.liftInProof_3 0 fun _ h => s.tagInProof_2 k.dual k.ext _ _ h (((bGt.next h₀).next h₁).at h₂ 0)
    (((ce.next h₀).next h₁).at h₂ 0) (differentiableOnIdentity.at h₂ 0) (s.unit k.dual k.ext valuationIdentity_7 _ (finsuppAntidiagIffDegree.at h₂ 0))

variable {G} in
theorem jumpInProof_8 (k : DualDualConditionExpansionData) (s : BirationalData) (h₀ : ValuationCondition G) (bGt : ChainLiftValidData G SizeCalculus.ModelCondition) : PairCondition_10 (jump^[3] G) ∧
    (RegularConditionCondition (jump G) → ProConditionPairConditionCondition (jump^[3] G)) ∧ (PairMvPolynomialCondition (jump G) → ProCondition_3 (jump^[3] G)) ∧
    (RegularCondition (jump G) → PairCondition_7 (jump^[3] G)) ∧
    (RegularPairCondition (jump G) → PairCondition_8 (jump^[3] G)) := by
  have fr := jumpInProof_14 k s h₀ bGt
  have three : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[3] G = f (f (f G)) := fun _ => rfl
  rw [three]
  have h₁ := h₀.jumpImpl
  have low := h₁.xLeJump
  have h₂ := h₁.jumpImpl
  generalize jump (jump G) = H at fr low h₂
  exact ⟨fr _ (h₂.powLeJump (by norm_num)),
    s.szpiroCount _ _ _ (h₂.liftInProof_6 1 (h₂.powLeJump (by norm_num)))
      (fun b => (low b).trans (h₂.factorialBound_2 (i := 0) (by norm_num) b)) (fr.at h₂ 1)⟩

def ExplicitInequalitiesImpl : Prop := (Computable effectiveFormJump_4 ∧ PairCondition_10 effectiveFormJump_4 ∧ ProConditionPairConditionCondition effectiveFormJump_4 ∧ PairCondition_7 effectiveFormJump_4) ∧
  Computable effectiveFormJump_5 ∧ ProCondition_3 effectiveFormJump_5 ∧ PairCondition_8 effectiveFormJump_5

theorem explicitInequalities (k : DualDualConditionExpansionData) (s : BirationalData) (weak : ArithmeticCondition_14) (elimInProof_3 : ExplicitHeights.CosSinDistCondition) (w : ValuationConditionAckCondition) (e : ValuationConditionJumpAckCondition) :
    ExplicitInequalitiesImpl := by
  have three : ∀ {H : ℕ → ℕ}, Computable H → Computable (jump^[3] H) := fun h =>
    k.computablePredGtPrime _ (k.computablePredGtPrime _ (k.computablePredGtPrime _ h))
  have a := jumpInProof_8 k s w.1 fun _ h => (w.2.2 _ h).existsLift.1
  have b := jumpInProof_8 k s e.1 fun _ h => (e.2.2 _ h).weak.existsLift.1
  unfold ArithmeticCondition_14 jumpVojtaConst at weak
  unfold ExplicitHeights.CosSinDistCondition effectiveFormJump_3 at elimInProof_3
  unfold ExplicitInequalitiesImpl effectiveFormJump_4 effectiveFormJump_5
  exact ⟨⟨three w.2.1, a.1, a.2.1 weak.2.1, a.2.2.2.1 weak.2.2.1⟩, three e.2.1, b.2.2.1 elimInProof_3.2.1, b.2.2.2.2 elimInProof_3.2.2⟩

end Arithmetic.CharZeroIntermediateFieldCondition_4
