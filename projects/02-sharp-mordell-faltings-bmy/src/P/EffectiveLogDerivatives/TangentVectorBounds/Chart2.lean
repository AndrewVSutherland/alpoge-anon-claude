import P.EffectiveLogDerivatives.AckermannBounds.ExplicitInequalities

noncomputable section

namespace Arithmetic.TangentVectorBounds

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix Arithmetic.V.EffectiveLogDerivatives
open Fintype (card)

def coordImpl (X : EtaleCoordinates) : Fin (X.m + X.s) → X.K := X.y ∘ finSumFinEquiv.symm

structure EtaleCoordinatesBasisDerivationData (X : EtaleCoordinates) where
  aevalEqPolynomial : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K)
  basis : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (coordImpl X)
  fg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG
  intermediateFieldInProof_72 : (⊤ : IntermediateField ℚ X.K).FG
  dual : ∀ i j, aevalEqPolynomial i (coordImpl X j) = if i = j then 1 else 0
  vertical : ∀ a, aevalEqPolynomial (Fin.natAdd X.m a) = X.D a

abbrev EtaleCoordinatesBasisDerivationData.chartImpl {X : EtaleCoordinates} (A : EtaleCoordinatesBasisDerivationData X) : EtaleCoordinates where
  K := X.K
  κ := ⊥
  contractionInProof := IntermediateField.fg_bot
  fg := A.fg
  s := X.m + X.s
  T := coordImpl X
  basis := A.basis
  D := A.aevalEqPolynomial
  vertical i x hx := by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact (A.aevalEqPolynomial i).map_algebraMap q
  dual := A.dual
  γ := Empty
  ι := X.γ ⊕ X.ι
  c := Empty.elim
  w := Sum.elim X.c X.w
  m := 0
  j := Fin.elim0
  z := X.z
  isLocal := X.isLocal
  mem := ⟨fun k => k.elim, Sum.rec X.mem.1 X.mem.2.1, fun i => by
    unfold coordImpl
    rcases h : finSumFinEquiv.symm i with k | a
    · simpa [h, EtaleCoordinates.y] using X.mem.1 (X.j k)
    · simpa [h, EtaleCoordinates.y] using X.mem.2.2 a⟩

def EtaleCoordinatesChartCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ), X.CardNatAbsCondition g → ∃ A : EtaleCoordinatesBasisDerivationData X, A.chartImpl.CardNatAbsCondition (2 * g) ∧
  IsTranscendenceBasis ℚ X.y ∧ ∀ (R : Type) [CommRing R] (φ : X.K → R) (e : ℕ),
    (Exceptional e (φ ∘ A.chartImpl.y) ↔ Exceptional e (φ ∘ X.y)) ∧
      ∀ f, AlgOfSize e (φ ∘ A.chartImpl.y) f ↔ AlgOfSize e (φ ∘ X.y) f

def MatrixCastAddCondition : Prop := ∀ (F : Type) [Field F] (m s : ℕ) (k : Fin m) (d : Fin m → F)
  (M : Matrix (Fin (m + s)) (Fin (m + s)) F) (c : Fin s → F),
  (∀ i ≠ k, ∀ r, M r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0) →
  (∀ b, M (Fin.castAdd s k) (Fin.natAdd m b) + ∑ a, c a * M (Fin.natAdd m a) (Fin.natAdd m b) = 0) →
    M.det = (∏ i ∈ Finset.univ.erase k, d i) * (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det *
      (M (Fin.castAdd s k) (Fin.castAdd s k) + ∑ a, c a * M (Fin.natAdd m a) (Fin.castAdd s k))

def NumberFieldFinrankCondition_45 : Prop := ∀ (Φ κ τ : Type) [Fintype Φ] [Fintype κ] [Fintype τ] (E : Finset Nat.Primes) (Λ : ℝ)
  (f : Φ → ℚ) (m : Φ → τ → ℚ) (h : Φ → κ → ℚ), ExpPrimesCondition E Λ f m →
  (∀ k w, ∃ c : τ → ℚ, ∀ φ, elimPadicNorm w (h φ k + ∑ a, c a * m φ a) ≤ bound Λ w) →
    ∃ c : κ → τ → ℚ, ExpPrimesCondition E (Λ + card τ) f fun φ => Sum.elim (fun k => h φ k + ∑ a, c k a * m φ a) (m φ)

def NumberFieldPrimesCondition_5 : Prop := ∀ (F ι Φ τ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype Φ] [Fintype τ] (N : ℕ)
  (E : Finset Nat.Primes) (Λ : ℝ) (x : ι → F) (ℓ : ι → τ → F) (f : Φ → ℚ) (m : Φ → τ → ℚ) (e : Matrix τ τ ℚ), 0 < N →
  (∀ l, x l ≠ 0) → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → (ExpPrimesCondition E Λ f fun φ => e *ᵥ m φ) →
  (∀ l, InfinitePlaceFinitePlaceCondition N (x l) (ℓ l) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    MatrixDerivationCondition (Λ + 2 * N + card Φ) x fun a l => N * ∑ b, (e a b : F) * (x l * ℓ l b)

def NumberFieldFinitePlaceCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  ∃ π : F, w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹

variable (G : ℕ → ℕ)

def EtaleCoordinatesRowCondition : Prop := ∀ (X : EtaleCoordinates) (A : EtaleCoordinatesBasisDerivationData X) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J →
  X.CharZeroCondition_2 g Φ → ∀ k : Fin X.m, ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
    elimPadicNorm w (t * X.row A.aevalEqPolynomial f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w

def EtaleCoordinatesPrimesCondition_11 : Prop := ∀ (X : EtaleCoordinates) (A : EtaleCoordinatesBasisDerivationData X) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  X.DisjointSubgroupEquivCondition G g J → FormsNcardCondition g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ, e.det ≠ 0 ∧
    ExpPrimesCondition E (eNNRealLeMetric E + J / (g + 1)) (fun f : Φ => X.z.val f) fun f : Φ => e *ᵥ X.row A.aevalEqPolynomial f

def DerivationPointCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [DecidableEq E.τ] (g : ℕ) (ι F : Type) [Fintype ι] [Field F] (x : ι → E.K)
  (D : E.τ → Derivation ℚ E.K E.K) (z : PointImpl E.K F), IsTranscendenceBasis ℚ E.y →
  (∀ i j, D i (E.y j) = if i = j then 1 else 0) → E.FamImpl g x → AlgOfSizeCondition (G g) E.y z →
    (∀ a l, z.val (D a (x l) / x l) = z.val (D a (x l)) / z.val (x l)) ∧
    (∀ a, DerivationPderivCondition g (z.val ∘ x) fun l => z.val (D a (x l))) ∧
      ValuationIdentityElimCondition g (G g) (z.val ∘ x) fun a l => z.val (D a (x l))

def EtaleCoordinatesNumberFieldCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (J : ℝ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F)
  (α : ι → Fin (finrank ℚ F + 1) → X.ι), X.DisjointSubgroupEquivCondition G g J → card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) →
  (∀ l k, X.z.val (X.w (α l k)) = (minpoly ℚ (x l)).coeff k) → ArithmeticCondition_193 g (G g) (J / (g + 1)) x

def NumberFieldFinrankCondition_286 : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
  (finrank ℚ F ≤ g → ht x ≤ g → Exceptional (G g) fun _ : Fin 1 => x) ∧
    ((Exceptional g fun _ : Fin 1 => x) → ht x ≤ G g)

def NumberFieldFinrankCondition_22 : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (a : F), finrank ℚ F ≤ g → a ≠ 0 → a ≠ 1 →
  logHeight₁ a ≤ (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), PairForm.normFinrank w) + Real.log |(discr F : ℝ)| +
    logHeight₁ a / (g + 1) + G g

def DualConditionLiftCondition_7 : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6 → EtaleCoordinatesChartCondition
def LiftCondition_227 : Prop := NumberFieldFinitePlaceCondition_4 → NumberFieldPrimesCondition_5
def LiftCondition_220 : Prop := MatrixCastAddCondition → UltrafilterLogDerivatives.PlaceDeterminants.NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G →
  SizedCharZeroCondition G → EtaleCoordinatesRowCondition G'
def LiftCondition_217 : Prop := EtaleCoordinatesValuationCondition → EffectiveLogDerivatives.PlaceDeterminants.LogCardCondition_2 → NumberFieldFinrankCondition_45 → ∀ G G', Lift G G' →
  DerivationValuationCondition G → EtaleCoordinatesRowCondition G → EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesPrimesCondition G → EtaleCoordinatesPrimesCondition_11 G'
def LiftHeightTransferCondition_11 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  SizeCalculus.MatrixMvPolynomialCondition_2 G → DerivationPointCondition G'
def LiftHeightTransferCondition_10 : Prop := EtaleCoordinatesValuationCondition → EtaleCoordinatesChartCondition → NumberFieldPrimesCondition_5 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G →
  EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition G → HeightTransferImpl.EtaleCoordinatesCharZeroCondition_3 G → EtaleCoordinatesPrimesCondition_11 G → DerivationPointCondition G → EtaleCoordinatesNumberFieldCondition G'
def LiftLangCondition_6 : Prop := EffectiveLogDerivatives.mvPolynomialMatrix.NumberFieldMinpolyCondition → ∀ G G', Lift G G' → LangImpl.NumberFieldPolynomialCondition G → NumberFieldFinrankCondition_286 G'
def DualConditionCondition_2 : Prop := TopologicalSpaceENNRealCondition.EtaleCoordinatesCondition_7 → EffectiveLogDerivatives.mvPolynomialMatrix.NumberFieldMinpolyCondition → ∀ G H G', ValuationCondition G → (∀ b, G b ≤ H b) →
  Lift H G' → EtaleCoordinatesCardCondition G H → EtaleCoordinatesNumberFieldCondition G → NumberFieldFinrankCondition_286 H → NumberFieldCardCondition_19 G'
def LiftCondition_229 : Prop := NumberFieldFinitePlaceCondition_4 → ∀ G G', Lift G G' → NumberFieldFinrankCondition_286 G → NumberFieldCardCondition_19 G → NumberFieldCardCondition_17 G'
def PointConditionCondition_7 : Prop := NumberFieldFinitePlaceCondition_4 → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → NumberFieldCardCondition_17 G → MvPolynomialCardCondition_37 G'
def ModelConditionCondition_18 : Prop := NumberFieldFinitePlaceCondition_4 → NumberFieldFinitePlaceCondition_2 → ∀ G, NumberFieldCardCondition_19 G → MvPolynomialCardCondition_32 G
def LiftCondition_222 : Prop := ∀ G G', Lift G G' → NumberFieldCardCondition_17 G → NumberFieldFinrankCondition_22 G'

structure BirationalData : Prop where
  absolute : DualConditionLiftCondition_7
  detEqMatrix_2 : MatrixCastAddCondition
  absoluteInProof_2 : NumberFieldFinrankCondition_45
  submoduleInProof_303 : LiftCondition_227
  hoverSubmodule : NumberFieldFinitePlaceCondition_2
  lifts : LiftCondition_220
  pole : LiftCondition_217
  pderivInProof : LiftHeightTransferCondition_11
  deep : LiftHeightTransferCondition_10
  low : LiftLangCondition_6
  expansionInProof : DualConditionCondition_2
  tautological : LiftCondition_229
  absoluteInProof : PointConditionCondition_7
  tensor : ModelConditionCondition_18

theorem jumpGt {G : ℕ → ℕ} (s : BirationalData) (k : DualDualConditionExpansionData) (l : MonoValuesLiftExpansionData) (g : LevelAdjoinHeightExpansionData) (h₀ : ValuationCondition G)
    (hGGIndepHspanHsize : ChainLiftValidData G WeakLocalAdjoinLangData) : ChainLiftValidData (jump^[4] G) fun H =>
      NumberFieldCardCondition_19 H ∧ NumberFieldCardCondition_17 H ∧ MvPolynomialCardCondition_37 H ∧ MvPolynomialCardCondition_32 H := by
  have t : ChainLiftValidData G^[99 ^ 0] WeakLocalAdjoinLangData := hGGIndepHspanHsize
  have h₁ := h₀.jumpImpl
  have h₃ := h₁.jumpImpl.jumpImpl
  have li := h₀.liftInProof_3 0 fun _ h => s.lifts s.detEqMatrix_2 k.maximalIdealEqLog _ _ h (t.at h₀ 0).valuationConditionIff.1.1 (t.at h₀ 0).valuationConditionIff.2.1
    (t.at h₀ 0).valuationConditionIff.1.2.2.2.2.2.1
  have ta := h₀.liftInProof_3 0 fun _ h => s.pderivInProof k.mulIdentity_31 k.ext _ _ h (t.at h₀ 0).valuationConditionIff.1.1 (t.at h₀ 0).valuationConditionIff.1.2.1
  have lo := h₀.liftInProof_3 0 fun _ h => s.low g.minpoly _ _ h (t.at h₀ 0).weak.encardInProof
  have evalIdentity_4 := h₀.liftInProof_3 1 fun _ h => s.pole l.mono l.level s.absoluteInProof_2 _ _ h (t.at h₀ 1).valuationConditionIff.2.1 (li.at h₀ 1)
    (t.at h₀ 1).pole
  have de := h₀.liftInProof_3 2 fun _ h => s.deep l.mono (s.absolute k.dual k.ext k.expansion) (s.submoduleInProof_303 k.above) _ _ h
    (t.at h₀ 2).valuationConditionIff.1.1 (t.at h₀ 2).valuationConditionIff.2.1 (t.at h₀ 2).valuationConditionIff.2.2.2.2.2.2.2.2.2.2.2.2.1
    (t.at h₀ 2).valuationConditionIff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (evalIdentity_4.at h₀ 2) (ta.at h₀ 2)
  replace lo := ((lo.next h₀).next h₁).next h₁.jumpImpl
  have t₃ := ((t.next h₀).next h₁).next h₁.jumpImpl
  have d := h₃.liftInProof_3 0 fun _ h => s.expansionInProof g.base g.minpoly _ _ _ h₁
    (fun b => (h₁.xLeJump b).trans (h₁.jumpImpl.xLeJump b)) h (((t.next h₀).at h₁ 0).adjoin h₁ _ fun _ => le_rfl)
    ((de.next h₀).at h₁ 0) (lo.at h₃ 0)
  have u := h₃.liftInProof_3 1 fun _ h => s.tautological k.above _ _ h (lo.at h₃ 1) (d.at h₃ 1)
  have c := h₃.liftInProof_3 2 fun _ h => s.absoluteInProof k.above _ _ h (t₃.at h₃ 2).valuationConditionIff.1.2.2.1 (u.at h₃ 2)
  exact fun H le => ⟨(d.next h₃) H le, (u.next h₃) H le, (c.next h₃) H le,
    s.tensor k.above s.hoverSubmodule _ ((d.next h₃) H le)⟩

theorem explicitInequalities (s : BirationalData) (k : DualDualConditionExpansionData) (l : MonoValuesLiftExpansionData) (g : LevelAdjoinHeightExpansionData) (j : ComputableJumpCondition) (e : ValuationConditionJumpAckCondition) :
    ExplicitInequalitiesImpl :=
  have c : ∀ G : ℕ → ℕ, Computable G → Computable (jump^[4] G) := fun _ h => j _ (j _ (j _ (j _ h)))
  ⟨c _ e.2.1, jumpGt s k l g e.1 e.2.2 const fun _ => Nat.le_refl _⟩

end Arithmetic.TangentVectorBounds
