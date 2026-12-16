import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.BinaryPolynomial
import P.EllipticTranscendence.UnlikelyIntersections.SubNatAdd
import P.EllipticTranscendence.UnlikelyIntersections.Std
import P.EllipticTranscendence.UnlikelyIntersections.Derivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SubmoduleDimCondition

open Filter NumberField IsDedekindDomain JInvariantUnlikelyIntersections IsogenyEstimates DimFinrankCondition_2
open UnlikelyIntersections.Z (hyp subringInProof_2 IooCarrier IntermediateFieldFiniteDimensional_10)

noncomputable section

structure Base : Prop where
  b1Impl : B1Impl
  b2Impl : B2Impl
  b3Impl : MatrixDetCondition
  b4Impl : MvPowerSeriesMonomialCondition
  pointSubmoduleLePow : IntermediateFieldFiniteDimensional_3
  phiInProof : SubmoduleSpanCondition_5
  phiInProof_2 : MvPowerSeriesSliceCondition
  ext : PtsMatrixCondition
  res : MvPolynomialExpCondition
  axImpl : CharZeroIsAlgClosedCondition_10
  p1 : colIdentityMemValuationSubring
  p2 : BinaryPolynomialImpl
  p3Impl : subIff
  primrecGtPair : ModelSpecCondition
  baseInProof : logLeFinrank_2
  zMod_4 : DimFinrankCondition_2.MatrixMvPolynomialCondition_3
  hboundaryEq : DimFinrankCondition_2.MvPolynomialTotalDegreeCondition_10
  t2 : DimFinrankCondition_2.T2Impl
  t3Impl : DimFinrankCondition_2.SpanBoundArithmeticActionCondition

open Classical in
def submoduleInProof_622 {α : Type} (FrameElimCondition : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, FrameElimCondition i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def submoduleInProof_384 {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := submoduleInProof_622 (fun i => i ∈ T) fun i k => i = k

def submoduleInProof_494 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleInProof_622 (fun i => IsCMImpl (x i)) fun i k => ∃ N, DiscriminantCondition N (x i) (x k)

def submoduleInProof_555 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleInProof_622 (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, DiscriminantCondition N (x i) (x k)

def PhiCondition_4 {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, DiscriminantCondition N (x m i) (x m k)

def submoduleInProof_596 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleInProof_622 (fun i => ∃ c, IsCMImpl c ∧ ∀ᶠ m in hyp, x m i = c) (PhiCondition_4 x)

def submoduleInProof_575 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleInProof_622 (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (PhiCondition_4 x)

def ofRealIdentity {α : Type} (x : α → AlgebraicNumbersImpl) : α → ℂ := fun i => (x i : ℂ)

def degreeOfEqMinpoly {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def logLeSubmodule {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) (m : ℕ) : ℕ := ringHomEqSupport (degreeOfEqMinpoly x y m) + 2
def evalIdentity_22 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) (m : ℕ) : ℝ := evalIdentity_7 (x m) + evalIdentity_7 (y m)

def AlgebraicNumbersSubgroupCondition_4 (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), (∀ m, subgroupInProof_19 (y m)) → submoduleInProof_596 (fun m => ofRealIdentity (x m)) = ⊥ →
    submoduleInProof_308 y = ⊥ → ∀ᶠ m in hyp, finrankInProof_8 (submoduleInProof_494 (ofRealIdentity (x m))) + finrankInProof_8 (submoduleRatFunc (y m)) ≤ aevalLeMul ℚ (mulEqDiagonal (degreeOfEqMinpoly x y))

def UnivLinearIndependentCondition {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, aevalLeMul ℚ (mulEqDiagonal (degreeOfEqMinpoly x y)) + T.card + k <
      aevalLeMul ℚ (mulEqDiagonal (degreeOfEqMinpoly (fun m (i : T) => x m i) fun m => finrankEqSubmodule b (y m))) + finrankInProof_8 (submoduleInProof_384 T ⊔ submoduleInProof_494 (ofRealIdentity (x m))) +
        finrankInProof_8 (Submodule.span ℤ (Set.range b) ⊔ submoduleRatFunc (y m))

def SubgroupSubmoduleCondition_7 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  0 < a + n ∧ (∀ m, subgroupInProof_19 (y m)) ∧ submoduleInProof_596 (fun m => ofRealIdentity (x m)) = ⊥ ∧ submoduleInProof_308 y = ⊥ ∧ UnivLinearIndependentCondition x y

def PhiCondition_3 : Prop := ∃ c κ : ℝ, IntermediateFieldFiniteDimensional_10 c κ

open Classical in
def submoduleMatrix : Prop :=
  ∀ (α : Type) [Fintype α] (FrameElimCondition : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → FrameElimCondition i → FrameElimCondition k) →
    (∀ v : α → ℤ, v ∈ submoduleInProof_622 FrameElimCondition R ↔ ∀ i, ¬ FrameElimCondition i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ FrameElimCondition i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ FrameElimCondition i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ FrameElimCondition i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + finrankInProof_8 (submoduleInProof_622 FrameElimCondition R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ FrameElimCondition i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + finrankInProof_8 (submoduleInProof_622 FrameElimCondition R)) ∧
    ∀ T : Finset α, finrankInProof_8 (submoduleInProof_384 T) = T.card ∧
      submoduleInProof_384 T ⊔ submoduleInProof_622 FrameElimCondition R = submoduleInProof_622 (fun i => FrameElimCondition i ∨ ∃ k ∈ T, R k i) R ∧
      finrankInProof_8 (submoduleInProof_384 T ⊓ submoduleInProof_622 FrameElimCondition R) = finrankInProof_8 (submoduleInProof_622 (fun i : T => FrameElimCondition i) fun i k : T => R i k)

def submoduleMatrix_16 : Prop :=
  (∀ x : ℂ, DiscriminantCondition 1 x x) ∧ (∀ N x y, DiscriminantCondition N x y → DiscriminantCondition N y x ∧ 1 ≤ N ∧ (IsCMImpl x ↔ IsCMImpl y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, DiscriminantCondition N x y → DiscriminantCondition M y w → ∃ K ≤ N * M, DiscriminantCondition K x w) ∧
  (∀ N x, {y | DiscriminantCondition N x y}.Finite ∧ {y | DiscriminantCondition N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (IsCMImpl x ↔ ∃ N, 2 ≤ N ∧ DiscriminantCondition N x x) ∧ (IsCMImpl x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | DiscriminantCondition N x x}.Finite) ∧
  (∀ (σ : singleIdentityLeD) (x y : AlgebraicNumbersImpl) (N : ℕ), (DiscriminantCondition N (σ x : AlgebraicNumbersImpl) (σ y : AlgebraicNumbersImpl) ↔ DiscriminantCondition N x y) ∧
    (IsCMImpl (σ x : AlgebraicNumbersImpl) ↔ IsCMImpl x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (PhiCondition_4 x) ∧
    (∀ i k, PhiCondition_4 x i k → (∃ c, IsCMImpl c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, IsCMImpl c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, submoduleInProof_596 x ≤ submoduleInProof_494 (x m)) ∧ ∀ᶠ m in hyp, submoduleInProof_575 x ≤ submoduleInProof_555 (x m)

def MvPolynomialAevalCondition_5 : Prop :=
  ∃ (c : ℕ) (Φ : ℕ → MvPolynomial (Fin 2) ℤ), ∀ N, 1 ≤ N → IsogenyEstimates.G.EncArrTopEncData (Φ N) ((N + 1) ^ c) ∧
    (∀ x y : ℂ, MvPolynomial.aeval ![x, y] (Φ N) = 0 ↔ DiscriminantCondition N x y) ∧
    ∀ (E : Type) [Field E] [CharZero E] (u v : E), MvPolynomial.aeval ![u, v] (Φ N) = 0 →
      IsAlgebraic (IntermediateField.adjoin ℚ {u}) v

def onePoint_2 : Prop :=
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (P : ι → E) (c : κ → E),
    (∀ l, c l ∈ IntermediateField.adjoin ℚ (Set.range P)) →
    (∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range p)) (c l)) →
      aevalLeMul C (Sum.elim p P) + aevalLeMul ℚ c ≤ aevalLeMul C p + aevalLeMul ℚ P) ∧
  ∀ (E E' α ι τ κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype α] [Fintype ι]
    [Fintype τ] [Fintype κ] (x : α → E) (y : ι → E) (x' : α → E') (y' : ι → E') (f : τ → α)
    (b : κ → ι → ℤ), subgroupInProof_19 y → subgroupInProof_19 y' → (∀ G : MvPolynomial (α ⊕ ι) ℤ,
      MvPolynomial.aeval (Sum.elim x y) G = 0 ↔ MvPolynomial.aeval (Sum.elim x' y') G = 0) →
      aevalLeMul ℚ (Sum.elim (x ∘ f) (finrankEqSubmodule b y)) = aevalLeMul ℚ (Sum.elim (x' ∘ f) (finrankEqSubmodule b y')) ∧
        aevalLeMul ℚ (Sum.elim x y) = aevalLeMul ℚ (Sum.elim x' y')

def AlgebraicNumbersIsCMCondition_2 : Prop :=
  (PhiCondition_3 → ∃ j : ℕ, ∀ (ι : Type) [Fintype ι] (P : ι → AlgebraicNumbersImpl) (i k : ι),
    (∀ N, ¬ IsCMImpl (P i) → DiscriminantCondition N (P i) (P k) → N ≤ (ringHomEqSupport P + 2) ^ j) ∧
    (IsCMImpl (P i) → affineHeightImpl (P i) ≤ ((ringHomEqSupport P : ℝ) + 2) ^ j ∧ ∃ N, 2 ≤ N ∧ N ≤ (ringHomEqSupport P + 2) ^ j ∧ DiscriminantCondition N (P i) (P i))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (l : F), l ≠ 0 → l ≠ 1 →
    affineHeightImpl (UnlikelyIntersections.S.symInProof l) ≤ 20 * (affineHeightImpl l + 1) ∧ affineHeightImpl l ≤ 100 * (affineHeightImpl (UnlikelyIntersections.S.symInProof l) + 1)

def U0Impl : Prop := NumberFieldFinrankCondition_114 → PhiCondition_3

def BaseOnePointCondition : Prop := Base → onePoint_2
def BaseSubmoduleMatrixCondition_18 : Prop := Base → submoduleMatrix_16 → MvPolynomialAevalCondition_5 → AlgebraicNumbersIsCMCondition_2
def BaseCondition_10 : Prop := Base → U0Impl

def IsAlgClosedCharZeroCondition_31 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (t P Q R : τ → F) (η : ι → F) (c : L → ι → C)
      (w : L → F), (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) → subgroupInProof_19 η →
      (∀ lam : L → C, (∑ l, lam l • c l) ∈ mvPolynomialEqAlgebraMap_10 C (submoduleInProof_411 C η) → lam = 0) →
      (∀ l, D (w l) = ∑ i, c l i • (D (η i) / η i)) → (Nonempty τ ∨ ∃ i, D (η i) ≠ 0) →
      Fintype.card τ + Fintype.card L + 1 ≤ aevalLeMul C (Sum.elim t w) + aevalLeMul C (Sum.elim (UnlikelyIntersections.jInvariant Q R) η) ∨
        ∃ i k : τ, i ≠ k ∧ UnlikelyIntersections.setTrdeg C ({t i, t k} : Set F) ≤ 1 ∧
          UnlikelyIntersections.setTrdeg C ({UnlikelyIntersections.jInvariant Q R i, UnlikelyIntersections.jInvariant Q R k} : Set F) ≤ 1

instance instIsDomainInProof : IsDomain subringInProof_2 := UnlikelyIntersections.Z.CoeCoeRingHomEqOnOfDerivEqTheory.letINontrivial

abbrev subalgebraInProof_6 : Type := FractionRing subringInProof_2

def toM {κ : Type} (f : κ → subringInProof_2) : κ → subalgebraInProof_6 := fun i => algebraMap subringInProof_2 subalgebraInProof_6 (f i)

def CsImpl (f : subringInProof_2) : Prop := ∃ c : ℂ, ∀ s : IooCarrier, (f : IooCarrier → ℂ) s = c

def IooCarrierCondition {α ι : Type} (z x : α → subringInProof_2) (w η : ι → subringInProof_2) : Prop :=
  (∀ i (s : IooCarrier), 0 < ((z i : IooCarrier → ℂ) s).im ∧ (x i : IooCarrier → ℂ) s = UnlikelyIntersections.upperHalfPlaneOfComplex ((z i : IooCarrier → ℂ) s)) ∧
    ∀ j (s : IooCarrier), (η j : IooCarrier → ℂ) s = UnlikelyIntersections.F.eeImpl ((w j : IooCarrier → ℂ) s)

def LamCondition_31 : Prop :=
  ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (z x : ℕ → τ → subringInProof_2) (w η : ℕ → ι → subringInProof_2)
    (c : L → ι → ℤ), (∀ᶠ m in hyp, IooCarrierCondition (z m) (x m) (w m) (η m) ∧ ∀ i, ¬ CsImpl (z m i)) →
    (∀ i k N, i ≠ k → ¬ ∀ᶠ m in hyp, ∀ s : IooCarrier, DiscriminantCondition N ((x m i : IooCarrier → ℂ) s) ((x m k : IooCarrier → ℂ) s)) →
    (∀ lam : L → ℤ, (∀ᶠ m in hyp, CsImpl (∑ j, (∑ l, lam l * c l j) • w m j)) → lam = 0) →
    (Nonempty τ ∨ ∃ j, ∀ᶠ m in hyp, ¬ CsImpl (w m j)) →
      Fintype.card τ + Fintype.card L + 1 ≤
        letIAlgS ℂ (fun m => toM (Sum.elim (z m) fun l => ∑ j, c l j • w m j)) +
          letIAlgS ℂ (fun m => toM (Sum.elim (x m) (η m)))

def SubgroupAlgebraicIndependent : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : α → ℂ) (y : ι → ℂ) (I : Finset (α ⊕ ι)), subgroupInProof_19 y →
    AlgebraicIndependent AlgebraicNumbersImpl (fun i : I => Sum.elim ξ y i) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin AlgebraicNumbersImpl (Set.range fun i : I => Sum.elim ξ y i))
      (Sum.elim ξ y i)) →
    ∃ (z x : α → subringInProof_2) (w η : ι → subringInProof_2), IooCarrierCondition z x w η ∧
      (∀ G : MvPolynomial (α ⊕ ι) AlgebraicNumbersImpl, (∀ s : IooCarrier, MvPolynomial.aeval
        (fun i => ((Sum.elim x η i : subringInProof_2) : IooCarrier → ℂ) s) G = 0) ↔ MvPolynomial.aeval (Sum.elim ξ y) G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : IooCarrier, ((Sum.elim z w i : subringInProof_2) : IooCarrier → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      (∀ i, CsImpl (z i) ↔ IsAlgebraic ℚ (ξ i)) ∧ ∀ b : ι → ℤ, CsImpl (∑ j, b j • w j) ↔ b ∈ submoduleInProof_411 AlgebraicNumbersImpl y

def SubgroupSubmoduleCondition_2 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, subgroupInProof_19 (η m)) →
    ∀ᶠ m in hyp, finrankInProof_8 (submoduleInProof_555 (ξ m)) + finrankInProof_8 (submoduleInProof_411 AlgebraicNumbersImpl (η m)) + aevalLeMul AlgebraicNumbersImpl (degreeOfEqMinpoly ξ η m) ≤
      finrankInProof_8 (submoduleInProof_575 ξ) + finrankInProof_8 (submoduleInProof_232 AlgebraicNumbersImpl η) + letIAlgS AlgebraicNumbersImpl (degreeOfEqMinpoly ξ η)

def BaseLamConditionCondition_2 : Prop := Base → IsAlgClosedCharZeroCondition_31
def BaseLamConditionCondition : Prop := Base → IsAlgClosedCharZeroCondition_31 → LamCondition_31
def BaseSubmoduleMatrixCondition_8 : Prop := Base → SubgroupAlgebraicIndependent
def BaseSubmoduleMatrixCondition_13 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → MvPolynomialAevalCondition_5 → LamCondition_31 → SubgroupAlgebraicIndependent → SubgroupSubmoduleCondition_2

def M1Impl : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), (∀ a' n', a' + n' < a + n → AlgebraicNumbersSubgroupCondition_4 a' n') →
    (∀ m, subgroupInProof_19 (y m)) → submoduleInProof_596 (fun m => ofRealIdentity (x m)) = ⊥ → submoduleInProof_308 y = ⊥ →
    (∀ᶠ m in hyp, aevalLeMul ℚ (mulEqDiagonal (degreeOfEqMinpoly x y)) < finrankInProof_8 (submoduleInProof_494 (ofRealIdentity (x m))) + finrankInProof_8 (submoduleRatFunc (y m))) → SubgroupSubmoduleCondition_7 x y

def AlgebraicNumbersIsCMCondition : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), SubgroupSubmoduleCondition_7 x y →
    (∀ σ : ℕ → singleIdentityLeD, SubgroupSubmoduleCondition_7 (fun m => cjImpl (σ m) (x m)) fun m => cjImpl (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, SubmoduleSubringIdentityCondition (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, IsCMImpl (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, DiscriminantCondition N (x m l) (x m l')) ∧
    ∀ inlInr_2 : ℕ, ∀ᶠ m in hyp, ∀ l l' N, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N (ofRealIdentity (x m)) l l' → inlInr_2 < N

def M3Impl : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), SubgroupSubmoduleCondition_7 x y →
    ∀ B : Submodule ℤ (Fin n → ℤ), finrankInProof_8 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin a ⊕ Fin k) ℤ), (∀ l, b l ∈ B) ∧
      (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (Sum.elim (x m) (finrankEqSubmodule b (y m))) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (Sum.elim (x m) (finrankEqSubmodule b (y m))) (g i) * aevalEqZero (α i) (y m) = 0

def BaseSubmoduleMatrixCondition : Prop := Base → submoduleMatrix → submoduleMatrix_16 → M1Impl
def BaseSubmoduleMatrixCondition_11 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → onePoint_2 → AlgebraicNumbersIsCMCondition
def BaseSubmoduleMatrixCondition_9 : Prop := Base → submoduleMatrix → onePoint_2 → M3Impl

def IsCMCondition {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ IsCMImpl (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, DiscriminantCondition N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ IsCMImpl (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, DiscriminantCondition N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def MvPolynomialAlgebraicNumbers_3 {a n : ℕ} (x : Fin a → AlgebraicNumbersImpl) (y : Fin n → AlgebraicNumbersImpl) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) AlgebraicNumbersImpl, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < aevalLeMul AlgebraicNumbersImpl (Sum.elim ξ η) ∧
  finrankInProof_8 (submoduleInProof_384 (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ submoduleInProof_494 (ofRealIdentity x)) + finrankInProof_8 (submoduleInProof_411 AlgebraicNumbersImpl η ⊔ submoduleRatFunc y) ≤
    finrankInProof_8 (submoduleInProof_555 ξ) + finrankInProof_8 (submoduleInProof_411 AlgebraicNumbersImpl η) + aevalLeMul AlgebraicNumbersImpl (Sum.elim ξ η)

def C2Impl : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (subgroupInProof_8 : Finset (MvPolynomial (UnlikelyIntersections.ModelPointCounting.ZetaCarrier a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : UnlikelyIntersections.ModelPointCounting.ZetaCarrier a n → ℂ)
    (x : Fin a → AlgebraicNumbersImpl) (y : Fin n → AlgebraicNumbersImpl), UnlikelyIntersections.ModelPointCounting.AnalyticAtSubgroupCondition pp subgroupInProof_8 b p → UnlikelyIntersections.ModelPointCounting.detNeAlgebraMap p = Sum.elim (ofRealIdentity x) (ofRealIdentity y) →
    IsCMCondition pp T (ofRealIdentity x) → (∀ v ∈ submoduleRatFunc y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), subgroupInProof_19 η ∧ (∀ G ∈ subgroupInProof_8, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        MvPolynomialAlgebraicNumbers_3 x y ξ η

def MvPolynomialAlgebraicNumbers : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (subgroupInProof_8 : Finset (MvPolynomial (UnlikelyIntersections.ModelPointCounting.ZetaCarrier a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → AlgebraicNumbersImpl)
    (y : Fin n → AlgebraicNumbersImpl), 2 ≤ S → subgroupInProof_19 y → ringHomEqSupport (Sum.elim x y) ≤ S → evalIdentity_7 x + evalIdentity_7 y ≤ S →
    (∀ e, ∃ N ≤ S, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N (ofRealIdentity x) (pp e).1 (pp e).2) → (∀ l, aevalEqZero (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ subgroupInProof_8, MvPolynomial.eval (Sum.elim (ofRealIdentity x) (ofRealIdentity y)) G = 0) →
      ∃ ζ : UnlikelyIntersections.ModelPointCounting.ZetaCarrier a n → ℂ, UnlikelyIntersections.ModelPointCounting.detNeAlgebraMap ζ = Sum.elim (ofRealIdentity x) (ofRealIdentity y) ∧
        ∃ d : UnlikelyIntersections.ModelPointCounting.ZetaCarrier_3 c c' → ℤ, UnlikelyIntersections.ModelPointCounting.SubgroupMatrixCondition pp subgroupInProof_8 ((S : ℝ) ^ j) b d ζ

def SubgroupMvPolynomialCondition_16 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  ∃ (σ : ℕ → singleIdentityLeD) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, subgroupInProof_19 (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (degreeOfEqMinpoly x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (degreeOfEqMinpoly ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, MvPolynomialAlgebraicNumbers_3 (cjImpl (σ m) (x m)) (cjImpl (σ m) (y m)) (ξ m) (η m)

def fEqFinrank : Prop :=
  PhiCondition_3 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), SubgroupSubmoduleCondition_7 x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, evalIdentity_22 x y m ≤ (logLeSubmodule x y m : ℝ) ^ j) → SubgroupMvPolynomialCondition_16 x y

def logHeightDistinct : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), SubgroupSubmoduleCondition_7 x y → SubgroupMvPolynomialCondition_16 x y → False

def BaseSubmoduleMatrixCondition_14 : Prop := Base → submoduleMatrix_16 → MvPolynomialAlgebraicNumbers
def BaseSubmoduleMatrixCondition_6 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → MvPolynomialAevalCondition_5 → LamCondition_31 → C2Impl
def BaseSubmoduleMatrixCondition_7 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → AlgebraicNumbersIsCMCondition_2 → AlgebraicNumbersIsCMCondition → MvPolynomialAlgebraicNumbers → C2Impl → UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_6 → fEqFinrank
def BaseSubmoduleMatrixCondition_2 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → onePoint_2 → MvPolynomialAevalCondition_5 → AlgebraicNumbersIsCMCondition → SubgroupSubmoduleCondition_2 → logHeightDistinct

def AlgebraicNumbersSubgroupCondition_2 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → AlgebraicNumbersImpl) (y : ℕ → ι → AlgebraicNumbersImpl) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, subgroupInProof_19 (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, subgroupInProof_19 (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (mulEqDiagonal (degreeOfEqMinpoly ξ η)) G = 0 ↔ MvPolynomial.aeval (mulEqDiagonal (degreeOfEqMinpoly x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (aevalEqZero b (y m) = 1 → aevalEqZero b (η m) = 1) ∧ (b ∈ submoduleInProof_411 AlgebraicNumbersImpl (η m) → affineHeightImpl (aevalEqZero b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (DiscriminantCondition N (x m i) (x m k) ↔ DiscriminantCondition N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → affineHeightImpl (x m i) ≤ (X m : ℝ) ^ j'

def AlgebraicNumbersProjCondition : Prop :=
  PhiCondition_3 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → singleIdentityLeD), SubgroupSubmoduleCondition_7 x y → Proj y (logLeSubmodule x y) A →
    (∀ k m, finrankEqSubmodule (A m) (cjImpl (σ k m) (y m)) = finrankEqSubmodule (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        AffineHeightCondition_2 (logLeSubmodule x y) (fun k m => cjImpl (σ k m) (y m)) i r φ j m (cjImpl (σ i m) (y m)) ∧
        ∀ l, affineHeightImpl (x m l) ≤ (logLeSubmodule x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, DiscriminantCondition N (σ k m (x m l') : AlgebraicNumbersImpl) (σ i m (x m l) : AlgebraicNumbersImpl)

def AlgebraicNumbersProjCondition_3 : Prop :=
  PhiCondition_3 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) (A : ℕ → Fin n → Fin n → ℤ), SubgroupSubmoduleCondition_7 x y →
    Proj y (logLeSubmodule x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : singleIdentityLeD → Fin (t0 + 1), ∀ σ τ : singleIdentityLeD,
      finrankEqSubmodule (A m) (cjImpl σ (y m)) = finrankEqSubmodule (A m) (y m) → finrankEqSubmodule (A m) (cjImpl τ (y m)) = finrankEqSubmodule (A m) (y m) → cl σ = cl τ →
        (∀ l, affineHeightImpl (σ (y m l) / τ (y m l)) ≤ (logLeSubmodule x y m : ℝ) ^ j) ∧
          ∀ l, affineHeightImpl (x m l) ≤ (logLeSubmodule x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def algebraicNumbers_18 {a n : ℕ} (x : Fin a → AlgebraicNumbersImpl) (y u : Fin n → AlgebraicNumbersImpl) (Y : ℝ) : Set (Fin a ⊕ Fin n → AlgebraicNumbersImpl) :=
  (fun σ => cjImpl σ (Sum.elim x y)) ''
    {σ | σ ∈ submoduleMatrix_2 y u Y ∧ ∀ (τ : singleIdentityLeD) (l : Fin a), affineHeightImpl (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def AlgebraicNumbersProjCondition_2 : Prop :=
  PhiCondition_3 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) (A : ℕ → Fin n → Fin n → ℤ), SubgroupSubmoduleCondition_7 x y →
    Proj y (logLeSubmodule x y) A → ∃ μ j0Impl : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (logLeSubmodule x y m : ℝ) ^ j0Impl ≤ Y →
      (algebraicNumbers_18 (x m) (y m) (finrankEqSubmodule (A m) (y m)) Y).ncard ≤ μ

def BaseSubmoduleMatrixCondition_5 : Prop := Base → submoduleMatrix_16 → MvPolynomialAevalCondition_5 → AlgebraicNumbersSubgroupCondition_2
def BaseSubmoduleMatrixCondition_10 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → onePoint_2 → AlgebraicNumbersIsCMCondition_2 → MvPolynomialAevalCondition_5 → SubgroupSubmoduleCondition_2 → AlgebraicNumbersIsCMCondition → AlgebraicNumbersSubgroupCondition_2 → AlgebraicNumbersProjCondition
def BaseSubmoduleMatrixCondition_12 : Prop := Base → submoduleMatrix_16 → AlgebraicNumbersProjCondition → AlgebraicNumbersProjCondition_3
def BaseCondition_5 : Prop := Base → M3Impl → AlgebraicNumbersProjCondition_3 → AlgebraicNumbersProjCondition_2

def LamAlgebraicNumbersCondition : Prop :=
  ∀ subalgebraInProof_15 : ℕ, 1024 ≤ subalgebraInProof_15 → ∃ M : ℕ, ∀ (lam x' : AlgebraicNumbersImpl) (N : ℕ), lam ≠ 0 → lam ≠ 1 →
    ¬ IsCMImpl (UnlikelyIntersections.S.symInProof lam : AlgebraicNumbersImpl) → DiscriminantCondition N (UnlikelyIntersections.S.symInProof lam : AlgebraicNumbersImpl) x' → (M : ℝ) < affineHeightImpl lam → M < N →
    ∃ ZsImpl : Finset AlgebraicNumbersImpl, ∀ (submoduleInProof : Type) [Field submoduleInProof] [NumberField submoduleInProof] [IsGalois ℚ submoduleInProof] (φ : submoduleInProof →+* AlgebraicNumbersImpl)
      (K : IntermediateField ℚ submoduleInProof) (l l' : K) (μ : ℕ) (H : Subgroup (submoduleInProof ≃ₐ[ℚ] submoduleInProof)),
      (∀ z ∈ ZsImpl, z ∈ Set.range φ) → φ l = lam → φ l' = x' → K.fixingSubgroup ≤ H →
      K.fixingSubgroup.relIndex H ≤ μ → ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ T, v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 ∧
          (∃ p : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ 6 * N ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
          ∃ w : HeightOneSpectrum (𝓞 submoduleInProof), w.asIdeal.LiesOver v.asIdeal ∧
            ∃ σ ∈ H, σ ∈ Ideal.inertia (submoduleInProof ≃ₐ[ℚ] submoduleInProof) w.asIdeal ∧ σ (l : submoduleInProof) ≠ (l : submoduleInProof)) →
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (μ : ℝ) ^ 2 *
          ((10 * (affineHeightImpl lam + 1) + 50 * Real.log (6 * N)) / subalgebraInProof_15 + M)

def NumberFieldIsCMCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (l l' : K) (N : ℕ), l ≠ 0 → l ≠ 1 →
    ¬ IsCMImpl (φ (UnlikelyIntersections.S.symInProof l)) → DiscriminantCondition N (φ (UnlikelyIntersections.S.symInProof l)) (φ l') →
      HeightOneSpectrumValuationCondition K ![l, 1 - l] (Real.log (2 * N) +
        24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (affineHeightImpl l + 1) + 20 * Real.log (2 * N)))

def SubmoduleNumberFieldCondition_3 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [NumberField submoduleInProof] [IsGalois ℚ submoduleInProof] (K : IntermediateField ℚ submoduleInProof) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (submoduleInProof ≃ₐ[ℚ] submoduleInProof)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 submoduleInProof),
      (p : 𝓞 submoduleInProof) ∈ w.asIdeal → Ideal.inertia (submoduleInProof ≃ₐ[ℚ] submoduleInProof) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 submoduleInProof), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (submoduleInProof ≃ₐ[ℚ] submoduleInProof) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      logNumberField_2 K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      logNumberField_2 K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def NumberFieldAlgebraicNumbersCondition_19 {a n : ℕ} (x : Fin a → AlgebraicNumbersImpl) (y : Fin n → AlgebraicNumbersImpl) (c : ℕ) (E1Impl E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* AlgebraicNumbersImpl) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * ringHomEqSupport (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ logNumberField_2 K1 ≤ E1Impl ∧
      logNumberField_2 K ≤ E ∧ HeightOneSpectrumValuationCondition K y' E ∧ ∀ l, affineHeightImpl (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ UnlikelyIntersections.S.symInProof lam = x' l ∧ HeightOneSpectrumValuationCondition K ![lam, 1 - lam] E

def AlgebraicNumbersSubgroupCondition : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ subalgebraInProof_15 : ℕ, 1024 ≤ subalgebraInProof_15 → ∃ M : ℕ, ∀ (IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 realInProof_175 subalgebraValuationSubring_2 : ℕ) (x : Fin a → AlgebraicNumbersImpl)
    (y : Fin n → AlgebraicNumbersImpl) (A : Fin n → Fin n → ℤ) (Y : ℝ), subgroupInProof_19 y → 1 ≤ IsNoetherianRingIsAlgebraicCondition → 1 ≤ valuationSubringInProof_4 → M ≤ realInProof_175 → (M : ℝ) ≤ Y →
    SubmoduleSubringIdentityCondition y (IsNoetherianRingIsAlgebraicCondition ^ (n * n)) → SubmoduleSubringIdentityCondition (finrankEqSubmodule A y) (valuationSubringInProof_4 ^ (n * n)) → (algebraicNumbers_18 x y (finrankEqSubmodule A y) Y).ncard ≤ μ →
    (∀ l, affineHeightImpl (x l) ≤ Y ∨ (¬ IsCMImpl (x l) ∧ ∃ l' N, realInProof_175 ≤ N ∧ N ≤ subalgebraValuationSubring_2 ∧ DiscriminantCondition N (x l) (x l'))) →
      NumberFieldAlgebraicNumbersCondition_19 x y c (((ringHomEqSupport (Sum.elim x y) : ℝ) + 2) ^ c * (Y + evalIdentity_7 (finrankEqSubmodule A y) / valuationSubringInProof_4 + subalgebraValuationSubring_2 + 1))
        (((ringHomEqSupport (Sum.elim x y) : ℝ) + 2) ^ c * (Y + evalIdentity_7 (finrankEqSubmodule A y) / valuationSubringInProof_4 + subalgebraValuationSubring_2 + 1) +
          c * (evalIdentity_7 x + evalIdentity_7 y) * (1 / IsNoetherianRingIsAlgebraicCondition + 1 / subalgebraInProof_15 + (realInProof_175 : ℝ) ^ (-(1 / 6 : ℝ))))

def EvalIdentityCondition_2 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (logLeSubmodule x y m : ℝ) ^ j < evalIdentity_22 x y m

def EvalIdentityCondition_3 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    NumberFieldAlgebraicNumbersCondition_19 (x m) (y m) c (evalIdentity_22 x y m / (logLeSubmodule x y m : ℝ) ^ j) (ε * evalIdentity_22 x y m)

def E1Impl : Prop :=
  PhiCondition_3 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), SubgroupSubmoduleCondition_7 x y → EvalIdentityCondition_2 x y → EvalIdentityCondition_3 x y
def AlgebraicNumbersCondition : Prop :=
  NumberFieldFinrankCondition_114 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbersImpl) (y : ℕ → Fin n → AlgebraicNumbersImpl), SubgroupSubmoduleCondition_7 x y → EvalIdentityCondition_2 x y → EvalIdentityCondition_3 x y → False

def BaseSubmoduleMatrixCondition_4 : Prop := Base → submoduleMatrix_16 → AlgebraicNumbersIsCMCondition_2 → LamAlgebraicNumbersCondition → NumberFieldIsCMCondition → SubmoduleNumberFieldCondition_3 → AlgebraicNumbersSubgroupCondition
def BaseCondition_7 : Prop := Base → AlgebraicNumbersIsCMCondition_2 → AlgebraicNumbersIsCMCondition → AlgebraicNumbersSubgroupCondition → AlgebraicNumbersProjCondition_2 → E1Impl
def BaseCondition_9 : Prop := Base → AlgebraicNumbersIsCMCondition_2 → M3Impl → AlgebraicNumbersCondition

theorem coreSize (u0 : U0Impl) (m1 : M1Impl) (c3Impl : fEqFinrank) (ofNatCond : logHeightDistinct) (e1 : E1Impl) (e2 : AlgebraicNumbersCondition) (h : NumberFieldFinrankCondition_114) (s : ℕ) :
    ∀ a n, a + n = s → AlgebraicNumbersSubgroupCondition_4 a n := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a n hs x y hy h0 h1
    by_contra hc
    have hb : SubgroupSubmoduleCondition_7 x y := m1 a n x y (fun a' n' hlt => ih _ (hs ▸ hlt) a' n' rfl) hy h0 h1
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hsmImpl : ∃ j : ℕ, ∀ᶠ m in hyp, evalIdentity_22 x y m ≤ (logLeSubmodule x y m : ℝ) ^ j
    · exact ofNatCond a n x y hb (c3Impl (u0 h) a n x y hb hsmImpl)
    · have hl : EvalIdentityCondition_2 x y := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hsmImpl ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h a n x y hb hl (e1 (u0 h) a n x y hb hl)

def AlgebraicNumbersSubgroupCondition_3 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → AlgebraicNumbersImpl) (y : ℕ → ι → AlgebraicNumbersImpl), (∀ m, subgroupInProof_19 (y m)) →
    ∀ᶠ m in hyp, finrankInProof_8 (submoduleInProof_494 (ofRealIdentity (x m))) + finrankInProof_8 (submoduleRatFunc (y m)) ≤
      finrankInProof_8 (submoduleInProof_596 fun m => ofRealIdentity (x m)) + finrankInProof_8 (submoduleInProof_308 y) + aevalLeMul ℚ (mulEqDiagonal (degreeOfEqMinpoly x y))

def SubgroupAlgebraicIndependent_2 : Prop :=
  ∀ (α ι κ : Type) [Fintype α] [Fintype ι] [Fintype κ] (x : ℕ → α → ℂ) (y : ℕ → ι → ℂ) (T : ℕ → κ → ℂ),
    (∀ m, subgroupInProof_19 (y m)) → (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      finrankInProof_8 (submoduleInProof_494 (x m)) + finrankInProof_8 (submoduleRatFunc (y m)) + Fintype.card κ ≤
        finrankInProof_8 (submoduleInProof_596 x) + finrankInProof_8 (submoduleInProof_308 y) + aevalLeMul ℚ (Sum.elim (mulEqDiagonal (degreeOfEqMinpoly x y)) (mulEqDiagonal T))

def submonoidInProof : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ mvPolynomialAeval_3 q,
    (∀ F : MvPolynomial (Fin (a + n)) AlgebraicNumbersImpl, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) F ∈ q) →
      subgroupInProof_19 (submoduleZMod_12 P) ∧ polynomialMvPolynomial_2 a n q = (a : ℤ) + n - finrankInProof_8 (submoduleInProof_494 (mvPolynomialGt_4 P)) - finrankInProof_8 (submoduleRatFunc (submoduleZMod_12 P)) - UnlikelyIntersections.trdegMvPolynomial q

def IdealMvPolynomialCondition_5 : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → polynomialMvPolynomial_2 a n q < polynomialMvPolynomial_2 a n p → ∃ F ∈ S, F ∈ q

def BaseSubmoduleMatrixCondition_15 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → (∀ a n, AlgebraicNumbersSubgroupCondition_4 a n) → AlgebraicNumbersSubgroupCondition_3
def BaseSubmoduleMatrixCondition_16 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → MvPolynomialAevalCondition_5 → AlgebraicNumbersSubgroupCondition_3 → SubgroupAlgebraicIndependent_2
def BaseSubmoduleMatrixCondition_17 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → MvPolynomialAevalCondition_5 → submonoidInProof
def BaseSubmoduleMatrixCondition_3 : Prop := Base → submoduleMatrix → submoduleMatrix_16 → MvPolynomialAevalCondition_5 → submonoidInProof → SubgroupAlgebraicIndependent_2 → IdealMvPolynomialCondition_5
def PhiCondition_2 : Prop := (NumberFieldFinrankCondition_114 → IdealMvPolynomialCondition_5) → IdealMvPolynomialCondition_25
def PhiCondition : Prop := IdealMvPolynomialCondition_25 → IdealMvPolynomialCondition_18

theorem hyperbolicGtAck (b : Base) (n1 : submoduleMatrix) (n2Impl : submoduleMatrix_16) (phi : MvPolynomialAevalCondition_5) (toNNRealSubmodule : BaseOnePointCondition) (powBoundInProof_3 : BaseSubmoduleMatrixCondition_18) (u0 : BaseCondition_10)
    (mulIdentity_62 : BaseLamConditionCondition_2) (phiInProof_6 : BaseLamConditionCondition) (constantCoeffEqAlgebraMap : BaseSubmoduleMatrixCondition_8) (wz : BaseSubmoduleMatrixCondition_13) (m1 : BaseSubmoduleMatrixCondition) (prodEqMul : BaseSubmoduleMatrixCondition_11) (maxLeMaxRightMap : BaseSubmoduleMatrixCondition_9)
    (c1 : BaseSubmoduleMatrixCondition_14) (c2 : BaseSubmoduleMatrixCondition_6) (c3Impl : BaseSubmoduleMatrixCondition_7) (ofNatCond : BaseSubmoduleMatrixCondition_2) (phiInProof_5 : UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_6) (baseInProof_11 : BaseSubmoduleMatrixCondition_5) (hideal : BaseSubmoduleMatrixCondition_10)
    (baseInProof_2 : BaseSubmoduleMatrixCondition_12) (baseInProof_4 : BaseCondition_5) (j1Impl : LamAlgebraicNumbersCondition) (j2Impl : NumberFieldIsCMCondition) (primrecGt : SubmoduleNumberFieldCondition_3) (mulVecAddMulVecSmul : BaseSubmoduleMatrixCondition_4) (e1 : BaseCondition_7) (e2 : BaseCondition_9)
    (mvPolynomialInProof : BaseSubmoduleMatrixCondition_15) (toSubringInProof : BaseSubmoduleMatrixCondition_16) (g1 : BaseSubmoduleMatrixCondition_17) (oneMemPow : BaseSubmoduleMatrixCondition_3) (hMap_156 : PhiCondition_2) (opt : PhiCondition) : IdealMvPolynomialCondition_25 ∧ IdealMvPolynomialCondition_18 := by
  have hPowBound_4 := toNNRealSubmodule b
  have extInProof_11 := powBoundInProof_3 b n2Impl phi
  have hMulIdentityIdentity_6 := phiInProof_6 b (mulIdentity_62 b)
  have conjInProof_6 := wz b n1 n2Impl phi hMulIdentityIdentity_6 (constantCoeffEqAlgebraMap b)
  have hM2 := prodEqMul b n1 n2Impl hPowBound_4
  have hM3 := maxLeMaxRightMap b n1 hPowBound_4
  have hHidealIdentity := baseInProof_4 b hM3 (baseInProof_2 b n2Impl (hideal b n1 n2Impl hPowBound_4 extInProof_11 phi conjInProof_6 hM2 (baseInProof_11 b n2Impl phi)))
  have hO : NumberFieldFinrankCondition_114 → IdealMvPolynomialCondition_5 := fun h => oneMemPow b n1 n2Impl phi (g1 b n1 n2Impl phi) (toSubringInProof b n1 n2Impl phi (mvPolynomialInProof b n1 n2Impl
    fun a n => coreSize (u0 b) (m1 b n1 n2Impl) (c3Impl b n1 n2Impl extInProof_11 hM2 (c1 b n2Impl) (c2 b n1 n2Impl phi hMulIdentityIdentity_6) phiInProof_5)
      (ofNatCond b n1 n2Impl hPowBound_4 phi hM2 conjInProof_6) (e1 b extInProof_11 hM2 (mulVecAddMulVecSmul b n2Impl extInProof_11 j1Impl j2Impl primrecGt) hHidealIdentity) (e2 b extInProof_11 hM3) h _ a n rfl))
  exact ⟨hMap_156 hO, opt (hMap_156 hO)⟩

end

end SubmoduleDimCondition
