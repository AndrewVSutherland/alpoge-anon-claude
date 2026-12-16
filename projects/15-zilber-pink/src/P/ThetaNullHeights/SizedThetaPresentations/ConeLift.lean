module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn
public import P.ThetaIntegralModels.KrullDimension.WeightedHomogeneousComponentHcomap
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}

def SubringMulVecCondition (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def FrameMatrixCondition_2 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  SubringMulVecCondition s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | SiegelImpl d.2} fun (o : Option (Option (arithmeticAbelianHeights g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * expInProof M d.2 (f i)

def MatrixSiegelCondition_26 (g M s : ℕ) : Prop := (∀ a : CharZeroDerivationRankGermData g M, FrameMatrixCondition_2 s M 1 fun τ => expInProof M τ a) ∧
  (∀ f : Frame g M, FrameMatrixCondition_2 s M (arithmeticAbelianHeights_2 g) fun τ => genFinsuppMembership M τ f) ∧
  (∀ E : Fin g → CharZeroDerivationRankGermData g M, FrameMatrixCondition_2 s M (g + 2) fun τ => matrixDet_5 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → CharZeroDerivationRankGermData g M),
    SubringMulVecCondition s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | SiegelImpl d.2.1}
      (Sum.elim (fun i d => d.1.1 * expInProof M d.2.1 (f i)) fun j d => d.1.2 * expInProof_2 M d.2.1 d.2.2 (c j))

def ArithmeticAbelianHeightsCondition_68 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → MatrixSiegelCondition_26 g M (G (g + M))

def ExpAlgebraMapCondition (P : GenRootAlgebraMapWeightedData g M) (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M)
    (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) : Prop :=
  ArithmeticAbelianHeightsCondition_9 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧ (expInProof_16 M σ₀).1 ≠ 0 ∧
    subalgebraOpens_6 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 →
      (x₂ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def ArithmeticAbelianHeightsCondition_13 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ SubalgebraOpensSubmoduleCondition g M ∧ TrdegCardCondition g M ∧
  SubalgebraOpensRangeCondition g M ∧ SubalgebraOpensLinearIndependent g M ∧ ExpIdealCondition g M ∧
    ∀ P : GenRootAlgebraMapWeightedData g M, ∃ σ₀ n₂, ExpAlgebraMapCondition P σ₀ n₂

def ArithmeticAbelianHeightsCondition_469 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → ArithmeticAbelianHeightsCondition_13 g M

def AlgebraicIndependentFamCondition {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (FieldCharZeroCharZeroQuotData.mk K τ y h).FamImpl s w

def encodeBound (T : ConeConeFrameData g M) : (T.cone.θ ⊕ T.cone.η) ⊕ CharZeroDerivationRankGermData g M → SubalgebraOpensCarrier g :=
  Sum.elim (fun l => fractionRingSubalgebraOpens g (T.ρ (X l))) (algebraMapSubalgebraOpens M)

def submoduleField_2 (g M : ℕ) :
    Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) ⊕ CharZeroDerivationRankGermData g M → SubalgebraOpensCarrier g :=
  Sum.elim (fun o => subalgebraOpens_7 g (o.elim (algebraMap ℂ _ (expInProof_7 M))
    (Sum.elim (expInProof_5 M) (Sum.elim (subalgebraOpens_3 M) (subalgebraOpens_4 M))))) (algebraMapSubalgebraOpens M)

structure LevelSizedElimConeData (P : GenRootAlgebraMapWeightedData g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : AlgebraicIndependentFamCondition s (Sum.elim (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) (submoduleField_2 g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧ NatDegreeBoundedDegreeCondition s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.CardCarrier ℤ) ∈ P.idealIdentity_3
  formsImpl : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E)

structure LevelCardFrameConeData (T : ConeConeFrameData g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : AlgebraicIndependentFamCondition s (encodeBound T)
  weight : ∀ y, T.cone.wt y ≤ s
  addLtCard : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  formsImpl : (∀ f, Bounded s (T.cone.W f)) ∧ (∀ E, Bounded s (T.D E)) ∧ (∀ k, Bounded s (T.ch k)) ∧ Bounded s T.root
  valuationConditionIff : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ Bounded s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.expBound d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ NatDegreeBoundedDegreeCondition s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ Bounded s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def ArithmeticAbelianHeightsCondition_8 : Prop := PairFilterLogUpdateCommData G ∧ CharZeroIntermediateFieldCondition_2 G ∧ CharZeroDerivationCondition G

def IsAlgClosedAlgebraMapCondition : Prop := ∀ g M s, ArithmeticAbelianHeightsCondition_13 g M → g + M ≤ s → MatrixSiegelCondition_26 g M s → AlgebraicIndependentFamCondition (G s) (submoduleField_2 g M)

def SubfieldClosureCondition : Prop := ∀ g M, ArithmeticAbelianHeightsCondition_13 g M → ∀ x ∈ subfieldInProof_29 g M,
  fractionRingSubalgebraOpens g x ∈ Subfield.closure (Set.range fun o => submoduleField_2 g M (.inl o))

def DependentEqnMvPolynomialDependent : Prop := ∀ g M s, ArithmeticAbelianHeightsCondition_13 g M → g + M ≤ s → AlgebraicIndependentFamCondition s (submoduleField_2 g M) →
  ∃ P : GenRootAlgebraMapWeightedData g M, LevelSizedElimConeData P (G s)

def Pair : Prop := ∀ g M s (P : GenRootAlgebraMapWeightedData g M), ArithmeticAbelianHeightsCondition_13 g M → LevelSizedElimConeData P s →
  ∃ σ₀ n₂, ExpAlgebraMapCondition P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def ArithmeticAbelianHeightsCondition_55 : Prop := ∀ g M s (P : GenRootAlgebraMapWeightedData g M), ArithmeticAbelianHeightsCondition_13 g M → LevelSizedElimConeData P s →
  ∃ T : ConeConeFrameData g M, LevelCardFrameConeData T (G s)

def LinearOrderFamCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.FamImpl s w → E.FamImpl s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := subringInProof_59 N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (subringInProof_59 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (subringInProof_59 N w) B'] (q m : ℕ), G s ≤ m →
    UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial 𝔞 (ν →₀ B')) (UniformCechExactness.submoduleMvPolynomial_3 𝔞 (ν →₀ B')) q m

def MvPolynomialDenCondition : Prop := ∀ g M s (T : ConeConeFrameData g M), ArithmeticAbelianHeightsCondition_13 g M → LevelCardFrameConeData T s →
  ∃ (N : ℕ) (F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.supportLeLog ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.monicConditionFactorial ≤ G s ∧ card F.carrierInProof_3 ≤ s ∧ (∀ a, ∃ c, F.coord a = algebraMapSubalgebraOpens M c) ∧
    Nonempty (T.AddSubmonoidIsOpenIsOpenAnalyticOn N F)

def PrimeSubfieldCondition_3 : Prop := ∀ g M s (T : ConeConeFrameData g M), ArithmeticAbelianHeightsCondition_13 g M → LevelCardFrameConeData T s →
  ∃ b ≤ G s, T.cone.PrimeSubfieldCondition_5 g (g * arithmeticAbelianHeights_2 g - 2) b fun _ => G s

def ConeConeCondition : Prop := ∀ g M s (T : ConeConeFrameData g M) (e b p₀ : ℕ), LevelCardFrameConeData T s → s ≤ p₀ →
  T.cone.PrimeSubfieldCondition_5 g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.AddSubmonoidModelCondition g M ∧ 𝒞.CardEqnCondition (2 ^ (s + arithmeticAbelianHeights_2 g)) ∧ 𝒞.PrimeSubfieldCondition_5 g e b fun _ => p₀

def ConeCondition_18 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.AddSubmonoidModelCondition g M ∧ 𝒞.CardEqnCondition (G (g + M)) ∧
    𝒞.PrimeSubfieldCondition_5 g (g * arithmeticAbelianHeights_2 g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def LiftPairCondition_2 : Prop := ∀ G G', Lift G G' → IsAlgClosedAlgebraMapCondition G'
def LiftPairCondition : Prop := SubfieldClosureCondition → ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_8 G → DependentEqnMvPolynomialDependent G'
def LiftPairCondition_4 : Prop := ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_8 G → Pair G'
def LiftPairCondition_5 : Prop := ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_8 G → Pair G → ArithmeticAbelianHeightsCondition_55 G'
def LiftCondition_156 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → ArithmeticAbelianHeightsCondition_8 G → LinearOrderFamCondition G'
def LiftConeConditionCondition_3 : Prop := ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_8 G → LinearOrderFamCondition G → MvPolynomialDenCondition G'
def LiftConeConditionCondition_2 : Prop := ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_8 G → MvPolynomialDenCondition G → PrimeSubfieldCondition_3 G'
def LiftConeConditionCondition_4 : Prop := ConeConeCondition → ∀ M₁ M₂ G G', Lift G G' → ArithmeticAbelianHeightsCondition_469 M₁ → ArithmeticAbelianHeightsCondition_68 M₂ G → IsAlgClosedAlgebraMapCondition G →
  DependentEqnMvPolynomialDependent G → ArithmeticAbelianHeightsCondition_55 G → PrimeSubfieldCondition_3 G → ConeCondition_18 G' fun g => M₁ g * M₂ g

def jumpRange (R : ℕ → ℕ) : ℕ → ℕ := jump^[3] fun b => jumpInProof_3 b + ∑ j ∈ Finset.range (b + 1), R j

def JumpRangeComputableCondition : Prop := ∀ M₁ M₂ R, ArithmeticAbelianHeightsCondition_469 M₁ → ArithmeticAbelianHeightsCondition_68 M₂ R →
  ConeCondition_14 (fun g => M₁ g * M₂ g) (fun g M => jumpRange R (g + M)) (fun g M => jumpRange R (g + M))
    (fun g M _ => 2 * jumpRange R (g + M)) ∧ (Computable R → Computable (jumpRange R))

end Arithmetic.AbelianHeights.SizedThetaPresentations
