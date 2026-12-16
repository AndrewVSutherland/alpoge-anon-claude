import P.MumfordTateHeights.ThetaFunctions.CenterInvariant
import P.MixedShimuraVarieties.MixedSiegelBounds.CutOutInWeight2
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Frame

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing closedBallMembership IsSymmSubCondition SubringNumberFieldCondition_2 SubFinrankCondition submoduleField FlipClosedCondition submoduleMatrix MvPolynomialCardCondition)
open SiegelModularVarieties.MumfordTateBounds (subalgebraInProof DerivationMvPolynomialCondition PlaceSubmoduleCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def FiniteDimensionalMvPolynomial (M : ℕ) (T : Pt (g + r)) (k : snocLast) (X : ℝ) : Prop := T ∈ detEqUniv g r ∧ FiniteDimensional ℚ k ∧ ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k ∧
  SubmoduleMatrixCondition k (co M T) ∧ Module.finrank ℚ k ≤ X ∧ sInfAlg (rtImpl (co M T)) ≤ X
def polynomialMvPolynomial_3 (T : Pt (g + r)) (x : idealMvPowerSeries_2 g → ℝ) (m : Fin r → ℤ) : ℂ :=
  valuationStrictBound_2 (rankLeMinpoly T) x (morGt T *ᵥ ThetaFunctions.toSubmoduleInProof m) * ex (((fun j => (m j : ℂ)) ⬝ᵥ ssImpl T *ᵥ fun j => (m j : ℂ)) / 2)
def algebraMapIdentity_5 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def intermediateFieldBound (T : Pt (g + r)) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℚ) : Pt r := ssImpl T + matrixInProof_12 ((2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 v₀) (morGt T))
def NegZeroBoxCondition (χ : subalgebraInProof_3 r ℤ) (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) : Prop :=
  χ.IsSymm ∧ ∀ w ∈ U, ∀ w' ∈ U, (χ.map Int.cast * bkImpl w w').trace = 0
def SubDepMatrixCondition (τ : Pt g) (v : OptimalSubvarieties.subringInProof_9 g r ℝ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℚ) (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) : Prop :=
  (∀ a ∈ SiegelModularVarieties.subDep τ, ∀ w ∈ U, a * w ∈ U) ∧ v + matrixInProof_4 v₀ ∈ submoduleMatrix_6 ℝ U ∧ ∀ φ : Fin r → matrixSymplecticGroup g ℚ, (∀ j, φ j ∈ ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ)) →
    (∃ b : idealMvPowerSeries_2 g → ℚ, ∑ j, toR (φ j) *ᵥ vᵀ j = fun i => (b i : ℝ)) → ∀ w ∈ U, ∑ j, φ j *ᵥ wᵀ j = 0
def IsSymmMatrixCondition_5 (s : Pt r) (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (s₀ : subalgebraInProof_3 r ℚ) (L : Sub r) : Prop := s₀.IsSymm ∧ IsSymmSubCondition L ∧
  (∀ w ∈ U, ∀ w' ∈ U, bkImpl w w' ∈ L) ∧ s + matrixInProof_12 (matrixInProof_4 s₀) ∈ submoduleMatrix_6 ℂ L ∧ ∀ χ, NegZeroBoxCondition χ U →
    (∃ b : ℚ, (χ.map (Int.cast : ℤ → ℂ) * s).trace = (b : ℂ)) → ∀ S ∈ L, (χ.map Int.cast * S).trace = 0

def SubalgebraFinrankCondition_8 : Prop := ∀ g (c : ℝ), 0 < c → PrimesPminLogPminData fun M => ∃ e : ℕ, ∀ (τ : Pt g) k η, MatrixIsSymmHermiteHermiteData c τ → subalgebraInProof M k τ → DerivationMvPolynomialCondition M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |ofRealIdentity τ i j| ≤ P) ∧ relBoundArithmeticAction τ ≤ P ∧ ThetaFunctions.MatrixDerivationCondition (ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ)) P ∧ ∃ 𝔩, PlaceSubmoduleCondition 𝔩 τ ∧ ThetaFunctions.MatrixDerivationCondition (MumfordTateBounds.mulEqDiagonal 𝔩) P
def IsHomogeneousAevalCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ C : ℕ, ∀ (τ : Pt g) k, subalgebraInProof M k τ → ∃ k₁ : snocLast, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : OptimalSubvarieties.subringInProof_9 g r ℝ) k', k₁ ≤ k' →
    (∀ j, SubmoduleMatrixCondition k' (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M (vᵀ j))) → ToSubmoduleMatrixCondition (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) k' v
def SubmoduleSubmonoidMatrixCondition : Prop := ∀ g, ∃ e : ℕ, ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r, ∀ c₀, spanBound M (rankLeMinpoly T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : idealMvPowerSeries_2 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![polynomialMvPolynomial_3 T (ThetaFunctions.finrankIdentity N x) m / spanBound M (rankLeMinpoly T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * rtImpl (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def MvPolynomialNumberFieldCondition_7 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, 0 < r → ∀ T ∈ detEqUniv g r, ∀ (k : snocLast) σ, ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → SubmoduleMatrixCondition k (co M T) → subgroupRingAut k σ →
  ∃ u, SrcTgtPureClsData σ T T u
def NumberFieldFiniteDimensional : Prop := ∀ g r M, 0 < M → ∃ c : ℕ, ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, subgroupRingAut k σ → ∃ u, SrcTgtPureClsData σ T T u) → ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, polynomialMvPolynomial_3 T (ThetaFunctions.finrankIdentity N x) m / spanBound M (rankLeMinpoly T) c₀ ∈ k'
def MatrixSubmoduleMatrixCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, ∃ c : ℕ, ∀ (T : Pt (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, FiniteDimensionalMvPolynomial M T k X →
  0 < q → q ≤ Y → SubmoduleSpanCondition U Y → (∀ w ∈ U, ofRealIdentity (rankLeMinpoly T) * matrixInProof_4 w ∈ submoduleMatrix_6 ℝ U) → morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀) ∈ submoduleMatrix_6 ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : subalgebraInProof_3 r ℤ, NegZeroBoxCondition χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * intermediateFieldBound T (algebraMapIdentity_5 q v₀)).trace)
  ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    sInfAlg ![1, β] ≤ (Y + 2) ^ c * (sInfAlg (rtImpl (co M T)) + 1)
def MvPolynomialAlgebraicNumbers : Prop := ∀ g r m, ∃ c : ℕ, ∀ τ ∈ pNeEval g, ∀ (v : OptimalSubvarieties.subringInProof_9 g r ℝ) (ψ : Fin m → matrixSymplecticGroup g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ derivationInProof (ψ l) ∈ ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ) ⊆ Submodule.span ℚ (Set.range fun l => derivationInProof (ψ l)) →
  ValuationSubmonoidCondition (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (derivationInProof (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ SubmoduleSpanCondition U ((X + 2) ^ c) ∧
    SubDepMatrixCondition τ v (algebraMapIdentity_5 q v₀) U
def C2Impl : Prop := ∀ g r, ∃ c : ℕ, ∀ (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (X : ℕ), SubmoduleSpanCondition U X → ∃ χ : Fin (r * r) → subalgebraInProof_3 r ℤ,
  (∀ l, NegZeroBoxCondition (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : Pt r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    ValuationSubmonoidCondition (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : subalgebraInProof_3 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ SubmoduleSpanCondition L ((Y + 2) ^ c) ∧ IsSymmMatrixCondition_5 s U (algebraMapIdentity_5 q s₀) L
def MorGtMulMembershipCondition : Prop := ∀ g r, ∀ T ∈ detEqUniv g r, ∀ v₀ U s₀ L, SubDepMatrixCondition (rankLeMinpoly T) (morGt T) v₀ U → IsSymmMatrixCondition_5 (intermediateFieldBound T v₀) U s₀ L →
  numberFieldHeight (mulMembership 1 v₀ s₀) (OptimalSubvarieties.subDep T) (mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) U L)
def SubmoduleSubringCondition_4 : Prop := ∀ g r (τ : Pt g) 𝔩 (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) L, PlaceSubmoduleCondition 𝔩 τ → ConstVarSaturationData (SiegelModularVarieties.subDep τ) U L → ∀ A,
  A ∈ (mk true (SiegelModularVarieties.subDep τ) U L).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | LowLieCondition A} ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L,
    A = analyticAtIdentity c a v S ∧ SubringIsHomogeneousOneData a ∧ (∃ b ∈ 𝔩, a - b ∈ ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ)) ∧ ∀ w ∈ U, a * w ∈ U
def SubmoduleSubringCondition_5 : Prop := ∀ g r, ∃ c : ℕ, ∀ (𝔩 𝔢 : Submodule ℚ (matrixSymplecticGroup g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (s₀ : subalgebraInProof_3 r ℤ) (𝔥 : Lie (g + r)), SubmoduleSpanCondition 𝔩 X → SubmoduleSpanCondition 𝔢 X → SubmoduleSpanCondition U X → SubmoduleSpanCondition L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀) * A *
    (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀))⁻¹ = analyticAtIdentity c a v S ∧ SubringIsHomogeneousOneData a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  SubmoduleSpanCondition 𝔥.toSubmodule ((X + 2) ^ c)
def matrixInProof_45 : Prop := ∀ g (c : ℝ), 0 < c → PrimesPminLogPminData fun M => ∀ r, ∃ e : ℕ, ∀ (T : Pt (g + r)) k (X : ℕ), MorGtSubmoduleCondition c T → FiniteDimensionalMvPolynomial M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (U : _), PlaceSubmoduleCondition 𝔩 (rankLeMinpoly T) ∧ ThetaFunctions.MatrixDerivationCondition (MumfordTateBounds.mulEqDiagonal 𝔩) ((X + 2) ^ e) ∧
    ThetaFunctions.MatrixDerivationCondition (ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity (rankLeMinpoly T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    SubmoduleSpanCondition U ((X + 2) ^ e) ∧ SubDepMatrixCondition (rankLeMinpoly T) (morGt T) (algebraMapIdentity_5 q v₀) U

structure Ext : Prop where
  fr : MumfordTateBounds.Frame
  f3Impl : ThetaFunctions.hscalarImpl
  ackBound_3 : ThetaFunctions.CardBallCondition
  matrixIdentity_5 : SubringSubalgebraCondition ∧ CharZeroSymplecticGroupCondition ∧ MorGtIsSymmCondition ∧ DetMatrixCondition ∧ LieIntegralBoundCondition ∧ SubDerivationCondition ∧ IsSymmSubDepCondition
  cardFactorial_4 : SubmoduleSpanCondition_6
  b : IdealMvPolynomialCondition_3 ∧ B1Impl ∧ SubringSubCondition_3 ∧ SubMembershipValuationCondition ∧ MBImpl ∧ MvPolynomialCondition
  overSpec : CoeffMembershipSingleCondition ∧ CoreConditionTCondition ∧ SubIsSymmCondition
def ExtNumberFieldCondition : Prop := Ext → SubalgebraFinrankCondition_8
def CoreConditionSpanInsertCondition_2 : Prop := Ext → IsHomogeneousAevalCondition
def SubmoduleMatrixSubmoduleCondition : Prop := Ext → FlipClosedCondition → numberFieldInProof → SubmoduleSubmonoidMatrixCondition
def ExtSubmoduleFieldCondition_8 : Prop := Ext → MvPolynomialNumberFieldCondition_7
def ExtSubmoduleFieldCondition_5 : Prop := Ext → NumberFieldFiniteDimensional
def ExtSubmoduleFieldCondition : Prop := Ext → submoduleField → PolynomialMonicCondition → OnePointCenterInvariantCondition → SubringSubalgebraCondition_5 → SubmoduleSubmonoidMatrixCondition → MvPolynomialNumberFieldCondition_7 → NumberFieldFiniteDimensional → MatrixSubmoduleMatrixCondition
def ExtSubmoduleFieldCondition_3 : Prop := Ext → submoduleField → PolynomialMonicCondition → submoduleMatrix → OnePointCenterInvariantCondition → IdealInjectiveCondition → SubmoduleCondition_6 → SubalgebraFinrankCondition → matrixInProof_72 → SubalgebraFinrankCondition_8 → IsHomogeneousAevalCondition → MvPolynomialAlgebraicNumbers → matrixInProof_45
def ExtSubmoduleFieldCondition_6 : Prop := Ext → submoduleField → PolynomialMonicCondition → NumberFieldFinrankCondition_105 → MatrixSubmoduleMatrixCondition → C2Impl → MorGtMulMembershipCondition → SubmoduleSubringCondition_4 → SubmoduleSubringCondition_5 → matrixInProof_45 → SubringNumberFieldCondition_2
def ExtCondition_4 : Prop := Ext → SubmoduleSubringCondition_4 → SubFinrankCondition

end OptimalSubvarieties.ThetaValueBounds
