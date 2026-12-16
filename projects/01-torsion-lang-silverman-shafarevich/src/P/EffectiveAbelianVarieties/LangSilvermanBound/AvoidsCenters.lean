import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.DownDownUp
import P.EffectiveAbelianVarieties.ThetaValueHeights.SoundGood
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense
import P.EffectiveAbelianVarieties.LangSilvermanBound.Factorial

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

structure BoxCondition {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {W : SubgroupRingAutMatrixActionData G 1 Γ}
    (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : Fin 8) : Prop where
  embedding : ∀ i, (ψ i).IsometrySymRealActionData
  scalar : ∃ d : Fin 8 → ℤ, d i₀ = 1 ∧ ∀ i a, χ.real ((ψ i).real a) = d i • a
  mvPolynomialDistinct : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).mvPolynomialDistinct (a i)
  real : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).real (a i)

def BoxConditionCondition : Prop := RealCondition_9 fun {g _ Γ} X =>
  ∃ (W : SubgroupRingAutMatrixActionData (8 * g) 1 Γ) (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : _), BoxCondition ψ χ i₀

def AlgebraicNumbersActionCondition_2 {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ) (e : AlgebraicNumbers →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 →
  ∃ Z : Finset AlgebraicNumbers, ∀ σ : Γ, (∀ z ∈ Z, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

def BoxConditionRealCondition : Prop := RealCondition_9 fun {_ _ Γ} X => ∀ G (W : SubgroupRingAutMatrixActionData G 1 Γ) (ψ : Fin 8 → Hom X W) χ i₀, BoxCondition ψ χ i₀ →
  (∀ e, AlgebraicNumbersActionCondition_2 X e → AlgebraicNumbersActionCondition_2 W e) ∧ ∀ σ, (∀ b b', W.ArithmeticAbelianHeightsCondition_4 σ b b' → X.ArithmeticAbelianHeightsCondition_4 σ (χ.real b) (χ.real b')) ∧
    ∀ p, p.Prime → X.ActionCondition_3 σ p → W.ActionCondition_3 σ p

noncomputable abbrev valuationIdentity_24 {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (b : V (Fin G)) (i : toLexInProof (Fin G) 4) : ℂ :=
  valuationIdentity_18 4 Ω i b

def ArithmeticAbelianHeightsCondition_206 : Prop := ∀ G Γ (W : SubgroupRingAutMatrixActionData G 1 Γ) σ b b', W.DifferentiableOnIccCondition σ (valuationIdentity_18 4 W.Ω) →
  (W.ArithmeticAbelianHeightsCondition_4 σ b b' ↔ Arithmetic.AbelianHeights.RelativeForm.ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 W.Ω) σ.1 b b')

def NumberFieldAlgebraicNumbersCondition_13 : Prop := ∀ (K : snocLast) [NumberField K] (e : AlgebraicNumbers →+* ℂ) G M (W : SubgroupRingAutMatrixActionData G 1 (submoduleMatrix_2 (e '' K))), G ≠ 0 →
  M ≠ 0 → 4 ∣ M → AlgebraicNumbersActionCondition_2 W e → ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData G M L), K ≤ L ∧
    finrank ℚ L ≤ finrank ℚ K * factorialInProof_15 G 1 M ∧ z.Ω = W.Ω ∧ z.i = e.comp (algebraMap L AlgebraicNumbers) ∧
    ∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K),
      (σ.1 ∈ GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' L) → W.DifferentiableOnIccCondition σ (valuationIdentity_18 4 W.Ω)) ∧
        ((∀ y, (2 * M ^ 4) • y = 0 → W.action σ y = y) → σ.1 ∈ GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' L))

def AlgebraicClosureAbelianVariety : Prop := NumberFieldAlgebraicNumbersCondition_17 fun {K _ A e _} c u => ∀ k (Z : MatrixLinearCoverActionData c u k) X, Z.MeasureMassUnivIntegrableData X →
  AlgebraicNumbersActionCondition_2 X e ∧ ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w) (γ : DualCondition K) (σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)), MvPolynomialSubtypeCondition A w → SubalgebraMatrixCondition E.e 1 γ.1 →
    (∀ z, σ.1 (e z) = e (γ.1 z)) → X.ActionCondition_3 σ E.p

def AlgebraicNumbersMatrixCondition : Prop := ∀ [Algebra AlgebraicNumbers ℂ] G (Ω : Matrix (Fin G) (Fin G) ℂ) (o : toLexInProof (Fin G) 4 → AlgebraicNumbers) (m : ℕ), subringMvPolynomial Ω →
  IdealSpanCondition (algebraMap AlgebraicNumbers ℂ) o (valuationIdentity_4 4 Ω 0) → (∀ b, IsIntegral ℤ (o b) ∧ (o b ≠ 0 → IsIntegralCondition_2 (o b) m)) →
    IsIntegralCondition_3 (valuationIdentity_24 Ω) (4 ^ G * m ^ 2)

def AvoidsCenters : Prop := ∀ (L : snocLast) [NumberField L] (κ : Type) [Fintype κ] (y : κ → L),
  (y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y)) ∧
  ∀ H : ℝ, 0 ≤ H → (∀ i, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp H) → ∃ m : ℕ, m ≠ 0 ∧
    Real.log m ≤ Fintype.card κ * (finrank ℚ L * H) ∧ ∀ i, y i ≠ 0 → IsIntegralCondition_2 (y i) m

noncomputable def hNeBoundedDegree {L : snocLast} {G δ : ℕ} (v : (Fin δ → Option (Option (Fin G))) → L) :
    (MvPolynomial (Fin G) AlgebraicNumbers)[X] := ∑ m, .C (.C (v m : AlgebraicNumbers)) * ∏ j, (m j).elim .X fun o => o.elim 1 fun i => .C (.X i)

def NatDegreeAlgebraMapCondition {G : ℕ} (P : (MvPolynomial (Fin G) AlgebraicNumbers)[X]) : Prop :=
  0 < P.natDegree ∧ (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin G) AlgebraicNumbers)))).Separable

def LinearIndependentCondition {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (f : Option (Fin G) → toLexInProof (Fin G) 4) : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n → (∀ a, MvPolynomial.eval (valuationIdentity_4 4 Ω a ∘ f) Q = 0) → Q = 0

def AlgebraicNumbersNumberFieldCondition_4 (P : ∀ [Algebra AlgebraicNumbers ℂ] (G M : ℕ) (L : snocLast) [NumberField L], MatrixRootIntermediateFieldData G M L → Prop) : Prop :=
  ∀ [Algebra AlgebraicNumbers ℂ] G M (L : snocLast) [NumberField L] (z : MatrixRootIntermediateFieldData G M L), z.i = algebraMapIdentity L → M ≠ 0 →
    4 * (denseInProof G 4).factorial ∣ M → P G M L z

def ValuationIdentityCondition_2 : Prop := AlgebraicNumbersNumberFieldCondition_4 fun G _ _ _ z => (∃ f, LinearIndependentCondition z.Ω f) ∧ InrInlCarrier (valuationIdentity_24 z.Ω) G

def LogHeightFinrankCondition : Prop := AlgebraicNumbersNumberFieldCondition_4 fun G _ L _ z => ∀ f i, LinearIndependentCondition z.Ω f → let δ := denseInProof G 4
  ∃ v : (Fin δ → Option (Option (Fin G))) → L, NatDegreeAlgebraMapCondition (hNeBoundedDegree v) ∧
    logHeight v ≤ (G + 2) ^ δ * ((G + 2) ^ δ * finrank ℚ L + δ * logHeight z.y) ∧ ∀ b, valuationIdentity_24 z.Ω b (f none) ≠ 0 →
      (hNeBoundedDegree v).eval₂ (MvPolynomial.aeval (vEqAlgebraicIndependent (valuationIdentity_24 z.Ω) f b)).toRingHom (matrixIdentity_3 (valuationIdentity_24 z.Ω) f b i) = 0

def NumberFieldCardCondition_15 : Prop := ∀ (L : snocLast) [NumberField L] (ι : Type) [Fintype ι] (G δ t : ℕ) (H : ℝ)
  (v : ι → (Fin δ → Option (Option (Fin G))) → L), G + δ + Fintype.card ι + finrank ℚ L ≤ t → 0 ≤ H →
  (∀ i, NatDegreeAlgebraMapCondition (hNeBoundedDegree (v i)) ∧ ∀ m, IsIntegral ℤ (v i m) ∧ house (v i m) ≤ Real.exp H) →
    ∃ (u₀ : Fin G → ℤ) (n : ℕ), n ≠ 0 ∧ Real.log n ≤ (t + 2) ^ 9 * (1 + H) ∧ ∀ i,
      GroundMvPolynomialMonicDownData L δ n u₀ (hNeBoundedDegree (v i)).leadingCoeff (hNeBoundedDegree (v i)).integralNormalization

def relativeForm (G D : ℕ) : ℕ := let t := G + denseInProof G 4 + 16 ^ G + D
  (t + 2) ^ (2 * t + 14)

def AlgebraicNumbersGenusCondition : Prop := AlgebraicNumbersNumberFieldCondition_4 fun G _ L _ z => ∀ f D, LinearIndependentCondition z.Ω f → finrank ℚ L ≤ D → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ relativeForm G D * (1 + logHeight z.y) ∧ IsIntegralCondition_3 (valuationIdentity_24 z.Ω) n ∧
    ∃ u₀ l Φ, Arithmetic.AbelianHeights.RelativeForm.EvalMvPolynomialCondition (valuationIdentity_24 z.Ω) f L (denseInProof G 4) n u₀ l Φ

def PrimeWittVectorCondition : Prop := NumberFieldAlgebraicNumbersCondition_17 fun {_ _ A e _} c u => ∀ k (Z : MatrixLinearCoverActionData c u k) X G (W : SubgroupRingAutMatrixActionData G 1 _)
  (χ : Hom W X) f, Z.MeasureMassUnivIntegrableData X → Function.Surjective χ.real → LinearIndependentCondition W.Ω f → letI := e.toAlgebra
    ∃ b, valuationIdentity_24 W.Ω b (f none) ≠ 0 ∧ AlgebraicIndependent AlgebraicNumbers (vEqAlgebraicIndependent (valuationIdentity_24 W.Ω) f b) ∧
      ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (Z.cover (χ.real b)).xIdentity_2 ⁻¹ᵁ O

def factorialInProof_118 (M₀ : ℕ → ℕ) (G : ℕ) : ℕ := M₀ G * (4 * (denseInProof G 4).factorial)

def factorialInProof_155 (M₀ C : ℕ → ℕ) (g d : ℕ) : ℕ :=
  let D := d * factorialInProof_15 (8 * g) 1 (factorialInProof_118 M₀ (8 * g))
  relativeForm (8 * g) D * ((C (8 * g + factorialInProof_118 M₀ (8 * g) + D) + 1) *
    (1 + D * (1 + D.factorial + BotLtDvdMulTheory.factorialInProof_70 D)))

def ArithmeticAbelianHeightsCondition_5 : Prop := Arithmetic.AbelianHeights.SmoothPlaces.MetricDistPData → ∀ M₀ C : ℕ → ℕ, Monotone C → (∀ G, M₀ G ≠ 0) →
  (∀ G M, M ≠ 0 → M₀ G ∣ M → NumberFieldLogHeightCondition_4 G M fun d => C (G + M + d)) → SubmonoidCondition_3 (factorialInProof_155 M₀ C)

structure ClsPrimesCondition : Prop where
  retractReflect : BoxConditionCondition
  realInProof_27 : BoxConditionRealCondition
  formLattice : ArithmeticAbelianHeightsCondition_206
  intermediateFieldInProof_31 : NumberFieldAlgebraicNumbersCondition_13
  finInfImp : AlgebraicClosureAbelianVariety
  fourNeZeroFwd : AlgebraicNumbersMatrixCondition
  clear : AvoidsCenters
  dependentValuationIdentity : ValuationIdentityCondition_2
  elimValuationIdentity : LogHeightFinrankCondition
  avoidsCenters_2 : AvoidsCenters → NumberFieldCardCondition_15
  denominator : AlgebraicNumbersMatrixCondition → AvoidsCenters → LogHeightFinrankCondition → NumberFieldCardCondition_15 → AlgebraicNumbersGenusCondition
  genericPoint : PrimeWittVectorCondition
  logInProof_28 : BoxConditionCondition → BoxConditionRealCondition → ArithmeticAbelianHeightsCondition_206 → NumberFieldAlgebraicNumbersCondition_13 → AlgebraicClosureAbelianVariety → ValuationIdentityCondition_2 → AlgebraicNumbersGenusCondition →
    PrimeWittVectorCondition → ArithmeticAbelianHeightsCondition_5

theorem ClsPrimesCondition.soundGood (P : ClsPrimesCondition) : ArithmeticAbelianHeightsCondition_5 :=
  P.logInProof_28 P.retractReflect P.realInProof_27 P.formLattice P.intermediateFieldInProof_31 P.finInfImp P.dependentValuationIdentity
    (P.denominator P.fourNeZeroFwd P.clear P.elimValuationIdentity (P.avoidsCenters_2 P.clear)) P.genericPoint

end ExplicitAbelianVarieties.RelativeFormImpl
