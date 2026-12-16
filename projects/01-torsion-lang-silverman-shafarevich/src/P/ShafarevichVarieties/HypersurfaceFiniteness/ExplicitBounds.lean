import P.ShafarevichVarieties.HypersurfaceFiniteness.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.SmallHeightTwists.ComponentsSummandData
import P.ArithmeticHyperbolicity.LogGeneralType.IsLogGeneralType
import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition

noncomputable section

open MvPolynomial Metric Arithmetic Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace SmoothHypersurfaces

def MvPolynomialIdealCondition_3 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → IsSmoothForm F → (∀ O : ValuationSubring K, Over k O → Log.OffBoundary g e x O → MvPolynomialAlgebraicClosure O F) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios k p m (fun i => BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), Over k O → Log.IsLogOn g e x O (BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f i))

def CoeffEvalCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K) (f : K),
  (AlgebraicIndependent k τ → f ≠ 0 → IndependentRatios k p m fun i => BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f * ackMembership τ i)) ∧
  ∀ (O : ValuationSubring K) (Z : Set K) (ρ : K), Over k O → Frame k O Z τ ρ → f * ρ ^ m ∈ O →
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a e i, z a e i ≠ 0 ∧ z a e i ∈ Z) ∧
      BombieriLang.existsSubalgebraAlgebraicIndependent k m τ f =
        ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def CharZeroMvPolynomialCondition_26 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∃ l, aeval x (ψ l) ≠ 0) →
  ∃ (Y : Model ℚ K) (Δ : BombieriLang.ModelCountSizeEqnData Y) (j : Fin Δ.count) (π : Fin (Y.M + 1) → MvPolynomial ι ℚ),
    π 0 = 1 ∧ (∀ b, Y.x b = aeval x (π b)) ∧ Δ.weight j = 0 ∧
    (∀ O : ValuationSubring K, Over ℚ O → ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) ∨
      ∃ w, Δ.GroundMvPolynomialMonicDownData O j w ∧ O.valuation w < 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] (T : Finset F) (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.ValuationSubringValuationCondition_4 T fun b => aeval y (π b)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.heightOneSpectrumValuation_4 (fun b => aeval y (π b)) ≤ Module.finrank ℚ F * Real.log N

def SubalgebraIsFractionRingCondition_3 : Prop := ∀ (k E ι : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite ι] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (ξ : Fin p → E) (u : ι → E),
  Nonempty (Model k E) → A.FG → IsTranscendenceBasis k (fun i => (τ i : E)) →
  (∀ i j, δ i (τ j) = if i = j then 1 else 0) → (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) →
  IsTranscendenceBasis k ξ →
  ∃ (t : E) (Δ : MvPolynomial (Fin p) k) (Z : UniformlyEncardCondition p) (R : Subalgebra k E) (h : A ≤ R) (ev : Space p × ℂ → R →ₐ[k] ℂ),
    AlgebraMapPolynomialCondition ξ t Δ Z ∧ (∀ i, u i ∈ R ∧ ∃ S : Polynomial (MvPolynomial (Fin p) k), subalgebraMetric ξ t S = aeval ξ Δ * u i) ∧
    (∀ S : Polynomial (MvPolynomial (Fin p) k), ∃ hS : subalgebraMetric ξ t S ∈ R,
      ∀ q ∈ Z.pts, ev q ⟨_, hS⟩ = derivationInProof_2 (polynomialMvPolynomial_8 S) q) ∧
    ∀ U σ, Z.IsOpenDifferentiableOnCondition U σ → (∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U) ∧
      ∃ V : Space p → Matrix (Fin p) (Fin p) ℂ, ContinuousOn V U ∧ ∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ (a : A) j,
        fderiv ℂ (fun y' => ev (y', σ y') (Subalgebra.inclusion h a)) y (tendstoGtAtTop_3 j) =
          ∑ i, V y j i * ev (y, σ y) (Subalgebra.inclusion h (δ i a))

def DerivationSpaceCondition : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (Space p)) (Φ : Space p → A →ₐ[k] ℂ) (g : Space p → ℂ)
  (V : Space p → Matrix (Fin p) (Fin p) ℂ), 0 < p → FilterTendstoCondition_3 δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U → ContinuousOn V U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (tendstoGtAtTop_3 j) = ∑ i, V y j i * Φ y (δ i a)) →
    ExpCondition U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, SpaceContDiffCondition_2 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

def AlgOfSizeQuotOfSizeCondition : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p M m j r : ℕ)
  (x : Fin M → E) (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : UniformlyEncardCondition p)
  (X : Fin M → Polynomial (MvPolynomial (Fin p) k)) (S : Fin r → Polynomial (MvPolynomial (Fin p) ℂ)),
  AlgebraMapPolynomialCondition ξ t Δ Z → (∀ b, subalgebraMetric ξ t (X b) = aeval ξ Δ * x b) → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ q ∈ Z.pts,
    ‖derivationInProof_2 (S i) q‖ ^ 2 * detIdentity (Z.matrixIdentity_3 (fun b => polynomialMvPolynomial_8 (X b)) 1 q) ^ m ≤ B * (1 + detIdentity q.1) ^ j) →
      ∃ w : Fin r → E, LinearIndependent k w ∧ ∀ a, WittVectorMvPolynomialCondition k x ξ m j (w a)

def BelowInProof : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (Y : Model k E)
  (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : UniformlyEncardCondition p)
  (X : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k)) (w : Space p × ℂ → ℝ) (B : ℝ), 0 < p →
  IsTranscendenceBasis k ξ → AlgebraMapPolynomialCondition ξ t Δ Z → X 0 = Polynomial.C Δ → (∀ b, subalgebraMetric ξ t (X b) = aeval ξ Δ * Y.x b) →
  Z.ExpConditionBallCondition w →
  (∀ q ∈ Z.pts, w q ≤ B + Real.log (1 + detIdentity q.1) - Real.log (detIdentity (Z.matrixIdentity_3 (fun b => polynomialMvPolynomial_8 (X b)) 1 q))) →
    ∃ (m : ℕ) (s : E), s ≠ 0 ∧ WittVectorMvPolynomialCondition k Y.x ξ (m + 1) m s

def SystemValuationCondition : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A)
  (b : J → A), A.FG → (∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) →
  ∃ (q : ℕ) (z : Fin (q + 1) → A) (Y : Model k E) (X : Fin (Y.M + 1) → A), z 0 ≠ 0 ∧
    IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧ (∀ i, Y.x i = (X i : E) / X 0) ∧
    (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ φ, 0 ≤ W φ) → (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
      ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
    ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤
      O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (ackMembership τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1)

structure FramesData : Prop where
  smoothHypersurfaces_2 : BombieriLang.ValuationSubringValuationCondition_2 → ValuationSubringCondition_3
  smoothHypersurfaces_6 : BombieriLang.CharZeroIsAlgClosedCondition_27 → CharZeroValuationSubringCondition_9
  submoduleChart : Log.CharZeroModelCondition → CharZeroIsAlgebraicCondition → CharZeroIntermediateFieldCondition_16
  reg : BombieriLang.PrimeCharPCondition_17 → CharZeroIsAlgebraicCondition → CoeffEvalCondition
  compactnessInProof_2 : CharZeroMvPolynomialCondition_26
  flowInProof : BombieriLang.NumberFieldModelCondition_4 → CoeffEvalCondition → CharZeroMvPolynomialCondition_26 → CharZeroMvPolynomialCondition_9
  submonoidCondition_2 : PolynomialMvPolynomialCondition → SpaceIsOpenCondition → SubmonoidCondition_3 → MvPolynomialDerivationCondition → CharZeroIsAlgebraicCondition → SubalgebraIsFractionRingCondition_3
  hMap_77 : SpaceContDiffAtCondition → DerivationSpaceCondition
  mvPolynomialDistinct : MvPolynomialPolynomialCondition_3 → AlgOfSizeQuotOfSizeCondition
  below : PolynomialMvPolynomialCondition_9 → CharZeroModelCondition_4 → AlgOfSizeQuotOfSizeCondition → BelowInProof
  explicitConstantsForm : SystemValuationCondition
  globalInProof_8 : CharZeroHasTrdegCondition → MvPolynomialPolynomialCondition_2 → SubalgebraIsFractionRingCondition_3 → DerivationSpaceCondition → BelowInProof → SystemValuationCondition → SubalgebraIsFractionRingCondition_2
  smoothHypersurfacesQuantitative_2 : MvPolynomialIsHomogeneousCondition_6 → CoeffEvalCondition → MvPolynomialIdealCondition_3
  hMap_191 : BombieriLang.CharZeroModelCondition_3 → CoeffEvalCondition → CharZeroMvPolynomialCondition_26 → CharZeroMvPolynomialCondition_33

structure ExplicitBoundsImpl : Prop where
  compactness : BombieriLang.ValuationSubringValuationCondition_2
  compactnessInProof : BombieriLang.CharZeroIsAlgClosedCondition_27
  evaluation : BombieriLang.PrimeCharPCondition_17
  integralFilter_2 : BombieriLang.NumberFieldModelCondition_4
  logInProof_20 : Log.CharZeroModelCondition
  openPartialHomeomorphEqTarget : PolynomialMvPolynomialCondition
  birationalInProof : SpaceIsOpenCondition
  birationalInProof_2 : SubmonoidCondition_3
  birationalInProof_7 : MvPolynomialDerivationCondition
  birationalInProof_4 : SpaceContDiffAtCondition
  birationalInProof_10 : MvPolynomialPolynomialCondition_3
  birationalInProof_9 : MvPolynomialPolynomialCondition_2
  birationalInProof_11 : PolynomialMvPolynomialCondition_9
  birationalInProof_12 : CharZeroModelCondition_4
  equivFinIsIntegral : CharZeroHasTrdegCondition
  arithmeticInProof_100 : BombieriLang.CharZeroModelCondition_3

theorem szpiro (hm : ProjectiveVarietiesCondition_4) (l : TangentTangentSmoothHypersurfaces) (g : ComponentsSummandData) (x : FramesData) (a : ExplicitBoundsImpl) :
    (MatrixHcritCondition ∧ ComputableNumberFieldCondition_2 ∧ ComputableMvPolynomialCondition ∧ SzpiroImpl ∧ NumberFieldHeightOneSpectrum_2) ∧ MvPolynomialIdealCondition_3 ∧ CharZeroIsAlgClosedCondition_25 :=
  have coeffIffRange := x.reg a.evaluation l.smoothHypersurfaces
  have prodEqZero : SmoothHypersurfacesSubmoduleChart := ⟨x.smoothHypersurfaces_2 a.compactness, x.smoothHypersurfaces_6 a.compactnessInProof,
    x.flowInProof a.integralFilter_2 coeffIffRange x.compactnessInProof_2, x.submoduleChart a.logInProof_20 l.smoothHypersurfaces,
    x.globalInProof_8 a.equivFinIsIntegral a.birationalInProof_9
      (x.submonoidCondition_2 a.openPartialHomeomorphEqTarget a.birationalInProof a.birationalInProof_2 a.birationalInProof_7 l.smoothHypersurfaces) (x.hMap_77 a.birationalInProof_4)
      (x.below a.birationalInProof_11 a.birationalInProof_12 (x.mvPolynomialDistinct a.birationalInProof_10)) x.explicitConstantsForm⟩
  ⟨hyperbolicGtAck hm l prodEqZero, x.smoothHypersurfacesQuantitative_2 (matrixRadicalArrGt hm l prodEqZero) coeffIffRange,
    smoothHypersurfaces_24 g l.globalInProof_3 l.flowInProof_4 (l.hMap_86 l.flowInProof_4) (matrixRadicalArrGt hm l prodEqZero)
      (x.hMap_191 a.arithmeticInProof_100 coeffIffRange x.compactnessInProof_2)⟩

end SmoothHypersurfaces
