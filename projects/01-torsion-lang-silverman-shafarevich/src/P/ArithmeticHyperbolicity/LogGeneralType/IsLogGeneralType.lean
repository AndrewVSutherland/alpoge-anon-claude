import P.ArithmeticHyperbolicity.LogGeneralType.ConePtsCondition
import P.ArithmeticHyperbolicity.LogGeneralType.ArithmeticHyperbolicCondition

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.Log

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriForm k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)

def ModelMvPolynomialCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y : Model k K)
  (n s d e : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (G : MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
  HasTrdeg k K n → (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → G.IsHomogeneous e → aeval Y.x G ≠ 0 →
  HyperbolicModulo {y : Space (Y.M + 1) | BombieriLang.AdditiveToMulCondition Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0} →
    IsLogGeneralType g d Y.x n

def LangVojtaGenerated : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | BombieriLang.AdditiveToMulCondition Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d y.rep O}.Finite

def CharZeroMvPolynomialCondition_42 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N s d : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)) (g : Fin s → MvPolynomial (Fin N) k), (⊤ : IntermediateField ℚ k).FG →
  (∀ f ∈ G ∪ H, ∃ e, f.IsHomogeneous e) → (∀ l, (g l).IsHomogeneous d) →
  HyperbolicModulo {y : Space N | y ≠ 0 ∧ (∀ f ∈ G, aeval y f = 0) ∧ ∃ l, aeval y (g l) ≠ 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] (T : Finset F),
    {x : Projectivization F (Fin N → F) | (∀ f ∈ G, aeval x.rep f = 0) ∧ (∃ h ∈ H, aeval x.rep h ≠ 0) ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d x.rep O}.Finite

def ResolutionRuleIsStrongResolution : Prop := ∃ R : FunctorialResolution.ResolutionRule.{0}, FunctorialResolution.IsStrongResolutionRule R

def CharZeroSchemeCondition : Prop := ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
  [Smooth f] [QuasiCompact f] [IsIntegral X] (J : X.IdealSheafData), J ≠ ⊥ → ∃ t : FunctorialResolution.SequenceOfBlowups X,
    Nonempty t.top ∧ Smooth (t.lastMap ≫ f) ∧ FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap t.lastMap) ∧
      FunctorialResolution.IsStrictNormalCrossingsDivisor (FunctorialResolution.reducedInverseImage t.lastMap J.support)

def SpecCommRingCatCondition_2 (Y : Model k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) :
    Prop := ∃ ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X,
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chartImpl b))) ∧
    Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η) ∧ (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.chartImpl b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉ q.asIdeal

def ModelSchemeCondition_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Model k K) (X : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) (t : FunctorialResolution.SequenceOfBlowups X), SpecCommRingCatCondition_2 Y f η →
    Nonempty t.top → ∃ (Y' : Model k K) (η' : Spec (CommRingCat.of K) ⟶ t.top), SpecCommRingCatCondition_2 Y' (t.lastMap ≫ f) η' ∧
      η' ≫ t.lastMap = η ∧ ∀ b', ∃ b, Y.chartImpl b ≤ Y'.chartImpl b'

def SmoothChartCondition_3 (Y₀ Y : Model k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ) : Prop := ∀ b,
  Algebra.Smooth k (Y.chartImpl b) ∧ ∃ b₀, Y₀.chartImpl b₀ ≤ Y.chartImpl b ∧ ∀ q : PrimeSpectrum (Y.chartImpl b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRingImpl b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRingImpl b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRingImpl b q → w / z i ∈ Y.localRingImpl b q) ∧
      (∀ w ∈ Y.localRingImpl b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRingImpl b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRingImpl b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRingImpl b q

def CharZeroModelCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ : Model k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg k K n → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y₀.x (g l) ≠ 0) → ∃ Y, SmoothChartCondition_3 Y₀ Y g d n

def ModelSubmoduleCondition_6 : Prop := ∀ (k K W : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  (Y : Model k K) (M : ∀ b, Submodule (Y.chartImpl b) W), (∀ b, (M b).FG) →
  (∀ b c, ∀ w ∈ M b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ M c) → ∃ (R e : ℕ) (ν : Fin R → W),
    ∀ b, M b = Submodule.span (Y.chartImpl b) (Set.range fun i => (Y.x b ^ e)⁻¹ • ν i)

def ModelSubmoduleCondition_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Model k K) (s d e : ℕ)
  (g : Fin s → K) (w : K), (∀ b, w / Y.x b ^ (d + e) ∈ Submodule.span (Y.chartImpl b) (Set.range fun l => g l / Y.x b ^ d)) →
    ∀ᶠ t : ℕ in atTop, ∀ b, ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k, (∀ l, (A l).IsHomogeneous (e + t)) ∧
      Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l

def PtsMvPolynomialCondition [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (C : Pair (M + 1) n)
    (ω : Fin C.P → Derivation k K K →ₗ[K] K) (ε : Fin C.P → K) : Prop := MvPolynomialIsHomogeneousCondition_18 (k := k) x C.pts ∧
  ∃ (σ : Fin C.R → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (θ : Fin C.R → Fin C.P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin C.P → MvPolynomial (Fin (M + 1)) k), (∀ i l, C.field i l = map (algebraMap k ℂ) (σ i l)) ∧
    (∀ i a, C.value i a = map (algebraMap k ℂ) (θ i a)) ∧ (∀ a, C.euler a = map (algebraMap k ℂ) (u a) ∧ ε a = aeval x (u a)) ∧
      ∀ D : Derivation k K K, ∃ c : Fin C.R → K, (∀ l, ∑ i, c i * aeval x (σ i l) = D (x l)) ∧
        ∀ a, ∑ i, c i * aeval x (θ i a) = ω a D

def consInProof_3 {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (D : Fin n → Derivation k K K) :
    Fin (n + 1) → Fin P → K := Fin.cons ε fun j a => ω a (D j)

def DerivationLinearIndependentCondition_2 (Y₀ Y : Model k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n r : ℕ) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) : Prop :=
  (∀ D : Fin n → Derivation k K K, LinearIndependent K D → ∃ α, adjugateEqPerm (consInProof_3 ω ε D) α ≠ 0) ∧
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∀ b, (∀ i, Y.x i / Y.x b ∈ O) → ∃ z : Fin n → K,
    (∀ i, z i ≠ 0 ∧ (OffBoundary g d Y₀.x O → O.valuation (z i) = 1)) ∧ ∀ α, ∃ c ∈ O, ∀ D : Fin n → Derivation k K K,
      adjugateEqPerm (consInProof_3 ω ε D) α = c * Y.x b ^ r * BombieriLang.matrixDependent D z

def ModelMvPolynomialCondition_4 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y₀ Y : Model k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg k K n → (∀ l, (g l).IsHomogeneous d) → SmoothChartCondition_3 Y₀ Y g d n →
  ∃ (C : Pair (Y.M + 1) n) (ω : _) (ε : _), PtsMvPolynomialCondition Y.x C ω ε ∧ DerivationLinearIndependentCondition_2 Y₀ Y g d n ((n + 1) * (C.k + 1)) ω ε ∧
    ∀ y ∈ C.valuationBound_6, ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0

def IsTranscendenceBasisConjIdentity {P : ℕ} (x : Fin N → K) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (ξ : Fin n → K)
    (D : Fin n → Derivation k K K) (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin P) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, conjIdentity (fun a α => algebraMap k K (l i a α)) x (consInProof_3 ω ε D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, DominatesImpl k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * adjugateEqPerm (consInProof_3 ω ε D) α)

def CharZeroModelCondition_29 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ Y : Model k K)
  (n s d r P : ℕ) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K),
  HasTrdeg k K n → DerivationLinearIndependentCondition_2 Y₀ Y g d n r ω ε → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
    IsTranscendenceBasisConjIdentity Y.x ω ε ξ D l ζ ∧ ∀ (m j : ℕ) (w : K), j < m → w ≠ 0 → WittVectorMvPolynomialCondition k Y.x ξ ((r + 1) * m) j w →
      IsLogGeneralType g d Y₀.x n

def PolynomialMvPolynomialCondition_18 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Pair (M + 1) n} {Z : UniformlyEncardCondition n} (u : ConeNumPolynomialNumData C Z) : Prop := AlgebraMapPolynomialCondition ξ t Δ Z ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num i = polynomialMvPolynomial_8 S ∧ subalgebraMetric ξ t S = aeval ξ Δ * x i

def ModelPairCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), PtsMvPolynomialCondition Y.x C ω ε → IsTranscendenceBasisConjIdentity Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z), PolynomialMvPolynomialCondition_18 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.pts, aeval (Z.matrixIdentity_3 u.num 1 p) h ≠ 0

def ModelPairCondition_2 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K)
  (C : Pair (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z)
  (m j : ℕ) (w : K) (δ : ℝ), MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x C.pts → PolynomialMvPolynomialCondition_18 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    w ≠ 0 → WittVectorMvPolynomialCondition k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.pts, eval p.1 h ≠ 0 → C.SpaceAnalyticOnNhdCondition δ (Z.matrixIdentity_3 u.num 1 p)

def PrimeCharPCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Pair (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), PolynomialMvPolynomialCondition_18 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.pts,
    ‖derivationInProof_2 (S i) p‖ ^ 2 * detIdentity (Z.matrixIdentity_3 u.num 1 p) ^ E ≤ B * (1 + detIdentity p.1) ^ j) →
  ∃ w : Fin r → K, LinearIndependent k w ∧ ∀ a, WittVectorMvPolynomialCondition k x ξ E j (w a)

def ModelPairCondition_3 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → PtsMvPolynomialCondition Y.x C ω ε → IsTranscendenceBasisConjIdentity Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    (∀ y ∈ C.valuationBound_6, aeval y h ≠ 0 → ∃ B, ∀ᶠ x in nhds y, C.DerivCondition x B) →
      ∃ (m j : ℕ) (w : K), j < m ∧ w ≠ 0 ∧ WittVectorMvPolynomialCondition k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w

end Arithmetic.Hyperbolic.Log
