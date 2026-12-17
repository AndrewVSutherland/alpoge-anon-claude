import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def PrimeOddCondition : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ pNeEval g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : matrixSymplecticGroup g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → ValuationCondition O.valuation l (fun x => s * submoduleInProof_74 (2 * l) τ x) →
  submonoidInProof_3 32 a → submonoidInProof_3 32 b → CoreCondition (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  CoreCondition (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * submoduleInProof_74 (2 * l) τ (a *ᵥ x) - κ * (s * submoduleInProof_74 (2 * l) τ (b *ᵥ x))) < 1) →
  CoreCondition (32 * l) a b ∨ CoreCondition (32 * l) a (-b)
def LieSubmonoidCondition : Prop := ∀ g σ (τ : Pt g) u (𝔥 : Lie g) N₀ v, SrcTgtCoreConditionToRData σ τ τ u → submonoidInProof_3 4 (u 4) → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : matrixSymplecticGroup g ℤ, CoreCondition N (u N * A) (B * u N) → CoreCondition N (u N * eNNRealIdentity v A) (eNNRealIdentity v B * u N)
def SubringLieCondition_2 : Prop := ∀ g M m, subringInProof g M → ∀ (I : CardZModCondition g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  PairThetaRatioTuple I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → IsAlgebraicValuationCondition O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → subalgebraInProof_6 l v v' (S I.ζ) (S I.z) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') O (.inl a : PrimrecPrimrecRelCondition g M)
def SubringLieCondition_3 : Prop := ∀ g M, subringInProof g M → ∀ (c₀ : toLexInProof g M) (τ : Pt g) (k : snocLast) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ idealInProof_8 l v N ∧ ∀ a η D j, submoduleInProof_25 l z (detNeAlgebraMap l c₀ τ) O a η D j → AevalIdentitySubmoduleSystem l N s a D j
def SubringCharZeroCondition_8 : Prop := ∀ g M m n, subringInProof g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPositionImpl g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.SubringLamCondition I c₀ l ξ → G.MatrixGeneralPositionCondition c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  subalgebraInProof_6 l v v' (S I.ζ) (S I.z) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') w t → IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → SubringValuationCondition T (G.K T ξ) ev w O → (t.isLeft → SubmonoidSubmoduleCondition (ξ I.ζ) G.U G.U' O) →
  ThetaSymplecticWitness l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def SubalgebraIsTranscendenceBasis : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (submoduleMatrix_5 T) L) [FiniteDimensional (submoduleMatrix_5 T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), ModelInProof S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ subringInProof_15 T →
  IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ i₀)) < 1 → SubringValuationCondition T E ev w (natDegreeNeEval_2 O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def NumberFieldIsAlgebraicCondition : Prop := ∀ (k : snocLast) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def FiniteDimensionalFinrankCondition_2 : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  ModelInProof S X Z T ξ ev N → 1 ≤ B → HsImpl T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def MvPolynomialCardCondition_6 : Prop := ∃ c : ℕ, ∀ Y mulIdentity : ℕ, 2 ≤ Y → 0 < mulIdentity → mulIdentity ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ mulIdentity
def IntermediateFieldIsAlgClosed : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def NumberFieldPrimeCondition : Prop := ∀ (k : snocLast) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ IsAlgebraicValuationCondition O σ ∧ ∃ a ∈ k, σ a ≠ a
def NumberFieldValuationSubringCondition : Prop := ∀ (k : snocLast) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → IsAlgebraicValuationCondition O σ →
  ∃ σ', IsAlgebraicValuationCondition O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def NumberFieldFinrankCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def ContainsSpecialLinearCardCondition_5 : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def CanonicalHeightsCondition : Prop := IdealMvPolynomialCondition_8 → SubringCharZeroCondition → SubringCharZeroCondition_4 → CharZeroIsAlgClosedCondition_23 → SubringCharZeroCondition_3 → AddSubgroupRowCondition → CharZeroIsAlgClosedCondition_8 → AlgebraicIndependentValuation → AlgebraicIndependentValuation_2 → BinaryPolynomialIsAlgClosedCondition → SubringCharZeroCondition_6 → SubringCharZeroCondition_5 → SubringCharZeroCondition_2 → LamSubgroupCondition → DisjointNcardCondition →
  SubringCoreConditionCondition → ValuationSubringComapCondition → SubringCharZeroCondition_7 → SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition → SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3 → CanonicalHeightsImpl
def CanonicalHeightsPowerSeriesCondition : Prop := IntegralClosureBounds.CharZeroIsAlgClosedCondition_20 → IntegralClosureBounds.CharZeroIsAlgClosedCondition_10 → IntegralClosureBounds.CharZeroIsAlgClosedCondition_4 → CharZeroIsAlgClosedCondition_45 → CanonicalHeightsImpl → CharZeroIsAlgClosedCondition_23 → BinaryPolynomialIsAlgClosedCondition → SubringCharZeroCondition_8 → SubalgebraIsTranscendenceBasis → FiniteDimensionalFinrankCondition_2 → NumberFieldIsAlgebraicCondition → MvPolynomialCardCondition_6 → SubringNumberFieldCondition
def PowerSeriesSubIffCondition : Prop := SubringNumberFieldCondition → SubringLieCondition_2 → SubringLieCondition_3 → NumberFieldValuationSubringCondition → NumberFieldFinrankCondition_2 → ContainsSpecialLinearCardCondition_5 → powerSeries → LieSubmoduleCondition → MatrixSubmoduleCondition_2 → SubringNumberFieldCondition_3
def SubIffHscalarCondition : Prop := NumberFieldSubalgebraCondition_3 → FromBlocksUCondition → MumfordTateBounds.ContainsSpecialLinearCondition → NumberFieldSubalgebraCondition → IntermediateFieldIsAlgClosed → NumberFieldPrimeCondition → SubringNumberFieldCondition_3 → ThetaFunctions.hscalarImpl → LieValuationPrimesCondition → MumfordTateBounds.AffineHeightInlIdentityCondition
end SiegelModularVarieties.GaloisOrbitLemmas
