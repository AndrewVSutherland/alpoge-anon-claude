import P.PointedCurveHeights.FunctionFieldModels.DegreeLe

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module IntermediateField Polynomial TensorProduct KaehlerDifferential IsLocalRing

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def CommGroupTopologicalSpaceOpenData (B : Subalgebra R K) (z : K) : Prop :=
  IsFractionRing B K ∧ ∃ h : z ∈ B, (aeval (⟨z, h⟩ : B) : R[X] →ₐ[R] B).toRingHom.Etale

structure UnivRelativeInequalityAtCondition (𝒜 : Set (Subalgebra R K × K)) : Prop where
  chartImpl : ∀ c ∈ 𝒜, CommGroupTopologicalSpaceOpenData c.1 c.2
  cover : ∀ W : ValuationSubring K, Over R W → ∃ c ∈ 𝒜, (c.1 : Set K) ⊆ W
  separated : ∀ W : ValuationSubring K, ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, (c.1 : Set K) ⊆ W → (c'.1 : Set K) ⊆ W →
    ∀ b ∈ c'.1, ∃ s ∈ c.1, W.valuation s = 1 ∧ s * b ∈ c.1

def DominatesImpl (W : ValuationSubring K) (A : Set K) : Prop := A ⊆ W ∧ ∀ f ∈ A, W.valuation f = 1 → f⁻¹ ∈ A

def GroundMvPolynomialMonicDownData (ψ : K) (A : Subalgebra R K) (t : K) : Prop :=
  t ∈ A ∧ ∀ a ∈ A, (∃ c : R, c ≠ 0 ∧ c • (a * ψ) ∈ A) ↔ ∃ a' ∈ A, a = t * a'

end

structure ModelInProof : Type 1 where
  O : Type
  F : Type
  K : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  [discrete : IsDiscreteValuationRing O]
  [small : Field F]
  [largeImpl : Field K]
  [algebra₁ : Algebra O F]
  [algebra₂ : Algebra F K]
  [adjoinRoot_12 : Algebra O K]
  [towerImpl : IsScalarTower O F K]
  [fraction : IsFractionRing O F]
  [perfectFieldInProof_2 : PerfectField F]
  [perfectFieldResidueField_2 : PerfectField (ResidueField O)]
  function : IsFunctionFieldImpl F K
  valuationConditionIff : Set (Subalgebra O K × K)
  atlas : UnivRelativeInequalityAtCondition valuationConditionIff

attribute [instance] ModelInProof.ring ModelInProof.domain ModelInProof.discrete ModelInProof.small ModelInProof.largeImpl ModelInProof.algebra₁ ModelInProof.algebra₂
  ModelInProof.adjoinRoot_12 ModelInProof.towerImpl ModelInProof.fraction ModelInProof.perfectFieldInProof_2 ModelInProof.perfectFieldResidueField_2

abbrev ModelInProof.AlgebraicClosureMvPolynomialCarrier (M : ModelInProof) : Type := ResidueField M.O

structure ModelValuationSubringFieldAdjoinData (M : ModelInProof) : Type 1 where
  V : ValuationSubring M.K
  L : Type
  [field : Field L]
  [algebra : Algebra M.AlgebraicClosureMvPolynomialCarrier L]
  ρ : V →+* L
  gEqInl : Function.Surjective ρ
  base : Over M.O V
  const : ∀ a, ρ ⟨_, base a⟩ = algebraMap M.AlgebraicClosureMvPolynomialCarrier L (residue M.O a)
  specIdentity : ∃ c ∈ M.valuationConditionIff, (c.1 : Set M.K) ⊆ V ∧ ∃ z : V, z.1 = c.2 ∧ Transcendental M.AlgebraicClosureMvPolynomialCarrier (ρ z)

attribute [instance] ModelValuationSubringFieldAdjoinData.field ModelValuationSubringFieldAdjoinData.algebra

structure ValuationSubringAbsoluteValueData {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) (Q : ValuationSubring Γ.L) (A : Subalgebra M.O M.K) : Prop where
  base : Over M.AlgebraicClosureMvPolynomialCarrier Q
  le : (A : Set M.K) ⊆ Γ.V
  image : Γ.ρ '' {f | f.1 ∈ A} = Q
  unit : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) = 1 → f.1⁻¹ ∈ A
  noetherian : IsNoetherianRing A
  existsHyperfilterGerm : ∀ f ∈ Γ.V, ∀ a : M.O, a ≠ 0 → a • f ∈ A → f ∈ A
  normal : ∀ f, (∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → f ∈ P) → ∃ a : M.O, a ≠ 0 ∧ a • f ∈ A
  chartImpl : ∃ c ∈ M.valuationConditionIff, c.1 ≤ A ∧ ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1

def EvalCondition {M : ModelInProof} (ψ : M.K) (A : Subalgebra M.O M.K) (x : M.K) : Prop :=
  ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → ψ ∉ P → ψ * x ∈ P

structure ValuationSubringSubfieldDerivation {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) (ψ : M.K) : Type where
  A : ValuationSubring Γ.L → Subalgebra M.O M.K
  t : ValuationSubring Γ.L → Γ.V
  S : Finset (ValuationSubring Γ.L)
  germ : ∀ Q, Over M.AlgebraicClosureMvPolynomialCarrier Q → ValuationSubringAbsoluteValueData Γ Q (A Q) ∧ GroundMvPolynomialMonicDownData ψ (A Q) (t Q).1
  divisor : IsTranscendenceBasisMatrixCondition M.AlgebraicClosureMvPolynomialCarrier (fun Q => Γ.ρ (t Q)) S

def IsDomainIsIntegrallyClosedCondition_3 : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K]
  [Algebra R K] (B : Subalgebra R K) (z : K), CommGroupTopologicalSpaceOpenData B z →
    IsNoetherianRing B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType R B ∧ Transcendental R z

def AevalToRingHomCondition_2 : Prop := ∀ (k B L : Type) [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] (z : B)
  (χ : B →ₐ[k] L), (aeval z : k[X] →ₐ[k] B).toRingHom.Etale → Transcendental k (χ z) → IsFractionRing χ.range L →
    SubalgebraFiniteTypeFiniteTypeQuot χ.range ∧ CoeffSubfieldCondition k (χ z) ∧ FiniteDimensional k⟮χ z⟯ L ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e}

def AevalToRingHomCondition : Prop := ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (z : B),
  (aeval z : R[X] →ₐ[R] B).toRingHom.Etale → ∃ δ : Derivation R B B, δ z = 1 ∧ ∀ b, D R B b = δ b • D R B z

def IsDomainIsDiscreteValuationRing_4 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ∃ (O' : Type)
  (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O'),
    IsAdicComplete (maximalIdeal O') O' ∧ (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
      Module.FaithfullyFlat O O' ∧ ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ maximalIdeal O' ^ n

def IsDomainIsDiscreteValuationRing_7 (P : ∀ (O F : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F], Prop) : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F], P O F

def BoundedDegreeImpl : Prop := IsDomainIsDiscreteValuationRing_7 fun O F _ _ _ _ => IsAdicComplete (maximalIdeal O) O → ∀ (E : Type) [AddCommGroup E]
  [Module F E] [Module O E] [IsScalarTower O F E] [FiniteDimensional F E] (N : Submodule O E),
  (∀ e : E, (∀ c : F, c • e ∈ N) → e = 0) → N.FG

def FiniteDimensionalSubalgebraCondition : Prop := IsDomainIsDiscreteValuationRing_7 fun O F _ _ _ _ => ∀ (E ι : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [Finite ι] (C : ι → Subalgebra O E),
  (∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) → (Pairwise fun i j => C i ⊔ C j = ⊤) →
    ∀ e : ι → E, ∃ b, ∀ i, b - e i ∈ C i

def GenerateImpl : Prop := IsDomainIsDiscreteValuationRing_7 fun O F _ _ _ _ => ∀ (E : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] (C : Subalgebra O E), (∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) → C ≠ ⊤ →
    ∃ (Ω : Type) (_ : Field Ω) (χ : E →+* Ω) (w : ValuationSubring Ω), Function.Surjective χ ∧ (∀ e ∈ C, χ e ∈ w) ∧
      ∀ a ∈ maximalIdeal O, w.valuation (χ (algebraMap O E a)) < 1

def ValuationSubringSurjectiveCondition : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (ρ : V →+* L)
  (Q : ValuationSubring L), Function.Surjective ρ → (∀ f, ρ f = 0 ↔ V.valuation f.1 < 1) ∧ ∃ W ≤ V,
    ∀ f : V, (f.1 ∈ W ↔ ρ f ∈ Q) ∧ (W.valuation f.1 = 1 ↔ Q.valuation (ρ f) = 1)

def ModelAdjoinCondition : Prop := ∀ M : ModelInProof, ∀ c ∈ M.valuationConditionIff, SubalgebraFiniteTypeFiniteTypeQuot (Algebra.adjoin M.F (c.1 : Set M.K)) ∧
  CoeffSubfieldCondition M.F c.2 ∧ ∀ f, f ∈ Algebra.adjoin M.F (c.1 : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ c.1

def MatrixInProof_4 : Prop := ∀ M : ModelInProof, Nonempty (ModelValuationSubringFieldAdjoinData M)

def FilterCondition : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M), IsDiscreteValuationRing Γ.V ∧ TranscendentalFiniteDimensional M.AlgebraicClosureMvPolynomialCarrier Γ.L ∧
  (∀ f, ∃ a, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a)) ∧
  (∀ a, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range) ∧ ∀ c ∈ M.valuationConditionIff, (c.1 : Set M.K) ⊆ Γ.V →
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ ∀ z : Γ.V, z.1 = c.2 → Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ z)

def ModelSubalgebraCondition_2 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M), ∀ c ∈ M.valuationConditionIff, (c.1 : Set M.K) ⊆ Γ.V →
  (∃ B : Subalgebra M.AlgebraicClosureMvPolynomialCarrier Γ.L, (B : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ c.1} ∧ SubalgebraFiniteTypeFiniteTypeQuot B) ∧ ∃ u : Γ.V, u.1 ∈ c.1 ∧
    Γ.ρ u = 1 ∧ ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f = 0 → ∃ a ∈ maximalIdeal M.O, ∃ b ∈ c.1, u.1 * f.1 = a • b

def ModelValuationSubringCondition_2 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (Q : ValuationSubring Γ.L), Over M.AlgebraicClosureMvPolynomialCarrier Q → ∃ A, ValuationSubringAbsoluteValueData Γ Q A

def ModelDominatesCondition : Prop := ∀ (M : ModelInProof) (Γ Γ' : ModelValuationSubringFieldAdjoinData M) Q Q' A A', ValuationSubringAbsoluteValueData Γ Q A → ValuationSubringAbsoluteValueData Γ' Q' A' →
  (∀ W, DominatesImpl W (A : Set M.K) → DominatesImpl W (A' : Set M.K) → A = A') ∧ (A = A' → Γ.V = Γ'.V)

def ModelTranscendentalCondition : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) Q A (ψ : M.K), ValuationSubringAbsoluteValueData Γ Q A → Transcendental M.F ψ →
  (∃ t, GroundMvPolynomialMonicDownData ψ A t) ∧ ∀ t, GroundMvPolynomialMonicDownData ψ A t → Γ.V.valuation t = 1 ∧
    (∀ m, ∀ f ∈ Γ.V, f ∈ submoduleInProof_58 M.F ψ m → t ^ m * f ∈ A) ∧ ∀ W : ValuationSubring M.K, (A : Set M.K) ⊆ W →
      W.valuation t < 1 → (∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1) → DominatesImpl W (A : Set M.K)

def ModelInjectiveCondition (P : ∀ (M : ModelInProof) (ι : Type) [Fintype ι] (Γ : ι → ModelValuationSubringFieldAdjoinData M) (_ : ∀ i, ValuationSubring (Γ i).L)
    (_ : ι → Subalgebra M.O M.K) (_ : M.K), Prop) : Prop := ∀ (M : ModelInProof) (ι : Type) [Fintype ι] (Γ : ι → ModelValuationSubringFieldAdjoinData M) Q A ψ,
  (∀ i, ValuationSubringAbsoluteValueData (Γ i) (Q i) (A i)) → Function.Injective A → Transcendental M.F ψ → P M ι Γ Q A ψ

def ValuationSubringIntComputablePred : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) Q A (ψ : M.K), ValuationSubringAbsoluteValueData Γ Q A → Transcendental M.F ψ →
  (∀ b ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹, ∃ c : M.O, c ≠ 0 ∧ ∃ a ∈ A, EvalCondition ψ A (c • b - a)) ∧
    ∀ (a : M.K) (c : M.O) (y : M.F), c ≠ 0 → c • a ∈ A → ∃ b ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹, EvalCondition ψ A (b - a) ∧
      ∀ P : ValuationSubring M.K, Over M.F P → ¬ (A : Set M.K) ⊆ P → ψ ∉ P → ψ * (b - algebraMap M.F M.K y) ∈ P

def ModelValuationSubringCondition : Prop := ∀ (M : ModelInProof) (Γ Γ' : ModelValuationSubringFieldAdjoinData M) Q Q' A A' (ψ : M.K) (Ω : Type) [Field Ω] (χ : existsCharZeroIsAlgClosed_2 M.F ψ⁻¹ →+* Ω)
  (w : ValuationSubring Ω), ValuationSubringAbsoluteValueData Γ Q A → ValuationSubringAbsoluteValueData Γ' Q' A' → Transcendental M.F ψ → Function.Surjective χ →
  (∀ b, b.1 = ψ⁻¹ → χ b = 0) → (∀ b, ∀ a ∈ maximalIdeal M.O, b.1 = algebraMap M.O M.K a → w.valuation (χ b) < 1) →
  (∀ b, ∀ a ∈ A, EvalCondition ψ A (b.1 - a) → χ b ∈ w) → (∀ b, ∀ a ∈ A', EvalCondition ψ A' (b.1 - a) → χ b ∈ w) → A = A'

def EvalConditionCondition_2 : Prop := ModelInjectiveCondition fun M ι _ _ _ A ψ => ∀ a : ι → M.K, (∀ i, ∃ c : M.O, c ≠ 0 ∧ c • a i ∈ A i) →
  ∃ b ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹, ∀ i, ∃ a' ∈ A i, EvalCondition ψ (A i) (b - a i - a')

def DegSubSummableDegData : Prop := ModelInjectiveCondition fun M _ _ Γ Q A ψ => ∀ t : ∀ i, (Γ i).V, (∀ i, GroundMvPolynomialMonicDownData ψ (A i) (t i).1) →
  ∑ i, finrankEqA M.AlgebraicClosureMvPolynomialCarrier (Q i) ((Γ i).ρ (t i)) ≤ finrank M.F⟮ψ⟯ M.K

def ModelSubmoduleCondition : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (E : Submodule M.F M.K) (N : Submodule M.O M.K),
  FiniteDimensional M.F E → (∀ f ∈ N, f ∈ E ∧ f ∈ Γ.V) → N.FG

def ModelSubmoduleCondition_2 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (E : Submodule M.F M.K), FiniteDimensional M.F E →
  ∃ E' : Submodule M.AlgebraicClosureMvPolynomialCarrier Γ.L, (E' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ E} ∧ finrank M.AlgebraicClosureMvPolynomialCarrier E' = finrank M.F E

def ModelTranscendentalCondition_2 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (ψ : M.K), Transcendental M.F ψ → Nonempty (ValuationSubringSubfieldDerivation Γ ψ)

def ModelTranscendentalCondition_3 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (ψ : M.K) (Z : ValuationSubringSubfieldDerivation Γ ψ), Transcendental M.F ψ →
  ∑ Q ∈ Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)) = finrank M.F⟮ψ⟯ M.K ∧
    ∀ m, ∀ f : Γ.V, f.1 ∈ submoduleInProof_58 M.F ψ m → Γ.ρ f ∈ finrankIffProjectiveVarieties M.AlgebraicClosureMvPolynomialCarrier (fun Q => Γ.ρ (Z.t Q)) m

def ModelCondition_6 : Prop := ∀ (M : ModelInProof) (Γ Γ' : ModelValuationSubringFieldAdjoinData M), Γ.V = Γ'.V

def RingAutAlgebraicNumbersCondition : Prop := IsDomainIsDiscreteValuationRing_7 fun O F _ _ _ _ => ∀ h : O[X], h.Monic → Irreducible (h.map (residue O)) →
  Irreducible (h.map (algebraMap O F)) ∧ ∃ (_ : IsDomain (AdjoinRoot h)) (_ : IsDiscreteValuationRing (AdjoinRoot h)),
    (maximalIdeal O).map (AdjoinRoot.of h) = maximalIdeal (AdjoinRoot h) ∧
      (PerfectField (ResidueField O) → PerfectField (ResidueField (AdjoinRoot h)))

def AdjoinRootAlgebraMapCondition : Prop := ∀ (R K K' : Type) [CommRing R] [Field K] [Algebra R K] [Field K'] (h : R[X])
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K') (𝒜 : Set (Subalgebra R K × K)), h.Monic →
  (∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a))) →
  algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _) → UnivRelativeInequalityAtCondition 𝒜 → UnivRelativeInequalityAtCondition ((fun c : Subalgebra R K × K =>
    (Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2))) '' 𝒜)

def ModelMonicCondition_2 : Prop := ∀ (M : ModelInProof) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) → ∃ (M' : ModelInProof)
  (e : AdjoinRoot h ≃+* M'.O) (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K),
    (∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) = i (AdjoinRoot.of _ (algebraMap M.O M.K a))) ∧
    algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _) ∧ ∀ c ∈ M.valuationConditionIff,
      (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2)) ∈ M'.valuationConditionIff

def ModelMonicCondition : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) →
  ∃ (K' : Type) (_ : Field K') (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* K'), ∀ W W' : ValuationSubring K',
    (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) → (∀ f, i (AdjoinRoot.of _ f) ∈ W' ↔ f ∈ Γ.V) → W = W'

def ModelIsFunctionFieldCondition : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M), IsFunctionFieldImpl M.AlgebraicClosureMvPolynomialCarrier Γ.L

def IntermediateFieldAdjoinCondition_3 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (z : Γ.V), ∀ c ∈ M.valuationConditionIff, (c.1 : Set M.K) ⊆ Γ.V → z.1 = c.2 →
  ∃ δ : Derivation M.F M.K M.K, δ z.1 = 1 ∧ (∀ f, D M.F M.K f = δ f • D M.F M.K z.1) ∧
    (∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P) ∧ D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z) ≠ 0 ∧
      ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧ D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ f) = Γ.ρ f' • D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z)

def ModelSubmoduleCondition_8 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (s z : Γ.V),
  s.1 • D M.F M.K z.1 ∈ submoduleInProof_56 M.F M.K → Γ.ρ s • D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z) ∈ submoduleInProof_56 M.AlgebraicClosureMvPolynomialCarrier Γ.L

def ModelCondition_4 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) g g', AlgebraMapRangeCondition M.F M.K g → AlgebraMapRangeCondition M.AlgebraicClosureMvPolynomialCarrier Γ.L g' → g ≤ g'

def DifferentiableOnIccCondition : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) g, AlgebraMapRangeCondition M.F M.K g → AlgebraMapRangeCondition M.AlgebraicClosureMvPolynomialCarrier Γ.L g ∧
  ∃ φ : Γ.V, Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ φ) ∧ finrank M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ φ⟯ Γ.L = finrank M.F⟮φ.1⟯ M.K

def NumberFieldIsDedekindDomainCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : F),
    a ∈ (l.valuation F).valuationSubring ↔ NumberField.FinitePlace.mk l a ≤ 1

def InlConditionLamCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (w : NumberField.FinitePlace F)
  (O : ValuationSubring F) (𝒜 : Set (Subalgebra O K × K)) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (IsDiscreteValuationRing O ∧ Finite (ResidueField O)) ∧ (UnivRelativeInequalityAtCondition 𝒜 → AlgebraMapRangeCondition F K g → ValuationSubringAlgebraMapCondition_6 K g w.1)

def NumberFieldFinitePlaceCondition_22 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (w : NumberField.FinitePlace F) (O : ValuationSubring F) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) → AlgebraMapRangeCondition F K g →
  ValuationSubringAlgebraMapCondition_6 K g w.1 → ∃ φ : K, Transcendental F φ ∧ ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth O (existsCharZeroIsAlgClosed_2 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

end Arithmetic.SmoothCurve
