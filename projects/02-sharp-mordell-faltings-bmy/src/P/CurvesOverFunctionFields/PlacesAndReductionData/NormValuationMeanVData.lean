import P.CurvesOverFunctionFields.PlacesAndReductionData.SInfLocal
import P.CurvesOverFunctionFields.PlacesAndReductionData.Place

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module
open scoped NNReal

structure ContinuousEtaleCoordinatesCondition (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0) : Prop where
  sub : ∀ (ν : V → ℝ≥0) W W', PeriodPairMatrixPrimData b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      UnivSupCondition b ν (Fin.append e e')
  integralIdentityEqProd : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), UnivSupCondition b ν e →
    integralIdentity Ω ν (fun i => ∑ j, g i j • e j) = b g.det
  common : ∀ (ν ν' : V → ℝ≥0) W, PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ UnivSupCondition b ν e ∧ UnivSupCondition b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, logLeNatAbs (b (c i))
  inter : ∀ (ν ν' : V → ℝ≥0) W, PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → PeriodPairMatrixPrimData b (ν ⊔ ν') W
  realInProof_16 : ∀ (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') W, PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b (adjoinRootMaximalIdeal ν f W) (W.map f) ∧
    ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = adjoinRootMaximalIdeal ν f W y
  hValuePos_19 : ∀ (ν ν' : V → ℝ≥0) W W' (c : ℝ≥0), PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * logLeNatAbs c ≤ drop ν ν' W'
  realInProof_30 : ∀ (ν ν' : V → ℝ≥0) W (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, logLeNatAbs (c j) - logLeNatAbs (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure BothOffVData : Prop where
  vInProof : SmulPlaceReadConditionSInfData (eNNRealLeBall (L := L) (t := t))
  map₂ : ∀ (f : ℝ → ℝ → ℝ) (φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ), f 0 0 = 0 → SubmoduleColIdentityCondition φ → SubmoduleColIdentityCondition ψ → SubmoduleColIdentityCondition fun b => f (φ b) (ψ b)
  both : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b
  off : ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), CharZeroIsHomogeneousCondition fun b' => ¬FieldPointAbsoluteValueStrictData.ReadCondition N b b'
  finite : ∀ (N : GenElimCondition L t) (p : FieldPointAbsoluteValueStrictData L t → Prop), CharZeroIsHomogeneousCondition p →
    ∃ s : Finset (FieldPointAbsoluteValueStrictData L t), ∀ b, p b ∨ ∃ b' ∈ s, FieldPointAbsoluteValueStrictData.ReadCondition N b b'
  product : ∀ a : Ω, a ≠ 0 → SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 a)) ∧ eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 a)) = 0
  move : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : FieldPointAbsoluteValueStrictData L t), ∃ b', b.MatrixAlgCondition γ b'
  conj : ∀ (N : GenElimCondition L t) (b b' : FieldPointAbsoluteValueStrictData L t), FieldPointAbsoluteValueStrictData.ReadCondition N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ b'
  inv : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ), SubmoduleColIdentityCondition φ → (∀ b b', b.MatrixAlgCondition γ b' → ψ b = φ b') →
    SubmoduleColIdentityCondition ψ ∧ eNNRealLeBall ψ = eNNRealLeBall φ
  residue : ∀ (b : FieldPointAbsoluteValueStrictData L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1
  valuationIdentity_2 : ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), 0 < b.mvPolynomialIdentity N ∧ (∃ w ∈ N.1, logLeNatAbs (b.1 w) = b.mvPolynomialIdentity N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, logLeNatAbs (b.1 a) = n * b.mvPolynomialIdentity N
  level : ∀ (N : GenElimCondition L t) (s : Finset Ω), ∃ N' : GenElimCondition L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧ IsGalois L⟮t⟯ N'.1
  maximalIdealEqLog : ∀ N : GenElimCondition L t, IrreducibleSubmoduleCondition L N.1 ∧ ∃ π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1, Function.Surjective π ∧
    (∀ b b', π b = π b' ↔ FieldPointAbsoluteValueStrictData.ReadCondition N b b') ∧ (∀ b (a : N.1), logLeNatAbs (b.1 a) = (π b).valuationIdentity a * b.mvPolynomialIdentity N) ∧
    (∀ ψ : PlaceImpl L N.1 →₀ ℝ, SubmoduleColIdentityCondition (fun b => ψ (π b) * b.mvPolynomialIdentity N) ∧
      eNNRealLeBall (fun b => ψ (π b) * b.mvPolynomialIdentity N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1) ∧
    ∀ X : Frame L N.1, (X.x : Ω) = t → ∀ b, X.K (π b) * b.mvPolynomialIdentity N = 1 - b.mvPolynomialIdentity N + 2 * min 0 (logLeNatAbs (b.1 t))
  powDvdIdeal : ∀ (N N' : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (w : Ω), w ∈ N.1 → logLeNatAbs (b.1 w) = b.mvPolynomialIdentity N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.MatrixAlgCondition γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧ (∀ a ∈ N'.1, ∃ n : ℤ, logLeNatAbs (b.1 a) = n * logLeNatAbs (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

structure TopologicalSpaceLogCondition (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    [AddCommGroup V''] [Module Ω V''] : Prop where
  sub : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) W W', SubmoduleSpanCondition_2 ν W → W' ≤ W → SubmoduleSpanCondition_2 ν W'
  basis : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → SubmoduleColIdentityCondition (fun b => logLeNatAbs (integralIdentity Ω (ν b) e)) ∧
      integralIdentity_2 ν (.span Ω (Set.range e)) = eNNRealLeBall (fun b => logLeNatAbs (integralIdentity Ω (ν b) e)) ∧ (∃ N, AlgOfSizeQuotOfSizeCondition N ν e) ∧
        CharZeroIsHomogeneousCondition fun b => UnivSupCondition b.1 (ν b) e
  line : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) W v, SubmoduleSpanCondition_2 ν W → v ∈ W → v ≠ 0 →
    SubmoduleColIdentityCondition (fun b => logLeNatAbs (ν b v)) ∧ integralIdentity_2 ν (Ω ∙ v) = arithmeticInProof_9 ν v
  drop_eq : ∀ (ν ν' : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) W, SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' W →
    SubmoduleColIdentityCondition (fun b => drop (ν b) (ν' b) W) ∧ integralIdentity_2 ν W - integralIdentity_2 ν' W = eNNRealLeBall fun b => drop (ν b) (ν' b) W
  parEqShift : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (f : V →ₗ[Ω] V') W, SubmoduleSpanCondition_2 ν W →
    SubmoduleSpanCondition_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) ∧
      integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) = integralIdentity_2 ν W - integralIdentity_2 ν (W ⊓ LinearMap.ker f)
  map_le : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') W (φ : FieldPointAbsoluteValueStrictData L t → ℝ≥0),
    SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' (W.map f) → (∀ b, 0 < φ b) → SubmoduleColIdentityCondition (fun b => logLeNatAbs (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      integralIdentity_2 ν W - integralIdentity_2 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * eNNRealLeBall (fun b => logLeNatAbs (φ b)) ≤ integralIdentity_2 ν' (W.map f)
  elimBound_5 : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) A B, SubmoduleSpanCondition_2 ν (A ⊔ B) → integralIdentity_2 ν A + integralIdentity_2 ν B ≤ integralIdentity_2 ν (A ⊔ B) + integralIdentity_2 ν (A ⊓ B)
  prod : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) W W', SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' W' →
    SubmoduleSpanCondition_2 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      integralIdentity_2 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = integralIdentity_2 ν W + integralIdentity_2 ν' W'
  small : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) W (ε : ℝ), SubmoduleSpanCondition_2 ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ integralIdentity_2 ν W / finrank Ω W - ε ≤ arithmeticInProof_9 ν v
  bounded : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) W, SubmoduleSpanCondition_2 ν W → ∃ a, FinrankIntegralIdentityCondition ν W a
  tensor : ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (hZeroGe_7 : FieldPointAbsoluteValueStrictData L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') W W' a a', SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' W' → SubmoduleSpanCondition_2 hZeroGe_7 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', hZeroGe_7 b (f v v') ≤ ν b v * ν' b v') → FinrankIntegralIdentityCondition ν W a → FinrankIntegralIdentityCondition ν' W' a' →
      FinrankIntegralIdentityCondition hZeroGe_7 (Submodule.map₂ f W W') (a + a')
  algebraicIndependentGtIdeal : ∀ (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : FieldPointAbsoluteValueStrictData L t),
    LinearIndependent Ω e → AlgOfSizeQuotOfSizeCondition N ν e → PeriodPairMatrixPrimData b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        UnivSupCondition b.1 (ν b) fun i => c i • ∑ j, g i j • e j
  sections : ∀ (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → AlgOfSizeQuotOfSizeCondition N ν e → SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * integralIdentity_2 ν (.span Ω (Set.range e))

structure NormValuationMeanVData : Prop where
  norm : ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0), ContinuousEtaleCoordinatesCondition Ω V V' b
  mean : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → BothOffVData L t
  degree : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ (V V' V'' : Type)
    [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V''] [Module Ω V''],
      TopologicalSpaceLogCondition L t V V' V''

end Arithmetic.FunctionFieldCurves
