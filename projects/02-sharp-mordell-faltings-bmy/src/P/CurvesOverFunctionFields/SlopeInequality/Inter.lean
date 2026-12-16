import P.CurvesOverFunctionFields.SlopeInequality.FrameLinear

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

def SubMatrixLowRelEqCases : Prop := FrameCondition_12 fun k V V' _ _ _ _ _ => ∀ (U : Submodule k V) (U' : Submodule k V'), ∀ s ∈ box U U',
  ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), LinearIndependent k u ∧ LinearIndependent k q ∧ (∀ l, u l ∈ U) ∧
    (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l

def Inter : Prop := FrameCondition_12 fun k V V' _ _ _ _ _ => ∀ U' : Submodule k V',
  (∀ (I : Type) (U : I → Submodule k V), ∀ s ∈ box ⊤ U', (∀ p, s ∈ box (U p) U') → s ∈ box (⨅ p, U p) U') ∧
  ∀ U : Submodule k V, finrank k (box U U') = finrank k U * finrank k U' ∧
    (Module.Finite k U → Module.Finite k U' → Module.Finite k (box U U'))

def SubmoduleSpanCondition_32 : Prop := ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I] (r : ℕ) (v : Fin r → V)
  (J : I → V →ₗ[k] k), (∀ t : I → k, ∃ y ∈ Submodule.span k (Set.range v), ∀ p, J p y = t p) →
    ∃ φ : I → Fin r, Function.Injective φ ∧ ∀ p, J p (v (φ p)) ≠ 0

def ValuationSpanCondition : Prop := FrameCondition_12 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (r r' : ℕ) (e : Fin r → V) (e' : Fin r' → V'), UnivSupCondition b ν e → UnivSupCondition b ν' e' →
    UnivSupCondition b (expLenTailGt b ν ν' (.span k (Set.range e)) (.span k (Set.range e')))
      (fun p : Fin (r * r') => e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) ∧
    Submodule.span k (Set.range fun p : Fin (r * r') =>
      e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) =
        box (.span k (Set.range e)) (.span k (Set.range e'))

def ValuationSubmoduleCondition_3 : Prop := FrameCondition_12 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W' → PeriodPairMatrixPrimData b (expLenTailGt b ν ν' W W') (box W W') ∧
    (∀ s ∈ box W W', expLenTailGt b ν ν' W W' s ≤ 1 → s ∈ sumsImpl k (tailGt ν W) (tailGt ν' W')) ∧
    ∀ v ∈ W, ∀ v' ∈ W', expLenTailGt b ν ν' W W' (v ⊗ₜ[k] v') ≤ ν v * ν' v'

def SubmoduleBoxCondition : Prop := FrameCondition_12 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  ElimInrCondition L t → ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' W' → SubmoduleSpanCondition_2 (fun b => expLenTailGt b.1 (ν b) (ν' b) W W') (box W W')

def PairAnalyticOnNhdCondition : Prop := FrameCondition_12 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν μ : V → ℝ≥0) (ν' μ' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b μ W → PeriodPairMatrixPrimData b ν' W' → PeriodPairMatrixPrimData b μ' W' →
  (∀ v ∈ W, μ v ≤ ν v) → (∀ v ∈ W', μ' v ≤ ν' v) → ∀ s ∈ sumsImpl k (tailGt ν W) (tailGt ν' W'), s ≠ 0 →
    ∃ (r r' : ℕ) (f : Fin r → V) (f' : Fin r' → V') (γ : Fin r → Fin r' → k) (c : k), (∀ l, f l ∈ W) ∧
      (∀ l, f' l ∈ W') ∧ UnivSupCondition b μ f ∧ UnivSupCondition b μ' f' ∧ c ≠ 0 ∧ s = c • ∑ l, ∑ l', (γ l l' • f l) ⊗ₜ[k] f' l' ∧
      (∀ l l', b (γ l l') ≤ 1) ∧ (∃ l l', b (γ l l') = 1) ∧
      ∀ l l', b (γ l l') = 1 → b c * ν (f l) ≤ 1 ∧ b c * ν' (f' l') ≤ 1

def InterPairCondition : Prop := FrameCondition_12 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  ElimInrCondition L t → ∀ (τ : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν : ℕ → FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (S : ℕ → Submodule Ω V)
  (f : ℕ → V →ₗ[Ω] V') (p : FieldPointAbsoluteValueStrictData L t → ℝ) (w : ℕ → ℝ) (α : ℝ) (n : ℕ), SubmoduleSpanCondition_2 τ (S 0) →
  (∀ i, S (i + 1) = S i ⊓ LinearMap.ker (f i)) → FinrankIntegralIdentityCondition τ (S 0) α → SubmoduleColIdentityCondition p →
  (∀ i < n, SubmoduleSpanCondition_2 (ν i) ((S i).map (f i)) ∧
    ∀ b, p b * w i ≤ drop (ν i b) (adjoinRootMaximalIdeal (τ b) (f i) (S i)) ((S i).map (f i))) →
    eNNRealLeBall p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, integralIdentity_2 (ν i) ((S i).map (f i)) + |α| * finrank Ω (S 0)

def ContinuousDifferentiableAtCondition : Prop := ∀ (P isNonarchimedeanFactorial la G : ℝ) (j c : ℕ), 0 ≤ isNonarchimedeanFactorial → 10 ^ 6 ≤ j →
  (∀ ε > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℕ,
    P * ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range (n * j), (la + (24 * n + c + 24 + i : ℝ) * (24 * n + c + 24 + i - 1) / 2 * isNonarchimedeanFactorial) +
        (ε * (24 * n + c + 24) + c') * (G * (12 * n + c) * (12 * n + 24))) → P ≤ (1 + 1 / 1000) * isNonarchimedeanFactorial

def TotalDegreeCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (w u u' : F) (i : ℕ),
  ∀ s ∈ valuationBound_4 D i, u ⊗ₜ[k] u' * s ∈ valuationBound_4 (w • D) i ∧ idealIdentity (w • D) i (u ⊗ₜ[k] u' * s) = u * u' * w ^ i * idealIdentity D i s

def ValuationNatAbsCondition : Prop := ∀ (k : Type) [Field k] (b : Valuation k ℝ≥0) (ρ : ℝ≥0) (N : ℤ) (i : ℕ) (T : Finset ℤ) (γ : ℤ → k),
  ρ ≤ 1 → (∀ l, b (γ l) ≤ ρ ^ ((N - l).natAbs + l.natAbs)) → (∀ j < i, b (∑ l ∈ T, (l : k) ^ j * γ l) ≤ ρ ^ i) →
    b (∑ l ∈ T, (l : k) ^ i * γ l) ≤ ρ ^ i

def ValuationAlgebraMapCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (c : k) (A : Set F), (∀ e, m (algebraMap k F e) = b e) → m ξ = 1 → b c ≤ 1 → (∀ a ∈ A, m a ≤ 1) →
  (∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap k F e + c • ξ * a' + c • ξ⁻¹ * a'') →
    ∀ n, A ⊆ CondSuccCondition b m ξ (b c) n

def ValuationDerivationCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (ρ : ℝ≥0) (δ : Derivation k F F) (i : ℕ), ρ ≤ 1 → δ ξ = ξ → (∀ f, m (δ f) ≤ m f) →
  (∀ (T : Finset ℤ) (c : ℤ → k), m (∑ l ∈ T, c l • ξ ^ l) = T.sup fun l => b (c l)) →
    ∀ s ∈ sumsImpl k (CondSuccCondition b m ξ ρ i) (CondSuccCondition b m ξ ρ i), s ∈ valuationBound_4 δ i → m (idealIdentity δ i s) ≤ ρ ^ i

def SchemeBranchSmoothCurveIntegralData : Prop := AlgebraMapCondition fun k F _ _ _ _ _ =>
  (∀ (P : PlaceImpl k F) n f, f ∈ detLog P n ↔ P.oneLeFinrank n f) ∧ ∀ E : EqnLocallyOpensToBaseData k F,
  pImpl k E = (⨅ P, detLog P (-E P)) ∧ (∀ E', ∀ f ∈ pImpl k E, ∀ f' ∈ pImpl k E', f * f' ∈ pImpl k (E + E')) ∧
  (∀ f : F, {P : PlaceImpl k F | ¬P.oneLeFinrank (-E P) f}.Finite) ∧ ((genusImpl k F : ℤ) ≤ E.asIdealEqP → ∃ f ∈ pImpl k E, f ≠ 0) ∧
  (2 * (genusImpl k F : ℤ) ≤ E.asIdealEqP → ∀ P : PlaceImpl k F, ∃ f ∈ pImpl k E, f ≠ 0 ∧ P.valuationIdentity f + E P = 0) ∧
  (∀ f ∈ pImpl k E, f ≠ 0 → ∀ T : Finset (PlaceImpl k F), ∑ P ∈ T, (P.valuationIdentity f + E P) ≤ E.asIdealEqP) ∧
  (2 * (genusImpl k F : ℤ) - 2 < E.asIdealEqP → ∀ (P : PlaceImpl k F) (h : F),
    ∃ f, P.oneLeFinrank (-E P) (f - h) ∧ ∀ P' ≠ P, P'.oneLeFinrank (-E P') f)

def PlaceValuationIdentityCondition_8 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (P : PlaceImpl k F) (z : F), P.valuationIdentity z = 1 →
  (∀ (d : Derivation ℤ k k) a, RedAlgebraMapMapAlgebraMapOnFunData d a → (∀ e ≤ (1 : ℤ), P.oneLeFinrank e (a z) → ∀ n f, P.oneLeFinrank n f → P.oneLeFinrank (n + e - 1) (a f)) ∧
    (P.oneLeFinrank 0 (a z) → ∀ f, P.oneLeFinrank 0 f → P.oneLeFinrank 0 (a f)) ∧
    (a z ≠ 0 → P.valuationIdentity (a z) = 0 → ∀ f, P.valuationIdentity f ≠ 0 → a f ≠ 0 ∧ P.valuationIdentity (a f) = P.valuationIdentity f - 1)) ∧
  ∀ f, P.oneLeFinrank 0 f → (∀ j : ℕ, P.oneLeFinrank 0 (((X.D z)⁻¹ • X.D)^[j] f)) ∧
    ∀ n : ℕ, P.oneLeFinrank n f ↔ ∀ j < n, P.val (((X.D z)⁻¹ • X.D)^[j] f) = 0

def GeneralPositionArithmeticAction : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (i : ℕ), ∀ s ∈ valuationBound_4 X.D i,
  (∀ (P : PlaceImpl k F) e e', s ∈ box (detLog P e) (detLog P e') → P.oneLeFinrank (e + e' - i * X.K P) (idealIdentity X.D i s)) ∧
  ∀ E E' : EqnLocallyOpensToBaseData k F, s ∈ box (pImpl k E) (pImpl k E') → idealIdentity X.D i s ∈ pImpl k (E + E' + (i : ℤ) • X.K)

def GenusBoxCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (j : ℕ) (E : EqnLocallyOpensToBaseData k F), j ^ 2 + 6 * j + 9 < 9 * genusImpl k F →
  E.asIdealEqP = 4 * genusImpl k F - 4 → ∃ s ∈ box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D j, s ≠ 0

def SubmodulePlaceCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ _ => ∀ (A B : EqnLocallyOpensToBaseData k F) (M : Submodule k F), M ≤ pImpl k A →
  (∀ P : PlaceImpl k F, ∃ s ∈ M, s ≠ 0 ∧ P.valuationIdentity s + A P = 0) → 2 * (genusImpl k F : ℤ) - 2 < (B - A).asIdealEqP →
    pImpl k (A + B) ≤ M * pImpl k B

def PlaceGenusCondition_3 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (E : EqnLocallyOpensToBaseData k F) (i : ℕ) (P : PlaceImpl k F),
  (i : ℤ) + 2 * genusImpl k F ≤ E.asIdealEqP → ∃ s ∈ box (detLog P (E P + i * X.K P)) (pImpl k E) ⊓ valuationBound_4 X.D i, idealIdentity X.D i s = 1

def GenusMatrixConditionCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (a b : ℤ) (i : ℕ), 2 ≤ genusImpl k F →
  (i : ℤ) + 2 * genusImpl k F ≤ b * (2 * genusImpl k F - 2) → MatrixCondition_6 X a b (i + 1) → FullImpl X (a + 2) b i

def GenusMatrixConditionCondition_3 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (b : ℤ) (i : ℕ), 2 ≤ genusImpl k F →
  ∃ c : ℤ, ∀ a ≥ c, MatrixCondition_6 X a b i

def PlaceDerivationCondition_2 : Prop := AlgebraMapCondition fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E]
  (i θ : F →ₐ[k] E), i ≠ θ → ∃ y : PlaceImpl k F, ∀ d a (a' : Derivation ℤ E E), ValuationIdentityAevalIffCondition y d a →
    (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def OrderDualCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] (i θ : F →ₐ[k] E),
  (∀ c : E, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0) → i ≠ θ →
    ∃ y : PlaceImpl k F, ∀ d a (a' : Derivation ℤ E E), ValuationIdentityAevalIffCondition y d a →
      (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def GenusPlaceCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ _ => genusImpl k F = 1 → ∀ P Q : PlaceImpl k F, P ≠ Q →
  ∃ σ : F ≃ₐ[k] F, (∀ f, P.valuationIdentity (σ f) = Q.valuationIdentity f) ∧
    ∃ T : Finset (PlaceImpl k F), 4 ≤ T.card ∧ ∀ R ∈ T, ∀ f, R.valuationIdentity (σ f) = R.valuationIdentity f

def PrimeMvPolynomialCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (σ : F →ₐ[k] F) (R : PlaceImpl k F) (e e' : ℤ) (i : ℕ),
  (∀ f, R.valuationIdentity (σ f) = R.valuationIdentity f) → ∀ s ∈ box (detLog R e) (detLog R e') ⊓ valuationBound_4 X.D i,
    R.oneLeFinrank (e + e' + i) (Algebra.TensorProduct.productMap (AlgHom.id k F) σ s)

def GenusBoxCondition_2 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => genusImpl k F = 1 → ∀ (E E' : EqnLocallyOpensToBaseData k F) (i : ℕ),
  ∀ s ∈ box (pImpl k E) (pImpl k E') ⊓ valuationBound_4 X.D i, s ≠ 0 → 4 * (i : ℤ) ≤ E.asIdealEqP + E'.asIdealEqP

def ExpSymSubmoduleValuationSubringData : Prop := AlgebraMapCondition fun k F _ _ _ _ _ => ∀ (E : EqnLocallyOpensToBaseData k F) (T : Finset (PlaceImpl k F)) (M : PlaceImpl k F → ℕ)
  (u : PlaceImpl k F → F) (t : PlaceImpl k F → ℕ → k), (∀ P ∈ T, u P ≠ 0 ∧ P.valuationIdentity (u P) = E P + 1) →
  2 * (genusImpl k F : ℤ) - 2 < E.asIdealEqP - ∑ P ∈ T, M P →
    ∃ f ∈ pImpl k E, ∀ P ∈ T, ∀ N ∈ Finset.Icc 1 (M P), P.aevalEqZero_4 P.aevalIff_4 N (f * u P) = t P N

def ArithmeticValuationCondition_19 : Prop := AlgebraMapCondition fun _ _ _ _ _ _ X => Nonempty (FrameDerivationCondition_2 X)

def AlgebraMapValuationIdentityCondition : Prop := FrameGenusCondition_6 fun k F _ _ _ _ X Q =>
  (∀ P' P, Q.HermiteCondition P' P → Q.Y.K P' = X.K P ∧ ¬Q.AlgebraMapCondition_6 P' ∧
    ∀ f, P.oneLeFinrank 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f)) ∧
  ∀ P', Q.AlgebraMapCondition_6 P' → Q.Y.K P' = 0 ∧ P'.valuationIdentity (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) = 1 ∧
    (∀ f, P'.valuationIdentity (Q.j f) = 0) ∧ ∃ θ : F →ₐ[k] Q.Φ, ∀ f, θ f = P'.val (Q.j f)

def InjectiveBoxCondition : Prop := FrameGenusCondition_6 fun _ _ _ _ _ _ X Q => Function.Injective Q.ι ∧
  (∀ n : ℤ, ∀ s ∈ box ⊤ (X.R n 0), Q.ι s ∈ Q.Y.R n 0) ∧
  ∀ n ≥ (2 : ℤ), Q.Y.R n 0 = .span Q.Φ (Q.j '' X.R n 0)

def NumberFieldFinitePlaceSetupData : Prop := FrameGenusCondition_6 fun _ _ _ _ _ _ _ Q => ∃! Δ, Q.ZModRangeCondition Δ

def ValuationBoundCondition_2 : Prop := FrameGenusCondition_6 fun _ F _ _ _ _ X Q => ∀ Δ, Q.ZModRangeCondition Δ → ∀ n : ℕ,
  (∀ s, s ∈ valuationBound_4 X.D n ↔ Δ.oneLeFinrank n (Q.ι s)) ∧ ∀ (r : ℕ) (c : Fin r → Q.Φ) (q : Fin r → F),
    Δ.oneLeFinrank n (∑ l, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l, c l * Q.i (X.D^[m] (q l)) = 0

def MatrixConditionFinsuppCondition : Prop := FrameGenusCondition_6 fun _ _ _ _ _ _ X Q => ∀ Δ, Q.ZModRangeCondition Δ → ∀ (a b : ℤ) (i : ℕ), 2 ≤ b →
  MatrixCondition_6 X a b i → Q.Y.R b (-Finsupp.single Δ (i : ℤ)) ≤ .span Q.Φ (Q.ι '' SSImpl X a b i)

def SubmoduleSpanCondition_14 : Prop := FrameGenusCondition_6 fun k F _ _ _ _ _ Q => ∀ (A : Set (F ⊗[k] F)) (e : F ⊗[k] F),
  Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' A) → e ∈ Submodule.span F A

def GenusMatrixConditionCondition_2 : Prop := FrameGenusCondition_6 fun k F _ _ _ _ X Q => ∀ Δ, Q.ZModRangeCondition Δ → ∀ (a b a' b' : ℤ) (i i' : ℕ), 2 ≤ b →
  2 * (genusImpl k F : ℤ) - 2 < (b - b') * (2 * genusImpl k F - 2) - i + i' → Q.LeadInlCarrier Δ a' b' i' → MatrixCondition_6 X a b i →
    MatrixCondition_6 X (a + a') (b + b') (i + i')

def GenusBoxCondition_3 : Prop := FrameGenusCondition_6 fun k F _ _ _ _ X Q => ∀ (E : EqnLocallyOpensToBaseData k F) (i : ℕ), E.asIdealEqP ≤ 4 * genusImpl k F - 4 →
  ∀ s ∈ box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D i, s ≠ 0 → ∀ P' P, Q.HermiteCondition P' P →
    ∃ s' ∈ SSImpl X 12 12 i, s' ≠ 0 ∧ P'.valuationIdentity (Q.ι s') + 12 * X.K P = 0

def PlaceBoxCondition : Prop := FrameGenusCondition_6 fun k F _ _ _ _ _ Q => ∀ (o y : PlaceImpl k F) d a a' A, ValuationIdentityAevalIffCondition y d a → Q.KeepCondition a a' A →
  ∀ (m m' : ℤ), ∀ s ∈ box (pImpl k (.single o m + .single y m')) (pImpl k (.single o m + .single y m')),
    ∃ s' ∈ box (pImpl k (.single o (m + 1) + .single y (m' + 2))) (pImpl k (.single o (m + 1) + .single y (m' + 2))),
      Q.ι s' = A (Q.ι s)

def PlaceValuationIdentityCondition : Prop := FrameGenusCondition_6 fun k F _ _ _ _ _ Q => ∀ Δ, Q.ZModRangeCondition Δ →
  (∀ a a' A, Q.KeepCondition a a' A → ∀ n f, Δ.oneLeFinrank n f → Δ.oneLeFinrank n (A f)) ∧
  ∀ P', Q.AlgebraMapCondition_6 P' → P' ≠ Δ → ∃ y : PlaceImpl k F, ∀ d a a' A, ValuationIdentityAevalIffCondition y d a → Q.KeepCondition a a' A →
    ∀ f, P'.valuationIdentity f ≠ 0 → A f ≠ 0 ∧ P'.valuationIdentity (A f) = P'.valuationIdentity f - 1

def PlaceGenusCondition_5 : Prop := FrameGenusCondition_6 fun k F _ _ _ _ X Q => (∀ y : PlaceImpl k F, ∃ d a, ValuationIdentityAevalIffCondition y d a) →
  ∀ Δ, Q.ZModRangeCondition Δ → ∀ (o : PlaceImpl k F) (m : ℤ) (i : ℕ), m ≤ 4 * genusImpl k F - 4 →
  ∀ s ∈ box (pImpl k (.single o m)) (pImpl k (.single o m)) ⊓ valuationBound_4 X.D i, s ≠ 0 → ∀ P', Q.AlgebraMapCondition_6 P' →
    (0 ≤ P'.valuationIdentity (Q.ι s) ∧ P'.valuationIdentity (Q.ι s) ≤ 6 * genusImpl k F - 6) ∧
    (∃ s' ∈ SSImpl X 12 12 i, s' ≠ 0 ∧ P'.valuationIdentity (Q.ι s') = P'.valuationIdentity (Q.ι s)) ∧
    (P' ≠ Δ → ∃ s' ∈ SSImpl X 12 12 i, s' ≠ 0 ∧ P'.valuationIdentity (Q.ι s') = 0)

def PlaceGenusCondition_2 : Prop := FrameGenusCondition_6 fun k F _ _ _ _ _ Q => (∀ y : PlaceImpl k F, ∃ d a, ValuationIdentityAevalIffCondition y d a) →
  ∀ Δ, Q.ZModRangeCondition Δ → Q.LeadInlCarrier Δ 12 12 0 ∧ ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genusImpl k F →
    ∃ j₀ ≥ j, j₀ + 6 ≤ 6 * genusImpl k F ∧ Q.LeadInlCarrier Δ 12 12 j₀

def PlaceGenusCondition_7 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => (∀ y : PlaceImpl k F, ∃ d a, ValuationIdentityAevalIffCondition y d a) →
  ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genusImpl k F → ∃ j₀ ≥ j, ∃ c ≥ 24, ∀ n i : ℕ, i < n * j₀ →
    FullImpl X (12 * n + c : ℕ) (12 * n + 24 : ℕ) i

def SumsValuationBoundCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X _ S M => ∀ (a a' : ℤ) (i : ℕ) v,
  (∀ s ∈ sumsImpl Ω {q | M.mvPolynomialEqEval_2 X a v q ≤ 1} {q | M.mvPolynomialEqEval_2 X a' v q ≤ 1}, s ∈ valuationBound_4 X.D i →
    M.mvPolynomialEqEval_2 X (a + a' + i) v (idealIdentity X.D i s) ≤ 1) ∧
  ∀ (I : Type) [Fintype I] (q q' : I → F), (∀ l, M.mvPolynomialEqEval_2 X a v (q l) ≤ 1) → (∀ l, M.mvPolynomialEqEval_2 X a' v (q' l) ≤ 1) →
    ∑ l, q l ⊗ₜ[Ω] q' l ∈ valuationBound_4 X.D i → ∑ l, M.ratFuncEqTop X a (q l) v ⊗ₜ[L] M.ratFuncEqTop X a' (q' l) v ∈ valuationBound_4 (S.X v).D i

def NumberFieldFinrankCondition_12 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b _ M => (∀ c, b c ≤ 1 → ∃ c', b (c - algebraMap L Ω c') < 1) ∧
  ∀ (n : ℤ) v, PeriodPairMatrixPrimData b (M.mvPolynomialEqEval_2 X n v) (X.R n 0) ∧ (∀ (c : Ω) q, M.mvPolynomialEqEval_2 X n v (c • q) = b c * M.mvPolynomialEqEval_2 X n v q) ∧
  (∀ q, M.mvPolynomialEqEval_2 X n v q ≤ 1 → (M.ratFuncEqTop X n q v ≠ 0 ↔ M.mvPolynomialEqEval_2 X n v q = 1)) ∧
  (1 ≤ n → PeriodPairMatrixPrimData b (sSupInProof X n b) (X.R n 0) ∧ ∀ q ∈ X.R n 0, M.mvPolynomialEqEval_2 X n v q ≤ sSupInProof X n b q) ∧
  ∀ (r : ℕ) (e : Fin r → F), (UnivSupCondition b (M.mvPolynomialEqEval_2 X n v) e → LinearIndependent L fun l => M.ratFuncEqTop X n (e l) v) ∧
    ∀ (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.mvPolynomialEqEval_2 X n v (e l) ≤ 1) → (∀ l, b (c l - algebraMap L Ω (c' l)) < 1) →
      M.ratFuncEqTop X n (∑ l, c l • e l) v = ∑ l, c' l • M.ratFuncEqTop X n (e l) v

def TopIdentityTailGtCondition : Prop := GenusFrameCondition fun _ Ω _ _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, ∀ (a a' : ℤ) (i N : ℕ),
  2 ≤ a → 2 ≤ a' → ∀ s ∈ sumsTailGt X b a a' i, ∀ (c : Ω), ∀ y ∈ tailGt (sSupInProof X (a + a' + i) b) (X.R (a + a' + i) 0),
  c ≠ 0 → idealIdentity X.D i s = c • y → M.ratFuncEqTop X (a + a' + i) y β.1 ≠ 0 →
  β.2.valuationIdentity (M.ratFuncEqTop X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) ≤ N → (i - N : ℝ) * M.differentialEqAevalAeval β / 2 ≤ logLeNatAbs (b c)

def TopIdentityGenusCondition_4 : Prop := GenusFrameCondition fun L _ _ _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, genusImpl L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (n : ℤ) (μ : ℝ≥0), 1 ≤ n → μ ≠ 0 → ∃ E : EqnLocallyOpensToBaseData L (S.K β.1),
    (E.asIdealEqP - n : ℝ) * M.differentialEqAevalAeval β ≤ logLeNatAbs μ ∧
      ∀ q ∈ X.R n 0, M.mvPolynomialEqEval_2 X n β.1 q = 1 → μ * sSupInProof X n b q ≤ 1 → M.ratFuncEqTop X n q β.1 ∈ pImpl L E

def TopIdentityGenusCondition_3 : Prop := GenusFrameCondition fun L Ω _ _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, genusImpl L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → ∀ s ∈ sumsTailGt X b a a' i, ∀ (c : Ω) y, c ≠ 0 →
  idealIdentity X.D i s = c • y → M.mvPolynomialEqEval_2 X (a + a' + i) β.1 y = 1 → (4 * i - a - a' : ℝ) * M.differentialEqAevalAeval β / 2 ≤ logLeNatAbs (b c)

def TopIdentityIccCondition : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (n : ℤ) (m : S.endInProof → ℕ) (t : S.endInProof → ℕ → L),
  (∀ v, 0 < S.d v → ∑ β ∈ S.topIdentity with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ y ∈ S.mvPowerSeries_2 n 0, ∀ β ∈ S.topIdentity, ∀ N ∈ Finset.Icc 1 (m β), β.2.aevalEqZero_4 β.2.aevalIff_4 N (y β.1 * S.gen β ^ n) = t β N

def IdealBirationalCondition : Prop := GenusFrameCondition fun _ Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ (n : ℤ) (m : S.endInProof → ℕ) (r : ℕ) (e : Fin r → F),
  2 ≤ n → Submodule.span Ω (Set.range e) = X.R n 0 → UnivSupCondition b (sSupInProof X n b) e →
  (∀ v, 0 < S.d v → ∑ β ∈ S.topIdentity with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ φ : {p : S.endInProof × ℕ // p.1 ∈ S.topIdentity ∧ p.2 ∈ Finset.Icc 1 (m p.1)} → Fin r, Function.Injective φ ∧
      ∀ p, M.ratFuncEqTop X n (e (φ p)) p.1.1.1 ≠ 0 ∧ p.1.1.2.valuationIdentity (M.ratFuncEqTop X n (e (φ p)) p.1.1.1 * S.gen p.1.1 ^ n) ≤ p.1.2

def DepLamCondition : Prop := GenusFrameCondition fun _ Ω F _ _ _ _ _ _ X b _ _ => ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → FullImpl X a a' i →
  ∃ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω), LenSubfieldCondition X b a a' i e c ∧ logInProof X b a a' i = ∑ l, logLeNatAbs (b (c l))

def TopIdentityCondition_2 : Prop := GenusFrameCondition fun _ Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F)
  (c : Fin r → Ω) (τ : S.endInProof → ℝ), 3 ≤ a → 3 ≤ a' → LenSubfieldCondition X b a a' i e c → (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
  (∀ v, ∑ β ∈ S.topIdentity with β.1 = v, τ β ≤ S.d v) →
    (∑ β ∈ S.topIdentity, (2 * τ β - τ β ^ 2) * M.differentialEqAevalAeval β / 2) * (i * (i - 1) / 2) ≤ ∑ l, logLeNatAbs (b (c l))

def TopIdentityGenusCondition_2 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, genusImpl L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F) (c : Fin r → Ω), 2 ≤ a → 2 ≤ a' → LenSubfieldCondition X b a a' i e c →
    i * ((4 * i - a - a') * M.differentialEqAevalAeval β / 2) ≤ ∑ l, logLeNatAbs (b (c l))

def GenusFullCondition : Prop := FrameCondition_4 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genusImpl Ω F → ∀ p, EtaleCoordinatesTopIdentityCondition L X b p →
  ∀ a a' i : ℕ, 3 ≤ a' → a' ≤ a → FullImpl X a a' i → p * (((i * (i - a) : ℕ) : ℝ) / 2) ≤ logInProof X b a a' i

def NumberFieldFinrankCondition_13 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ p : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition p →
  (∀ b, EtaleCoordinatesTopIdentityCondition L C.X b.1 (p b)) → ∀ (a a' n : ℕ) (α α' : ℝ), 3 ≤ a' → a' ≤ a → (∀ i < n, FullImpl C.X a a' i) →
  FinrankIntegralIdentityCondition (C.ν a) (C.X.R a 0) α → FinrankIntegralIdentityCondition (C.ν a') (C.X.R a' 0) α' →
    eNNRealLeBall p * ∑ i ∈ Finset.range n, ((i * (i - a) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, integralIdentity_2 (C.ν (a + a' + i)) (C.X.R (a + a' + i) 0) +
        |α + α'| * (4 * genusImpl Ω F ^ 2 * a * a')

def SystemLeadCondition_2 : Prop := SubMatrixLowRelEqCases
def ArithmeticCondition_118 : Prop := Inter
def ArithmeticConditionInterCondition_2 : Prop := SubmoduleSpanCondition_32
def ArithmeticConditionInterCondition_3 : Prop := ValuationSpanCondition
def ArithmeticConditionInterCondition_5 : Prop := ValuationSpanCondition → ValuationSubmoduleCondition_3
def ArithmeticConditionInterCondition_4 : Prop := NormValuationMeanVData → ValuationSpanCondition → ValuationSubmoduleCondition_3 → SubmoduleBoxCondition
def ArithmeticConditionInterCondition : Prop := NormValuationMeanVData → PairAnalyticOnNhdCondition
def InterConditionCenterInvariant : Prop := NormValuationMeanVData → InterPairCondition
def ArithmeticCondition_42 : Prop := ContinuousDifferentiableAtCondition
def InterCondition_6 : Prop := TotalDegreeCondition_2
def ArithmeticAllDegreesFormCondition_13 : Prop := ValuationNatAbsCondition
def InterCondition_9 : Prop := ValuationAlgebraMapCondition_4
def InterCondition_12 : Prop := ValuationNatAbsCondition → ValuationDerivationCondition_3
def InterCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData
def InterCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_8
def InterCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → PlaceValuationIdentityCondition_8 → TotalDegreeCondition_2 → GeneralPositionArithmeticAction
def InterCondition : Prop := CardInjectiveSupportMonomialPrimes → Inter → GeneralPositionArithmeticAction → GenusBoxCondition
def InterCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → SubmodulePlaceCondition
def InterCondition_10 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → PlaceValuationIdentityCondition_8 → TotalDegreeCondition_2 → PlaceGenusCondition_3
def InterCondition_8 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → SubMatrixLowRelEqCases → Inter → GeneralPositionArithmeticAction → PlaceGenusCondition_3 → GenusMatrixConditionCondition
def ArithmeticValuationCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → SubMatrixLowRelEqCases → GenusMatrixConditionCondition_3
def ArithmeticValuationCondition_6 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_8 → PlaceDerivationCondition_2
def ArithmeticValuationCondition_10 : Prop := CardInjectiveSupportMonomialPrimes → PlaceDerivationCondition_2 → OrderDualCondition
def ArithmeticValuationCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → PlaceValuationIdentityCondition_8 → GenusPlaceCondition
def ArithmeticValuationCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → PlaceValuationIdentityCondition_8 → TotalDegreeCondition_2 → PrimeMvPolynomialCondition
def ArithmeticValuationCondition_17 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → SubMatrixLowRelEqCases → GenusPlaceCondition → PrimeMvPolynomialCondition → GenusBoxCondition_2
def CardConditionSchemeSettingCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → ExpSymSubmoduleValuationSubringData
def ArithmeticValuationCondition_12 : Prop := CardInjectiveSupportMonomialPrimes → ArithmeticValuationCondition_19
def ArithmeticValuationCondition_16 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_8 → AlgebraMapValuationIdentityCondition
def ArithmeticValuationCondition_14 : Prop := CardInjectiveSupportMonomialPrimes → AlgebraMapValuationIdentityCondition → InjectiveBoxCondition
def ArithmeticValuationCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → AlgebraMapValuationIdentityCondition → InjectiveBoxCondition → NumberFieldFinitePlaceSetupData
def ArithmeticValuationCondition_20 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_8 → AlgebraMapValuationIdentityCondition → ValuationBoundCondition_2
def ArithmeticValuationCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → AlgebraMapValuationIdentityCondition → InjectiveBoxCondition → ValuationBoundCondition_2 → MatrixConditionFinsuppCondition
def ArithmeticValuationCondition : Prop := SubmoduleSpanCondition_14
def ArithmeticValuationCondition_9 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → SubmodulePlaceCondition → AlgebraMapValuationIdentityCondition → InjectiveBoxCondition → ValuationBoundCondition_2 → MatrixConditionFinsuppCondition → SubmoduleSpanCondition_14 → GenusMatrixConditionCondition_2
def ArithmeticValuationCondition_7 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → SubMatrixLowRelEqCases → TotalDegreeCondition_2 → AlgebraMapValuationIdentityCondition → InjectiveBoxCondition → GenusBoxCondition_3
def ArithmeticValuationCondition_8 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_8 → PlaceBoxCondition
def ArithmeticValuationCondition_21 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_8 → OrderDualCondition → AlgebraMapValuationIdentityCondition → NumberFieldFinitePlaceSetupData → PlaceValuationIdentityCondition
def ArithmeticValuationCondition_18 : Prop := CardInjectiveSupportMonomialPrimes → SchemeBranchSmoothCurveIntegralData → AlgebraMapValuationIdentityCondition → InjectiveBoxCondition → ValuationBoundCondition_2 → PlaceBoxCondition → PlaceValuationIdentityCondition → PlaceGenusCondition_5
def ArithmeticConditionCondition_51 : Prop := CardInjectiveSupportMonomialPrimes → GenusBoxCondition → AlgebraMapValuationIdentityCondition → InjectiveBoxCondition → ValuationBoundCondition_2 → GenusBoxCondition_3 → PlaceGenusCondition_5 → PlaceGenusCondition_2
def ArithmeticConditionCondition_53 : Prop := ArithmeticValuationCondition_19 → NumberFieldFinitePlaceSetupData → PlaceGenusCondition_2 → GenusMatrixConditionCondition_3 → GenusMatrixConditionCondition_2 → GenusMatrixConditionCondition → PlaceGenusCondition_7
def ArithmeticConditionCondition_38 : Prop := SkelGaussSumVertexParData → SubgroupCoreConditionCondition → TotalDegreeCondition_2 → SumsValuationBoundCondition
def ArithmeticCondition_39 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → NumberFieldFinrankCondition_12
def ArithmeticValuationCondition_15 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → TopIdentityCondition → TotalDegreeCondition_2 → ValuationAlgebraMapCondition_4 → ValuationDerivationCondition_3 → TopIdentityTailGtCondition
def InterConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → NumberFieldFinrankCondition_12 → TopIdentityGenusCondition_4
def InterConditionCondition_3 : Prop := SkelGaussSumVertexParData → PairAnalyticOnNhdCondition → GenusBoxCondition_2 → SumsValuationBoundCondition → NumberFieldFinrankCondition_12 → TopIdentityGenusCondition_4 → TopIdentityGenusCondition_3
def InterConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → ExpSymSubmoduleValuationSubringData → TopIdentityIccCondition
def FamQuantitativeCondition : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubmoduleSpanCondition_32 → NumberFieldFinrankCondition_12 → TopIdentityIccCondition → IdealBirationalCondition
def InterCondition_7 : Prop := NormValuationMeanVData → SubgroupCoreConditionCondition → ValuationSubmoduleCondition_3 → SumsValuationBoundCondition → NumberFieldFinrankCondition_12 → DepLamCondition
def InterPositivityCondition_4 : Prop := SkelGaussSumVertexParData → TopIdentityTailGtCondition → IdealBirationalCondition → TopIdentityCondition_2
def InterPositivityCondition_3 : Prop := NumberFieldFinrankCondition_12 → TopIdentityGenusCondition_3 → IdealBirationalCondition → TopIdentityGenusCondition_2
def InterPositivityCondition_2 : Prop := SkelGaussSumVertexParData → DepLamCondition → TopIdentityCondition_2 → TopIdentityGenusCondition_2 → GenusFullCondition
def InterPositivityCondition : Prop :=
  CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → Inter → ValuationSubmoduleCondition_3 → SubmoduleBoxCondition → InterPairCondition → GenusFullCondition → NumberFieldFinrankCondition_13
def CardCarrierCondition : Prop := FrameDerivationCondition → GenusConditionDeltaCondition → PositivityImpl → PlaceGenusCondition_7 → NumberFieldFinrankCondition_13 → ContinuousDifferentiableAtCondition → SubgroupEquivBoxPminData

end Arithmetic.FunctionFieldCurves.SlopeInequality
