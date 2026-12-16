import P.PointedCurveHeights.FunctionFieldModels.SlopeOrder
import P.PointedCurveHeights.CurvesDiscsAndForms.CurveFunctionFieldsAndPlaces

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module IntermediateField Filter Polynomial TensorProduct KaehlerDifferential
open scoped LaurentSeries

section
variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K]

abbrev Over (W : ValuationSubring K) : Prop := ∀ c : R, algebraMap R K c ∈ W

def existsCharZeroIsAlgClosed_2 (t : K) : Subalgebra R K := (integralClosure (Algebra.adjoin R {t}) K).restrictScalars R

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure SubalgebraFiniteTypeFiniteTypeQuot (A : Subalgebra k K) : Prop where
  finiteType : Algebra.FiniteType k A
  isDedekindDomainInProof : IsDedekindDomain A
  fraction : IsFractionRing A K

def ElimCondition_2 (A B : Subalgebra k K) : Prop := SubalgebraFiniteTypeFiniteTypeQuot A ∧ SubalgebraFiniteTypeFiniteTypeQuot B ∧
  ∀ W : ValuationSubring K, Over k W → (A : Set K) ⊆ W ∨ (B : Set K) ⊆ W

abbrev Quot (M N : Submodule k K) : Type := M ⧸ N.submoduleOf M

abbrev H (A B : Subalgebra k K) : Type := Quot (A ⊔ B).toSubmodule (A.toSubmodule ⊔ B.toSubmodule)

variable (k)

def tailGt (Q : ValuationSubring K) (τ : K) : Submodule k K := Submodule.span k {f | Q.valuation f ≤ Q.valuation τ}

def finrankEqA (Q : ValuationSubring K) (τ : K) : ℕ := finrank k (Quot (tailGt k Q 1) (tailGt k Q τ))

def IsTranscendenceBasisMatrixCondition (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) : Prop := (∀ Q ∈ S, Over k Q) ∧
  ∀ Q, Over k Q → τ Q ≠ 0 ∧ τ Q ∈ Q ∧ (Q.valuation (τ Q) < 1 ↔ Q ∈ S)

def finrankIffProjectiveVarieties (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K :=
  Submodule.span k {y | ∀ Q, Over k Q → τ Q ^ m * y ∈ Q}

def CoeffSubfieldCondition (t : K) : Prop := Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K

def DetIdentityCondition (t s : K) : Prop := ∀ f ∈ existsCharZeroIsAlgClosed_2 k t, (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}

end

def CharZeroDerivationCondition_15 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K], TranscendentalFiniteDimensional k K → P k K

def EvenLatticeCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => (∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) ∧
  (∃ t : K, CoeffSubfieldCondition k t) ∧ ∀ t : K, CoeffSubfieldCondition k t → Function.Bijective fun s : K => s • D k K t

def SubringIsDedekindDomainCondition : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  (∀ C, A ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) → f ∈ C) ∧
  (∀ f, {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧ ∀ W : ValuationSubring K, (A : Set K) ⊆ W →
    (∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) ∧ (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)

def ClsPrimesCondition : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  ∀ (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K), (∀ P ∈ S, (A : Set K) ⊆ P) →
    ∃ f, (∀ P ∈ S, c * (f - a P) ∈ P) ∧ ∀ P ∉ S, (A : Set K) ⊆ P → f ∈ P

def TranscendentalElimConditionCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ t : K, Transcendental k t → ElimCondition_2 (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹) ∧
  (∀ W : ValuationSubring K, Over k W → ((existsCharZeroIsAlgClosed_2 k t : Set K) ⊆ W ↔ t ∈ W)) ∧
  (∀ f, f ∈ existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ existsCharZeroIsAlgClosed_2 k t) ∧
  (∀ m f, f ∈ submoduleInProof_58 k t m ↔ ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m) ∧
  finrank k (Quot (existsCharZeroIsAlgClosed_2 k t).toSubmodule ((existsCharZeroIsAlgClosed_2 k t).toSubmodule.map (LinearMap.mulLeft k t))) = finrank k⟮t⟯ K

def primeAlgebraicNumbers : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => (∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite) ∧
  (∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f) ∧
  FiniteDimensional k (algebraicClosure k K) ∧ ∀ W : ValuationSubring K, Over k W →
    (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧ ∀ τ : K, (∀ f, f ∈ tailGt k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Quot (tailGt k W 1) (tailGt k W τ)))

def LinearIndependentAdjoinCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ A B A' B' : Subalgebra k K, ElimCondition_2 A B → ElimCondition_2 A' B' →
  Nonempty (H A B ≃ₗ[k] H A' B')

def CastPosDefCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => IsFunctionFieldImpl k K → ∀ t : K, Transcendental k t →
  FiniteDimensional k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)) ∧ ∀ᶠ m in atTop,
    finrank k (submoduleInProof_58 k t m) + finrank k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)) = m * finrank k⟮t⟯ K + 1

def DepSubalgebraEndDegreeDepData : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ (t : K) (N : Submodule k K), CoeffSubfieldCondition k t →
  (∀ s, s ∈ N ↔ DetIdentityCondition k t s ∧ DetIdentityCondition k t⁻¹ (t ^ 2 * s)) → Nonempty (N ≃ₗ[k] Dual k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)))

def IsHomogeneousGenCondition_2 : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ (t : K) (W : ValuationSubring K), CoeffSubfieldCondition k t → Over k W →
  t ∈ W → ∃ x ∈ existsCharZeroIsAlgClosed_2 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
    ∀ b ∈ existsCharZeroIsAlgClosed_2 k t, u * b ∈ Algebra.adjoin k {t, x}

def ValuationSubringOverCondition_8 : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ (t x : K) (W : ValuationSubring K) (f : k[X][X]), CoeffSubfieldCondition k t →
  Over k W → t ∈ W → x ∈ W → f.Monic → f.natDegree = finrank k⟮t⟯ K → aevalAeval t x f = 0 →
  (∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧ u * y ∈ Algebra.adjoin k {t, x}) →
    ∀ s : K, s • D k K t ∈ formsOn k (W : Set K) ↔ s * aevalAeval t x (derivative f) ∈ W

def NumberFieldIsIntegralCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ t s : K, CoeffSubfieldCondition k t →
  (DetIdentityCondition k t s ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → s • D k K t ∈ formsOn k (W : Set K))

def PerfectFieldIsFunctionFieldCondition : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ g, AlgebraMapRangeCondition k K g ↔ IsFunctionFieldImpl k K ∧ finrank k (submoduleInProof_56 k K) = g) ∧ (IsFunctionFieldImpl k K →
    FiniteDimensional k (submoduleInProof_56 k K) ∧ ∀ A B : Subalgebra k K, ElimCondition_2 A B →
      FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (submoduleInProof_56 k K))

def SubalgebraSmoothCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ A : Subalgebra k K, SubalgebraFiniteTypeFiniteTypeQuot A → Algebra.Smooth k A ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)

def NumberFieldHeightOneSpectrum : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => IsFunctionFieldImpl k K →
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (Ω ⊗[k] K)

def PerfectFieldIsFunctionFieldCondition_4 (P : ∀ (k K k' K' : Type) [Field k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'], Prop) : Prop :=
  ∀ (k K k' K' : Type) [Field k] [PerfectField k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'],
    IsFunctionFieldImpl k K → Algebra.IsAlgebraic k k' → adjoin k' (Set.range (algebraMap K K')) = ⊤ → P k K k' K'

def IsPushoutIsFunctionFieldCondition : Prop := PerfectFieldIsFunctionFieldCondition_4 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => Algebra.IsPushout k K k' K' ∧
  IsFunctionFieldImpl k' K' ∧ ∀ φ : K, Transcendental k φ →
    Transcendental k' (algebraMap K K' φ) ∧ finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K

def ArithmeticSmoothCurveCondition_11 : Prop := PerfectFieldIsFunctionFieldCondition_4 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ g, AlgebraMapRangeCondition k K g → AlgebraMapRangeCondition k' K' g

def AdjoinRangeCondition_2 : Prop := ∀ (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'],
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra k' K') (_ : Algebra k K') (_ : IsScalarTower k K K')
    (_ : IsScalarTower k k' K'), adjoin k' (Set.range (algebraMap K K')) = ⊤

def InfinitePlaceExpCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => IsFunctionFieldImpl k K → ∀ Q : ValuationSubring K, Over k Q → Q ≠ ⊤ →
  ∃ y ∉ Q, ∀ Q' ≠ Q, Over k Q' → y ∈ Q'

def ValuationSubringFiniteDimensional : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∃ c : ℕ, ∀ (τ : ValuationSubring K → K) S (m : ℕ), IsTranscendenceBasisMatrixCondition k τ S →
  FiniteDimensional k (finrankIffProjectiveVarieties k τ m) ∧ finrank k (finrankIffProjectiveVarieties k τ m) ≤ c + m * ∑ Q ∈ S, finrankEqA k Q (τ Q)

def IsFunctionFieldValuationSubring : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => IsFunctionFieldImpl k K → ∀ (τ : ValuationSubring K → K) S,
  IsTranscendenceBasisMatrixCondition k τ S → S.Nonempty → ∃ (e : ℕ) (y : K), 0 < e ∧ Transcendental k y ∧
    finrank k⟮y⟯ K ≤ e * ∑ Q ∈ S, finrankEqA k Q (τ Q) ∧ ∀ m, submoduleInProof_58 k y m = finrankIffProjectiveVarieties k τ (e * m)

def TranscendentalFiniteDimensional_2 : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ (ψ : K) (m : ℕ), Transcendental k ψ →
  FiniteDimensional k (submoduleInProof_58 k ψ m) ∧ (0 < m → finrank k⟮ψ ^ m⟯ K = m * finrank k⟮ψ⟯ K) ∧
    ∀ φ ∈ submoduleInProof_58 k ψ m, Transcendental k φ → finrank k⟮φ⟯ K ≤ m * finrank k⟮ψ⟯ K

def IsDiscreteValuationRingOrder : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], (∀ P ∈ maximalIdealEqLog k K,
  IsDiscreteValuationRing P → ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, ∃ P ∈ maximalIdealEqLog k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P

def DegreeLeImpl : Prop := ∀ (k K κ L : Type) [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]
  (V : ValuationSubring K) (ρ : V →+* L) (φ : V), Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range → Transcendental κ (ρ φ) → Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧ finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K)

def MatrixCondition_5 : Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
  (g : ℕ), (AlgebraMapRangeCondition k K' g → AlgebraMapRangeCondition k K g) ∧
    (∀ w : AbsoluteValue k ℝ, ValuationSubringAlgebraMapCondition_6 K' g w → ValuationSubringAlgebraMapCondition_6 K g w) ∧
    ∀ j : K' →ₐ[k] k⸨X⸩, regularOff (j.comp (e : K →ₐ[k] K')) = regularOff j

def NumberFieldIsAlgClosureCondition_2 : Prop := ∀ (F K k L : Type) [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
  [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosure F k]
  (g : ℕ) (w : NumberField.FinitePlace F), adjoin k (Set.range (algebraMap K L)) = ⊤ → AlgebraMapRangeCondition F K g →
  ValuationSubringAlgebraMapCondition_6 K g w.1 → ∃ (cardFactorial FrameCondition : Type) (_ : Field cardFactorial) (_ : Field FrameCondition) (_ : Algebra cardFactorial FrameCondition) (_ : IsAlgClosed cardFactorial)
    (W : ValuationSubring L) (ρ : W →+* FrameCondition) (τ : W.comap (algebraMap k L) →+* cardFactorial) (x : W), Function.Surjective ρ ∧
    Function.Surjective τ ∧ (∀ a : W.comap (algebraMap k L), ρ ⟨algebraMap k L a, a.2⟩ = algebraMap cardFactorial FrameCondition (τ a)) ∧
    (∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1) ∧ AlgebraMapRangeCondition cardFactorial FrameCondition g ∧ x.1 ∈ (algebraMap K L).range ∧
    Transcendental cardFactorial (ρ x) ∧ finrank cardFactorial⟮ρ x⟯ FrameCondition = finrank k⟮x.1⟯ L ∧
    adjoin cardFactorial (ρ '' {f | f.1 ∈ (algebraMap K L).range}) = ⊤

end Arithmetic.SmoothCurve
