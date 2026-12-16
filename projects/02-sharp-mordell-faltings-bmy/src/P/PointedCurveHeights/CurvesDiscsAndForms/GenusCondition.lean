import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections
import P.PointedCurveHeights.CurvesDiscsAndForms.SmoothCurvePair

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial IsLocalRing
open Arithmetic.MilnorWood.Field (ValuationSubringAlgebraMapCondition PerfectFieldOrderCondition)
open scoped LaurentSeries

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def IdealValuationCondition (B : Subalgebra R K) (T : Set (ValuationSubring K)) : Prop := ∃ J : Ideal B,
  (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) ∧ Module.Finite R (B ⧸ J) ∧ Algebra.FormallyUnramified R (B ⧸ J)

def lamInProof (𝒜 : Set (Subalgebra R K × K)) (T : Set (ValuationSubring K)) : Prop := ∀ c ∈ 𝒜, ∃ J : Ideal c.1,
  (∀ f ∈ J, ∀ P ∈ T, (c.1 : Set K) ⊆ P → P.valuation f.1 < 1) ∧ Algebra.FormallyUnramified R (c.1 ⧸ J)

variable (R) in
def OverMaximalIdealCondition [IsLocalRing R] (W : ValuationSubring K) : Prop :=
  Over R W ∧ ∀ a ∈ maximalIdeal R, W.valuation (algebraMap R K a) < 1

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def EqvSetoidCondition (g : ℕ) (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (φ : V) : Prop := ∃ (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ AlgebraMapRangeCondition κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def OrderCondition (g : ℕ) (w : AbsoluteValue k ℝ) (j : K →ₐ[k] k⸨X⸩) {V : ValuationSubring K} (φ : V) : Prop :=
  EqvSetoidCondition g w φ ∧ ValuationSubringAlgebraMapCondition j φ.1 ∧ (j φ.1).order < 0

def ValuationSubringOrderCondition_3 (g : ℕ) (w : AbsoluteValue k ℝ) (O : ValuationSubring k) (j : K →ₐ[k] k⸨X⸩)
    (T : Set (ValuationSubring K)) : Prop := ∃ (V : ValuationSubring K) (φ : V), OrderCondition g w j φ ∧ IdealValuationCondition (existsCharZeroIsAlgClosed_2 O φ.1) T

end

def valuationSubringFunctionField {X : Scheme.{0}} [IsIntegral X] (T : Set X) : Set (ValuationSubring X.functionField) :=
  {W | ∃ y ∈ T, W.toSubring = localRing y}

def NumberFieldFinitePlaceCondition_44 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ℕ) (_ : FinitePlace F)
    (_ : ValuationSubring F) (_ : K →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (g : ℕ) (w : FinitePlace F) (O : ValuationSubring F) (j : K →ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) →
    AlgebraMapRangeCondition F K g → (∃ t, (j t).order = 1) → P g w O j

structure ModelValuationSubringSubalgebraData {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) (P₀ : ValuationSubring M.K) (T : Set (ValuationSubring M.K))
    (B : Subalgebra M.O M.K) : Prop where
  finite : T.Finite
  off : P₀ ∉ T
  place : ∀ P ∈ insert P₀ T, Over M.F P ∧ P ≠ ⊤
  powDvdIdeal : lamInProof M.valuationConditionIff (insert P₀ T)
  mem : ∀ f, f ∈ B ↔ f ∈ Γ.V ∧ ∀ P ≠ P₀, Over M.F P → f ∈ P
  specIdentity : SubalgebraFiniteTypeFiniteTypeQuot (Algebra.adjoin M.F (B : Set M.K))
  fibre : ∃ B' : Subalgebra M.AlgebraicClosureMvPolynomialCarrier Γ.L, (B' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ B} ∧ SubalgebraFiniteTypeFiniteTypeQuot B'

def OrderTranscendentalCondition : Prop := PerfectFieldOrderCondition fun {k K} _ _ _ _ j => ∀ (y : K) (n : ℕ), ValuationSubringAlgebraMapCondition j y → (j y).order = -(n : ℤ) →
  0 < n → Transcendental k y ∧ finrank k⟮y⟯ K = n ∧ ∀ f, f ∈ existsCharZeroIsAlgClosed_2 k y ↔ ValuationSubringAlgebraMapCondition j f

def PerfectFieldTranscendentalCondition : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ u : K, Transcendental k u → k⟮u⟯ = ⊤ → AlgebraMapRangeCondition k K 0 ∧ existsCharZeroIsAlgClosed_2 k u = Algebra.adjoin k {u}) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, AlgebraMapRangeCondition k K 0 → (∃ t, (j t).order = 1) → (∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0) ∧
      ∀ u : K, k⟮u⟯ = ⊤ → (j u).order < 0 → ValuationSubringAlgebraMapCondition j u ∧ (j u).order = -1

def StepSubmoduleSystemCondition : Prop := NumberFieldFinitePlaceCondition_44 fun {F K} _ _ _ _ g w _ j => ∀ (V : ValuationSubring K) (φ : V), EqvSetoidCondition g w.1 φ →
  ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), GenusImpl.CoeffCondition_4 μ Φ ∧
    (∀ f, ValuationSubringAlgebraMapCondition j f → (f ∈ V ↔ ∀ n, w ((Φ (j f)).coeff n) ≤ 1)) ∧ ∀ n : ℕ, 2 * g ≤ n → ∃ f : V, ValuationSubringAlgebraMapCondition j f.1 ∧
      (Φ (j f.1)).order = -(n : ℤ) ∧ (Φ (j f.1)).leadingCoeff = 1 ∧ (0 < n → OrderCondition g w.1 j f)

def ValuationSubringSmoothCondition : Prop := NumberFieldFinitePlaceCondition_44 fun {_ K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V), EqvSetoidCondition g w.1 φ →
  ∀ ψ ∈ ({φ.1, φ.1⁻¹} : Set K), Algebra.Smooth O (existsCharZeroIsAlgClosed_2 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

def ValuationSubringOrderCondition_2 : Prop := NumberFieldFinitePlaceCondition_44 fun {F K} _ _ _ _ g w O j => ∀ (V : ValuationSubring K) (φ : V), OrderCondition g w.1 j φ →
  (∀ f, f ∈ existsCharZeroIsAlgClosed_2 O φ.1 ↔ ValuationSubringAlgebraMapCondition j f ∧ f ∈ V) ∧ Algebra.adjoin F (existsCharZeroIsAlgClosed_2 O φ.1 : Set K) = existsCharZeroIsAlgClosed_2 F φ.1 ∧
    (∀ f ∈ existsCharZeroIsAlgClosed_2 F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ existsCharZeroIsAlgClosed_2 O φ.1) ∧
      ∃ s : existsCharZeroIsAlgClosed_2 O φ.1⁻¹ →ₐ[O] O, ∀ b, 0 ≤ (j b.1).order ∧ (s b : F) = (j b.1).coeff 0

def ValuationSubringSurjectiveCondition_4 : Prop := NumberFieldFinitePlaceCondition_44 fun {F K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V) (κ L : Type)
  [Field κ] [Field L] [Algebra κ L] (ρ : V →+* L), EqvSetoidCondition g w.1 φ → Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range →
    Transcendental κ (ρ φ) ∧ ρ '' {f | f.1 ∈ existsCharZeroIsAlgClosed_2 O φ.1} = existsCharZeroIsAlgClosed_2 κ (ρ φ)

def ModelValuationSubringCondition_6 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) (W : ValuationSubring M.K), OverMaximalIdealCondition M.O W →
  ∃ Q A, ValuationSubringAbsoluteValueData Γ Q A ∧ DominatesImpl W (A : Set M.K)

def ModelValuationSubringCondition_7 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) Q A (T : Set (ValuationSubring M.K)), ValuationSubringAbsoluteValueData Γ Q A →
  lamInProof M.valuationConditionIff T → (∀ P ∈ T, Over M.F P ∧ P ≠ ⊤) → ∀ P ∈ T, (A : Set M.K) ⊆ P →
    (∀ P' ∈ T, (A : Set M.K) ⊆ P' → P' = P) ∧ ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) < 1 →
      ∃ c ∈ maximalIdeal M.O, ∃ a ∈ A, P.valuation (f.1 - c • a) < 1

def ModelValuationCondition : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) P₀ T B, ModelValuationSubringSubalgebraData Γ P₀ T B → ∀ P ∈ T, ∀ W ≤ P, OverMaximalIdealCondition M.O W →
  (∀ y, W.valuation y < 1 → ∃ c ∈ maximalIdeal M.O, ∃ y' ∈ W, y = c • y') ∧ ∀ Q A, ValuationSubringAbsoluteValueData Γ Q A →
    DominatesImpl W (A : Set M.K) → B ≤ A ∧ ∀ y, y ∈ W ↔ ∃ a ∈ A, P.valuation (y - a) < 1

def ModelValuationCondition_2 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) P₀ T B, ModelValuationSubringSubalgebraData Γ P₀ T B → ∀ y,
  (∀ P ∈ T, ∀ W ≤ P, OverMaximalIdealCondition M.O W → y ∈ W) → ∃ b ∈ B, ∀ P ∈ T, ∀ W ≤ P, OverMaximalIdealCondition M.O W → W.valuation (y - b) < 1

def PerfectFieldResidueFieldCondition : Prop := IsDomainIsDiscreteValuationRing_7 fun O F _ _ _ _ => PerfectField F → PerfectField (ResidueField O) → ∀ (E : Type)
  [CommRing E] [IsReduced E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  (C : Subalgebra O E) (π : O), Irreducible π → C ≤ integralClosure O E →
  (∀ e ∈ integralClosure O E, ∃ c ∈ C, ∃ e' ∈ integralClosure O E, e = c + π • e') →
  (∀ e ∈ integralClosure O E, ∀ e' ∈ integralClosure O E, e ^ 2 = π • e' → ∃ e'' ∈ integralClosure O E, e = π • e'') →
    Module.Finite O C ∧ Algebra.FormallyUnramified O C

def ModelCondition_11 : Prop := ∀ (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) P₀ T B, ModelValuationSubringSubalgebraData Γ P₀ T B → IdealValuationCondition B T

def SubalgebraValuationSubringCondition_6 : Prop := NumberFieldFinitePlaceCondition_44 fun {F K} _ _ _ _ g w O j => ∀ (𝒜 : Set (Subalgebra O K × K))
  (P₀ : ValuationSubring K) (T : Set (ValuationSubring K)), UnivRelativeInequalityAtCondition 𝒜 → (∀ f, 0 ≤ (j f).order ↔ f ∈ P₀) → T.Finite →
  P₀ ∉ T → (∀ P ∈ T, Over F P ∧ P ≠ ⊤) → lamInProof 𝒜 (insert P₀ T) → ValuationSubringOrderCondition_3 g w.1 O j T

def ValuationSubringIdealCondition_10 : Prop := NumberFieldFinitePlaceCondition_44 fun {_ K} _ _ _ _ g w O j => ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff j)), (∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    ValuationSubringOrderCondition_3 g w.1 O j T → DivisorReduction g I w.1

def SubalgebraToSubringCondition_2 : Prop := NumberFieldFinitePlaceCondition_44 fun {F K} _ _ _ _ g w O j => 0 < g → ∀ (ι : regularOff j →ₐ[F] F⸨X⸩) (μ : F)
  (B : Subalgebra O.toSubring (regularOff j)), IsDisc g w.1 ι μ → (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) →
  Submodule.span F (B : Set (regularOff j)) = ⊤ → Algebra.Smooth O.toSubring B → ∃ (V : ValuationSubring K) (φ : V),
    OrderCondition g w.1 j φ ∧ ∀ f (a : regularOff j), j f = a.1 → (a ∈ B ↔ f ∈ V)

def ValuationSubringIdealCondition_9 : Prop := NumberFieldFinitePlaceCondition_44 fun {_ K} _ _ _ _ g w O j => 0 < g → ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff j)), (∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    DivisorReduction g I w.1 → ValuationSubringOrderCondition_3 g w.1 O j T

def IsLocalRingMonicCondition : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : O[X]), g.Monic →
  (Algebra.FormallyUnramified O (AdjoinRoot g) ↔ IsUnit g.discr)

def OrderValuationSubringCondition_2 : Prop := NumberFieldFinitePlaceCondition_44 fun {F K} _ _ _ _ g w O j => g = 0 → (∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 →
  ∃ (V : ValuationSubring K) (φ : V), φ.1 = y ∧ OrderCondition g w.1 j φ ∧ existsCharZeroIsAlgClosed_2 O y = Algebra.adjoin O {y}) ∧
    ∀ (V : ValuationSubring K) (φ : V), OrderCondition g w.1 j φ →
      ∃ y : K, F⟮y⟯ = ⊤ ∧ (j y).order < 0 ∧ existsCharZeroIsAlgClosed_2 O φ.1 = Algebra.adjoin O {y}

def ValuationSubringOrderCondition : Prop := NumberFieldFinitePlaceCondition_44 fun {F K} _ _ _ _ g w O j => g = 0 → ∀ (T : Set (ValuationSubring K)) (u : K)
  (f : F[X]), F⟮u⟯ = ⊤ → (j u).order < 0 → f.Monic → (∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) →
    (ValuationSubringOrderCondition_3 g w.1 O j T ↔ MvPolynomialSubtypeCondition f w)

def CardFilterCardCondition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (y : C.X) (W : ValuationSubring C.field),
  W.toSubring = localRing y → (∀ f, VanishesAt y f ↔ W.valuation f < 1) ∧ (IsClosed {y} ↔ W ≠ ⊤) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω), Function.Surjective ρ →
      (∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) → C.hom.residueDegree y = finrank F Ω

def IsIntegralFunctionFieldCondition : Prop := AlgebraicNumbersDerivationCondition fun {F} _ C O 𝒳 t i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  (∀ a : O, e (constants t a) = algebraMap F C.field a) ∧ ∀ y, e '' localRing (i y) = localRing y

def SchemeIsIntegralCondition_12 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Z : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
  (e : X.functionField ≃+* K), (∀ a, e (constants t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K),
    UnivRelativeInequalityAtCondition 𝒜 ∧ lamInProof 𝒜 {P | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing y}

def PerfectFieldSmoothCurveCondition_6 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (O : ValuationSubring F)
  (φ : C.field) (G : ArithmeticOrderCarrier O φ), Transcendental F φ → ∃ i : C.X ⟶ G.X, IsPullback i C.hom G.t (spec O.subtype) ∧
    C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (existsCharZeroIsAlgClosed_2 O φ).val.toRingHom ≫ G.a

def SmoothCurveValuationSubringCondition_3 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (O : ValuationSubring F) (φ : C.field)
  (G : ArithmeticOrderCarrier O φ) (i : C.X ⟶ G.X), i ≫ G.t = C.hom ≫ spec O.subtype →
  C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (existsCharZeroIsAlgClosed_2 O φ).val.toRingHom ≫ G.a →
  ∀ (y : C.X) (W : ValuationSubring C.field), W.toSubring = localRing y →
    (∀ p : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O φ), i y = G.a p ↔ φ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1) ∧
      ∀ p : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O φ⁻¹), i y = G.b p ↔ φ⁻¹ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1

def IdealEtaleCondition_2 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ArithmeticOrderCarrier R φ)
  (J : Ideal (existsCharZeroIsAlgClosed_2 R φ)) (s : existsCharZeroIsAlgClosed_2 R φ⁻¹ →ₐ[R] R), φ ≠ 0 → Module.Finite R (existsCharZeroIsAlgClosed_2 R φ ⧸ J) →
  Algebra.Etale R (existsCharZeroIsAlgClosed_2 R φ ⧸ J) → (∀ b, b.1 = φ⁻¹ → s b = 0) → ∃ (Z : Scheme.{0}) (z : Z ⟶ G.X),
    IsClosedImmersion z ∧ Etale (z ≫ G.t) ∧ ∀ y, y ∈ Set.range z ↔
      (∃ p : PrimeSpectrum (existsCharZeroIsAlgClosed_2 R φ), J ≤ p.asIdeal ∧ y = G.a p) ∨
        ∃ p : PrimeSpectrum (existsCharZeroIsAlgClosed_2 R φ⁻¹), RingHom.ker s ≤ p.asIdeal ∧ y = G.b p

def NumberFieldPairCondition_15 (Q : ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) (_ : FinitePlace F) (_ : ValuationSubring F)
    (_ : P.C.field →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F) j, (∀ a, a ∈ O ↔ w a ≤ 1) → OrderLocalRingCondition P.x j → Q P w O j

def GenusCondition_11 : Prop := NumberFieldPairCondition_15 fun P w O j => P.SpaceDetIdentityCondition O → ValuationSubringOrderCondition_3 P.C.genus w.1 O j (valuationSubringFunctionField (P.Δ : Set P.C.X))

def GenusCondition_12 : Prop := NumberFieldPairCondition_15 fun P w O j => ValuationSubringOrderCondition_3 P.C.genus w.1 O j (valuationSubringFunctionField (P.Δ : Set P.C.X)) → P.SpaceDetIdentityCondition O

end Arithmetic.SmoothCurve
