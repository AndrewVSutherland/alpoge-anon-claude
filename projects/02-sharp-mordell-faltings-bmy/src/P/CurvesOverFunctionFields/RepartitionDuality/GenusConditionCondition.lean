import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

noncomputable def mapRangeMax (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    EqnLocallyOpensToBaseData k F :=
  EqnLocallyOpensToBaseData.wittVector_11 fun P : PlaceImpl k F => max 0 (-(P.valuationIdentity x))

noncomputable def submodulePlace (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (PlaceImpl k F → F) :=
  Submodule.span k {α | {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 (α P)}.Finite}

noncomputable def submodulePlace_2 {k F : Type} [Field k] [Field F] [Algebra k F] (E : EqnLocallyOpensToBaseData k F) :
    Submodule k (PlaceImpl k F → F) :=
  Submodule.span k {α | ∀ P : PlaceImpl k F, P.oneLeFinrank (-(E P)) (α P)}

noncomputable def wittVector_3 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (PlaceImpl k F → F) :=
  LinearMap.range (LinearMap.pi fun _ : PlaceImpl k F => (LinearMap.id : F →ₗ[k] F))

abbrev subringInProof_12 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : EqnLocallyOpensToBaseData k F) : Type :=
  ↥(submodulePlace k F) ⧸ Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 E ⊔ wittVector_3 k F)

noncomputable def finrankSubring (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : EqnLocallyOpensToBaseData k F) : ℕ :=
  Module.finrank k (subringInProof_12 k E)

def FiniteDimensionalLinearMapCondition {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : Prop :=
  ∃ n : ℕ, FiniteDimensional k (LinearMap.range (φ ^ n))

noncomputable def linearMapTrace_2 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : k :=
  if h : FiniteDimensionalLinearMapCondition φ then
    LinearMap.trace k _ (φ.restrict (p := LinearMap.range (φ ^ Nat.find h))
      (q := LinearMap.range (φ ^ Nat.find h)) (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩))
  else 0

noncomputable def arithmeticInProof_187 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π f g : V →ₗ[k] V) : k :=
  linearMapTrace_2 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f)

def AlgebraMapTranscendentalCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) →
    Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

def PlaceIsDiscreteValuationRing : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F),
  IsDiscreteValuationRing P.R

def AlgebraMapPlaceCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ P : PlaceImpl k F, 0 < P.valuationIdentity x

def PlaceValuationIdentityCondition_13 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P Q : PlaceImpl k F),
  P ≠ Q → ∃ z : F, z ≠ 0 ∧ 0 < P.valuationIdentity z ∧ Q.valuationIdentity z ≤ 0

def PlaceValuationIdentityCondition_14 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (S : Finset (PlaceImpl k F)) (P : PlaceImpl k F), P ∈ S →
    ∃ u : F, u ≠ 0 ∧ 0 < P.valuationIdentity u ∧ ∀ Q ∈ S, Q ≠ P → Q.valuationIdentity u < 0

def PlaceAlgebraMapCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (x : F)
  (S : Finset (PlaceImpl k F)), (∀ c : k, x ≠ algebraMap k F c) →
    ∑ P ∈ S, max 0 (P.valuationIdentity x) ≤ (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def FinrankCondition_8 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (A B : EqnLocallyOpensToBaseData k F), A ≤ B →
    (Module.finrank k (pImpl k B) : ℤ) ≤ Module.finrank k (pImpl k A) + (B - A).asIdealEqP

def AlgebraMapFinrankCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ c : ℤ, ∀ r : ℕ,
    (r : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F - c ≤
      Module.finrank k (pImpl k ((r : ℤ) • mapRangeMax k x))

def FinrankCondition_13 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F],
  ∃ γ : ℤ, ∀ E : EqnLocallyOpensToBaseData k F, E.asIdealEqP + 1 - γ ≤ Module.finrank k (pImpl k E)

def FiniteDimensionalSubringCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (A B : EqnLocallyOpensToBaseData k F), A ≤ B → FiniteDimensional k (subringInProof_12 k A) →
    FiniteDimensional k (subringInProof_12 k B) ∧ (finrankSubring k A : ℤ) - finrankSubring k B =
      (B - A).asIdealEqP - ((Module.finrank k (pImpl k B) : ℤ) - Module.finrank k (pImpl k A))

def FiniteDimensionalSubringCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F],
  ∃ γ : ℤ, ∀ E : EqnLocallyOpensToBaseData k F, FiniteDimensional k (subringInProof_12 k E) ∧
    (Module.finrank k (pImpl k E) : ℤ) - finrankSubring k E = E.asIdealEqP + 1 - γ

def LamPlaceCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (lam mu : (PlaceImpl k F → F) →ₗ[k] k) (E E' : EqnLocallyOpensToBaseData k F),
    (∀ α ∈ submodulePlace_2 E ⊔ wittVector_3 k F, lam α = 0) → (∀ α ∈ submodulePlace_2 E' ⊔ wittVector_3 k F, mu α = 0) →
    (∃ α ∈ submodulePlace k F, lam α ≠ 0) → ∃ f : F, ∀ α ∈ submodulePlace k F, mu α = lam (fun P => f * α P)

def FrameLamCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (Φ : Frame k F),
  ∃ lam : (PlaceImpl k F → F) →ₗ[k] k,
    (∀ α ∈ submodulePlace k F, ∀ S : Finset (PlaceImpl k F), (∀ P ∉ S, P.oneLeFinrank (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.finrankBound P (α P)) ∧ ∀ α ∈ wittVector_3 k F, lam α = 0

def FrameFinrankSubringCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (E : EqnLocallyOpensToBaseData k F), finrankSubring k E = Module.finrank k (pImpl k (Φ.K - E))

def FrameFinrankCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F), Module.finrank k (submoduleInProof_239 k F) = Module.finrank k (pImpl k Φ.K)

def FrameSupportCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (Φ : Frame k F),
  (Function.support fun P : PlaceImpl k F => -(P.valuationIdentity (Φ.D P.aevalIff_4))).Finite

def PlaceDerivationCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ∃ c : ℤ, ∀ f : F, P.oneLeFinrank 0 f → P.oneLeFinrank (-c) (a f)

def IsAlgClosedCharZeroCondition_24 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], IrreducibleSubmoduleCondition k (RatFunc k)

def SubmoduleFiniteDimensionalCondition_2 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
  (W : Submodule k V) (n : ℕ) (h : ∀ v ∈ W, φ v ∈ W), FiniteDimensional k W →
    (∀ v, (φ ^ n) v ∈ W) → FiniteDimensionalLinearMapCondition φ ∧ linearMapTrace_2 φ = LinearMap.trace k W (φ.restrict h)

def SubmoduleFiniteDimensionalCondition_3 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
  (A B : Submodule k V) (π f g : V →ₗ[k] V), (∀ v, π v ∈ A) → (∀ v ∈ A, π v = v) →
    FiniteDimensional k ↥(A ⊓ B) → FiniteDimensional k (V ⧸ (A ⊔ B)) →
    (∀ v ∈ B, f v ∈ B) → (∀ v ∈ B, g v ∈ B) → f ∘ₗ g = g ∘ₗ f →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, f a ∈ A ⊔ W) →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, g a ∈ A ⊔ W) →
    FiniteDimensionalLinearMapCondition (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f) ∧ arithmeticInProof_187 π f g = 0

def FramePlaceCondition_11 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (P : PlaceImpl k F) (f g : F) (π : F →ₗ[k] F), (∀ v, π v ∈ P.R) → (∀ v ∈ P.R, π v = v) →
    FiniteDimensionalLinearMapCondition (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) ∧
    arithmeticInProof_187 π (LinearMap.mulLeft k f) (LinearMap.mulLeft k g) = Φ.finrankBound P (f * Φ.D g)

def ArithmeticCondition_503 : Prop := AlgebraMapTranscendentalCondition

def ArithmeticCondition_398 : Prop := CharZeroIsAlgebraicCondition_3

def ArithmeticCondition_586 : Prop := TranscendentalIntermediateField

def ArithmeticCondition_565 : Prop := IsAlgClosedCharZeroCondition_24

def ArithmeticCondition_590 : Prop := AlgebraMapTranscendentalCondition → PlaceIsDiscreteValuationRing

def PlaceConditionCondition_35 : Prop := PlaceIsDiscreteValuationRing → PlaceValuationIdentityCondition_2 ∧ PlaceCondition ∧ PlaceValuationIdentityCondition_3 ∧ PlaceCondition_3 ∧ PlaceValuationIdentityCondition_5

def PlaceConditionCondition_19 : Prop := PlaceIsDiscreteValuationRing → AlgebraMapTranscendentalCondition → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition

def PlaceConditionCondition_13 : Prop := PlaceIsDiscreteValuationRing → AlgebraMapTranscendentalCondition → PlaceValuationIdentityCondition_2 → PlaceCondition_3 → AlgebraMapPlaceCondition_2

def PlaceConditionCondition_27 : Prop := AlgebraMapPlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → InfinitePlaceCondition

def LiftDimConditionCondition : Prop := PlaceIsDiscreteValuationRing → PlaceValuationIdentityCondition_2 → PlaceCondition_3 → PlaceValuationIdentityCondition_13

def PlaceConditionCondition_29 : Prop := PlaceValuationIdentityCondition_13 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_14

def PlaceConditionCondition_9 : Prop := PlaceValuationIdentityCondition_14 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → PlaceCondition_5

def PlaceConditionCondition_38 : Prop := PlaceCondition_5 → AlgebraMapTranscendentalCondition → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → PlaceAlgebraMapCondition →
  PlaceAlgebraMapCondition_4

def ArithmeticCondition_385 : Prop := PlaceAlgebraMapCondition_4 → PlaceValuationIdentityCondition_2 → PlaceValuationIdentityCondition_3 → PlaceValuationIdentityCondition_6

def PlaceConditionCondition_25 : Prop := AlgebraMapPlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition_2

def PlaceConditionCondition_26 : Prop := PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_2

def PlaceConditionFinrankCondition : Prop := PlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → PlaceAlgebraMapCondition → PlaceAlgebraMapCondition_2 →
  FiniteDimensionalCondition ∧ FinrankCondition_8

def PlaceConditionFinrankCondition_3 : Prop := AlgebraMapTranscendentalCondition → PlaceCondition_2 → FiniteDimensionalCondition → FinrankCondition_8 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_6 →
  PlaceCondition_5 → AlgebraMapFinrankCondition_4

def FinrankConditionCondition_2 : Prop := AlgebraMapFinrankCondition_4 → PlaceAlgebraMapCondition_4 → FiniteDimensionalCondition → FinrankCondition_8 → AlgebraMapTranscendentalCondition → PlaceValuationIdentityCondition_6 → PlaceValuationIdentityCondition_2 → AlgebraMapFiniteDimensionalCondition

def PlaceConditionCondition_40 : Prop := AlgebraMapFiniteDimensionalCondition → PlaceValuationIdentityCondition_6 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → ArithmeticCondition_127

def FinrankConditionPlaceCondition : Prop := AlgebraMapFinrankCondition_4 → AlgebraMapFiniteDimensionalCondition → ArithmeticCondition_127 → FiniteDimensionalCondition → FinrankCondition_8 → PlaceCondition_2 → PlaceValuationIdentityCondition_6 → PlaceValuationIdentityCondition_2 → PlaceCondition →
  PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceCondition_5 → FinrankCondition_13

def PlaceConditionFinrankCondition_4 : Prop := PlaceCondition_5 → FiniteDimensionalCondition → FinrankCondition_8 → PlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 →
  PlaceValuationIdentityCondition_5 → PlaceAlgebraMapCondition → FiniteDimensionalSubringCondition_3

def FinrankConditionPlaceCondition_4 : Prop := FiniteDimensionalSubringCondition_3 → FinrankCondition_13 → FiniteDimensionalCondition → FinrankCondition_8 → ArithmeticCondition_127 → PlaceCondition_2 → PlaceCondition_5 → PlaceValuationIdentityCondition_2 → PlaceCondition →
  PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition → PlaceValuationIdentityCondition_5 → FiniteDimensionalSubringCondition_2

def FinrankConditionPlaceCondition_3 : Prop := FiniteDimensionalSubringCondition_2 → FiniteDimensionalCondition → FinrankCondition_8 → PlaceCondition_2 → ArithmeticCondition_127 → PlaceValuationIdentityCondition_6 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 →
  PlaceCondition_3 → LamPlaceCondition

def PlaceConditionCondition_15 : Prop := PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition → PlaceValuationIdentityCondition_5 → PlaceValuationIdentityCondition_9 ∧ PlaceValuationIdentityCondition_10

def PlaceConditionCondition_39 : Prop := PlaceValuationIdentityCondition_9 → PlaceValuationIdentityCondition_10 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition → PlaceValuationIdentityCondition_7

def PlaceConditionCondition_33 : Prop := PlaceIsDiscreteValuationRing → PlaceValuationIdentityCondition_13 → AlgebraMapPlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → AlgebraMapTranscendentalCondition → AlgebraMapIntegralClosureCondition

def FrameConditionCondition_8 : Prop := AlgebraMapTranscendentalCondition → CharZeroIsAlgebraicCondition_3 → TranscendentalIntermediateField → FrameCondition_3

def DerivationConditionCondition_8 : Prop := AlgebraMapTranscendentalCondition → CharZeroIsAlgebraicCondition_3 → DerivationCondition_4

def FrameConditionPlaceCondition_3 : Prop := AlgebraMapIntegralClosureCondition → AlgebraMapTranscendentalCondition → FrameCondition_3 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition →
  PlaceValuationIdentityCondition_13 → PlaceDerivationCondition_3

def FrameConditionDerivationCondition_2 : Prop := PlaceDerivationCondition_3 → PlaceValuationIdentityCondition_9 → PlaceValuationIdentityCondition_10 → PlaceValuationIdentityCondition_7 → FrameCondition_3 → DerivationCondition_4 → PlaceValuationIdentityCondition_2 →
  PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition → PlaceDerivationCondition

def DerivationConditionPlaceCondition_2 : Prop := PlaceValuationIdentityCondition_6 → AlgebraMapFiniteDimensionalCondition → PlaceDerivationCondition → PlaceValuationIdentityCondition_7 → DerivationCondition_4 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 →
  PlaceValuationIdentityCondition_5 → FrameSupportCondition

def DerivationConditionFrameCondition : Prop := PlaceDerivationCondition → PlaceValuationIdentityCondition_7 → DerivationCondition_4 → PlaceValuationIdentityCondition_2 → PlaceValuationIdentityCondition_5 → FrameSupportCondition → FrameCondition_3 → PlaceCondition →
  PlaceValuationIdentityCondition_3 → PlaceCondition_3 → FramePlaceCondition_2

def DerivationConditionFrameCondition_2 : Prop := PlaceValuationIdentityCondition_7 → PlaceValuationIdentityCondition_10 → PlaceValuationIdentityCondition_9 → PlaceDerivationCondition → DerivationCondition_4 → FrameCondition_3 → PlaceValuationIdentityCondition_2 →
  PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition → FramePlaceCondition_6

def DerivationConditionCondition_7 : Prop := DerivationCondition_4 → FramePlaceCondition_7

def PlaceConditionCondition_37 : Prop := PlaceValuationIdentityCondition_7 → PlaceValuationIdentityCondition_9 → PlaceValuationIdentityCondition_10 → FramePlaceCondition_6 → FramePlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 →
  PlaceCondition_3 → PlaceAlgebraMapCondition → PlaceValuationIdentityCondition_5 → FramePlaceCondition_3 ∧ FramePlaceCondition_9 ∧ FramePlaceCondition_5

def DerivationConditionPlaceCondition_3 : Prop := PlaceValuationIdentityCondition_7 → PlaceValuationIdentityCondition_9 → PlaceDerivationCondition → FramePlaceCondition_6 → DerivationCondition_4 → PlaceValuationIdentityCondition_2 → PlaceValuationIdentityCondition_5 → PlaceCondition →
  PlaceValuationIdentityCondition_3 → PlaceCondition_3 → FramePlaceCondition_8

def ModelConditionCondition_16 : Prop := SubmoduleFiniteDimensionalCondition_2

def ArithmeticCondition_462 : Prop := SubmoduleFiniteDimensionalCondition_2 → SubmoduleFiniteDimensionalCondition_3

def DerivationConditionPlaceCondition : Prop := SubmoduleFiniteDimensionalCondition_2 → PlaceValuationIdentityCondition_7 → PlaceValuationIdentityCondition_9 → PlaceValuationIdentityCondition_10 → PlaceDerivationCondition → DerivationCondition_4 → PlaceValuationIdentityCondition_2 →
  PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition → PlaceValuationIdentityCondition_5 → FramePlaceCondition_11

def PlaceConditionCondition_20 : Prop := SubmoduleFiniteDimensionalCondition_3 → FramePlaceCondition_11 → SubmoduleFiniteDimensionalCondition_2 → FiniteDimensionalSubringCondition_2 → PlaceAlgebraMapCondition_2 → PlaceCondition_2 → FiniteDimensionalCondition → PlaceValuationIdentityCondition_2 →
  PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → PlaceCondition_5 → FramePlaceCondition_7 → FramePlaceCondition_4

def PlaceConditionCondition_23 : Prop := FramePlaceCondition_4 → FramePlaceCondition_3 → FramePlaceCondition_9 → FrameSupportCondition → FramePlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 →
  FrameLamCondition_2

def PlaceConditionCondition_22 : Prop := LamPlaceCondition → FrameLamCondition_2 → FiniteDimensionalSubringCondition_2 → FramePlaceCondition_3 → FramePlaceCondition_9 → FramePlaceCondition_5 → FramePlaceCondition_2 → PlaceCondition_2 →
  PlaceCondition_5 → PlaceValuationIdentityCondition_9 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → PlaceAlgebraMapCondition → AddSubgroupRangeConditionCondition

def PlaceConditionCondition_5 : Prop := AddSubgroupRangeConditionCondition → FiniteDimensionalSubringCondition_2 → FrameLamCondition_2 → PlaceCondition_2 → FiniteDimensionalCondition → FramePlaceCondition_3 → FramePlaceCondition_9 → FramePlaceCondition_5 → FramePlaceCondition_2 →
  PlaceCondition_5 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → FrameFinrankSubringCondition

def FrameConditionDerivationCondition_3 : Prop := FrameCondition_3 → DerivationCondition_4 → FramePlaceCondition_2 → PlaceCondition_2 → FrameSupportCondition → PlaceDerivationCondition → PlaceValuationIdentityCondition_2 → PlaceCondition →
  PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → FrameFinrankCondition_2

def PlaceConditionCondition_28 : Prop := FiniteDimensionalSubringCondition_2 → FrameFinrankSubringCondition → FrameFinrankCondition_2 → PlaceAlgebraMapCondition_2 → PlaceCondition_2 → FiniteDimensionalCondition → PlaceValuationIdentityCondition_3 →
  FrameFinrankCondition

def PlaceConditionCondition_21 : Prop := FrameFinrankCondition → PlaceAlgebraMapCondition_2 → PlaceCondition_2 → FiniteDimensionalCondition → PlaceValuationIdentityCondition_3 → FrameGenusCondition_3

def PlaceConditionCondition_8 : Prop := ArithmeticCondition_127 → PlaceValuationIdentityCondition_6 → PlaceCondition_2 → PlaceValuationIdentityCondition_2 → ArithmeticCondition_190

def FinrankConditionPlaceCondition_2 : Prop := FrameFinrankCondition → FrameGenusCondition_3 → ArithmeticCondition_190 → FiniteDimensionalCondition → FinrankCondition_8 → PlaceCondition_2 → ArithmeticCondition_127 → PlaceValuationIdentityCondition_6 → PlaceValuationIdentityCondition_2 →
  FrameCondition_3 → InfinitePlaceCondition → GenusFinrankCondition ∧ PlaceGenusCondition_6 ∧ FinrankCondition_12

def PlaceConditionFrameCondition_2 : Prop := FrameFinrankCondition → GenusFinrankCondition → PlaceCondition_5 → PlaceCondition_2 → ArithmeticCondition_190 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 →
  PlaceCondition_3 → FrameCondition_3 → PlaceCondition_6

def PlaceConditionFrameCondition_3 : Prop := FrameFinrankCondition → FrameGenusCondition_3 → GenusFinrankCondition → AlgebraMapFiniteDimensionalCondition → PlaceCondition_2 → ArithmeticCondition_127 → PlaceValuationIdentityCondition_6 → PlaceValuationIdentityCondition_2 → FrameCondition_3 →
  PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceGenusCondition_4

def PlaceConditionCondition_16 : Prop := PlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → EtaleCoordinatesFrameCurParData

def PlaceConditionFrameCondition_4 : Prop := EtaleCoordinatesFrameCurParData → FrameFinrankCondition → GenusFinrankCondition → ArithmeticCondition_190 → PlaceCondition_2 → FiniteDimensionalCondition → PlaceValuationIdentityCondition_2 → FrameCondition_3 →
  PlaceValuationIdentityCondition_12

def PlaceConditionCondition_17 : Prop := IsAlgClosedCharZeroCondition_24 → PlaceIsDiscreteValuationRing → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → IsAlgClosedCharZeroCondition_18

def PlaceConditionFrameCondition : Prop := IsAlgClosedCharZeroCondition_24 → IsAlgClosedCharZeroCondition_18 → FrameGenusCondition_3 → FramePlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 →
  FrameCondition_3 → IsAlgClosedCharZeroCondition_16

def ArithmeticCondition_546 : Prop := AlgebraMapTranscendentalCondition → FiniteDimensionalCondition_2

def ArithmeticCondition_407 : Prop := AlgebraMapTranscendentalCondition → IntermediateFieldFiniteDimensional_13

def PlaceConditionCondition_10 : Prop := PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → FiniteDimensionalPlaceCondition

def PlaceConditionCondition_32 : Prop := FiniteDimensionalPlaceCondition → AlgebraMapFiniteDimensionalCondition → PlaceCondition_6 → PlaceValuationIdentityCondition_6 → PlaceAlgebraMapCondition_2 → AlgebraMapPlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition →
  PlaceValuationIdentityCondition_3 → PlaceCondition_3 → FiniteDimensionalPlaceCondition_2

def PlaceConditionCondition_14 : Prop := FiniteDimensionalPlaceCondition → FiniteDimensionalPlaceCondition_2 → PlaceCondition_2 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → FiniteDimensionalPlaceCondition_5

def PlaceConditionCondition_30 : Prop := FiniteDimensionalPlaceCondition_2 → FiniteDimensionalPlaceCondition → AlgebraMapIntegralClosureCondition → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → PlaceAlgebraMapCondition →
  PlaceCondition_5 → FiniteDimensionalPlaceCondition_4

def PlaceConditionCondition_31 : Prop := FiniteDimensionalPlaceCondition_2 → FiniteDimensionalPlaceCondition → FiniteDimensionalPlaceCondition_4 → AlgebraMapIntegralClosureCondition → PlaceAlgebraMapCondition → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 →
  PlaceCondition_5 → FiniteDimensionalPlaceCondition_3

def FrameConditionPlaceCondition_4 : Prop := FiniteDimensionalPlaceCondition_2 → FiniteDimensionalPlaceCondition → FrameGenusCondition_3 → FramePlaceCondition_2 → FrameCondition_3 → CharZeroIsAlgebraicCondition_3 → FrameSupportCondition → PlaceDerivationCondition →
  PlaceValuationIdentityCondition_7 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → PlaceValuationIdentityCondition_6 → PairSpaceCondition_2

def PlaceConditionCondition_6 : Prop := FiniteDimensionalPlaceCondition_2 → FiniteDimensionalPlaceCondition → PlaceCondition_5 → PlaceInjectiveIdentityCondition → FiniteDimensionalPlaceCondition_4 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 →
  PlaceCondition_3 → FiniteDimensionalIsGaloisCondition

def PlaceConditionCondition_36 : Prop := FiniteDimensionalIsGaloisCondition → FiniteDimensionalPlaceCondition_2 → FiniteDimensionalPlaceCondition → PlaceInjectiveIdentityCondition → PlaceValuationIdentityCondition_7 → PlaceValuationIdentityCondition_10 → PlaceValuationIdentityCondition_9 →
  PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceAlgebraMapCondition → AlgebraMapFieldRangeCondition

def PlaceConditionCondition_12 : Prop := FrameFinrankCondition → FrameGenusCondition_3 → GenusFinrankCondition → PlaceGenusCondition_6 → IntermediateFieldFiniteDimensional_13 → FiniteDimensionalPlaceCondition_2 → FiniteDimensionalPlaceCondition → PairSpaceCondition_2 →
  AlgebraMapFiniteDimensionalCondition → PlaceCondition_2 → PlaceValuationIdentityCondition_6 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → FrameGenusCondition_5

def ArithmeticCondition_395 : Prop := AlgebraMapTranscendentalCondition → IsDomainTensorProductCondition

def ArithmeticCondition_542 : Prop := AlgebraMapTranscendentalCondition → IsAlgClosedCondition_3

def PlaceConditionCondition_41 : Prop := PlaceIsDiscreteValuationRing → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceValuationIdentityCondition_5 → AlgebraMapIntegralClosureCondition → AlgebraMapPlaceCondition_2 →
  FiniteDimensionalPlaceCondition → StmtConditionPlaceCondition

def ArithmeticCondition_388 : Prop := CharZeroIsAlgebraicCondition_3 → TranscendentalIntermediateField → StmtConditionDerivationCondition

def PlaceConditionFinrankCondition_2 : Prop := StmtConditionPlaceCondition → PlaceCondition_2 → FiniteDimensionalCondition → FrameFinrankCondition → FrameGenusCondition_3 → GenusFinrankCondition → FinrankCondition_8 →
  FrameCondition_3 → StmtConditionPlaceCondition_2

def FrameConditionCondition_7 : Prop := StmtConditionPlaceCondition_2 → StmtConditionDerivationCondition → StmtConditionPlaceCondition → FramePlaceCondition_2 → FrameFinrankCondition → FrameSupportCondition →
  FrameCondition_3 → StmtConditionGenusCondition

def PlaceConditionCondition_3 : Prop := PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceCondition_3 → PlaceInjectiveIdentityCondition

def GenusConditionCondition_14 : Prop := PlaceInjectiveIdentityCondition → AlgebraMapTranscendentalCondition → GenusCondition_8

end Arithmetic.FunctionFieldCurves
