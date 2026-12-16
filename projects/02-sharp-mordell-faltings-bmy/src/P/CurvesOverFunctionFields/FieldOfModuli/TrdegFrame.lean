import P.CurvesOverFunctionFields.PlacesAndReductionData.Count
import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Module IntermediateField
open scoped Classical

set_option linter.unusedVariables false

section
variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F]

def Flat (d : Derivation ℤ Ω Ω) : Prop := ∃ a : Derivation ℤ F F, RedAlgebraMapMapAlgebraMapOnFunData d a ∧ ∀ P : PlaceImpl Ω F, P.oneLeFinrank 0 (a P.aevalIff_4)

def AbsoluteValueCastCondition (σ : Ω → Ω) : Prop := ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)

def ProjectiveVarietiesCondition_3 [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) : Prop := ∀ c : ℂ, d (algebraMap ℂ Ω c) = 0

def finitePlaceEqFinrank (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range a).filter fun p => a * p.1 + b * p.2 ≤ a * b

def finsuppEqAdd (a b : ℕ) (c : ℕ × ℕ → Ω) : MvPolynomial (Fin 2) Ω :=
  .X 1 ^ a + ∑ p ∈ finitePlaceEqFinrank a b, .C (c p) * .X 0 ^ p.1 * .X 1 ^ p.2

def MvPolynomialEvalCondition_17 (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

structure CoeffConditionCondition (a b : ℕ) (c : ℕ × ℕ → Ω) (x y : F) (P : PlaceImpl Ω F) : Prop where
  eq : MvPolynomial.aeval ![x, y] (finsuppEqAdd a b c) = 0
  gen : adjoin Ω {x, y} = ⊤
  pole : P.valuationIdentity x = -a ∧ P.valuationIdentity y = -b
  reg : ∀ Q : PlaceImpl Ω F, Q ≠ P → Q.oneLeFinrank 0 x ∧ Q.oneLeFinrank 0 y

end

def IntermediateFieldAdjoinCondition_3 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K],
  (∀ (ι : Type) (y : ι → Ω), IsTranscendenceBasis K y → ∀ (d : Derivation ℤ K Ω) (v : ι → Ω),
    ∃! d' : Derivation ℤ Ω Ω, (∀ c, d' (algebraMap K Ω c) = d c) ∧ ∀ i, d' (y i) = v i) ∧
  ∀ x : Ω, IsAlgebraic K x ↔ ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω c) = 0) → d x = 0

def ExtStdCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (k' : Type) [Field k']
  [IsAlgClosed k'] (i : k →+* k'), ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (j : F →+* F'), AlgebraMapSubmoduleCondition i j

def IsAlgClosedGenusCondition : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AlgebraMapSubmoduleCondition i j →
  IrreducibleSubmoduleCondition k' F' ∧ genusImpl k' F' = genusImpl k F ∧ (∀ x, Transcendental k x → Transcendental k' (j x)) ∧
  (∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)) ∧
  (∀ P' : PlaceImpl k' F', (∃ P : PlaceImpl k F, ∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f) ∨ ∀ f, P'.oneLeFinrank 0 (j f)) ∧
  (∀ P : PlaceImpl k F, ∃! P' : PlaceImpl k' F', ∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f) ∧
  (∀ (E : EqnLocallyOpensToBaseData k F) (E' : EqnLocallyOpensToBaseData k' F'), (∀ P P', (∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f) → E' P' = E P) →
    (∀ P', (∀ f, P'.oneLeFinrank 0 (j f)) → E' P' = 0) → pImpl k' E' = .span k' (j '' pImpl k E)) ∧
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k'), RedAlgebraMapMapAlgebraMapOnFunData d a →
    (∀ c, d' (i c) = i (d c)) → ∃ a' : Derivation ℤ F' F', RedAlgebraMapMapAlgebraMapOnFunData d' a' ∧ ∀ f, a' (j f) = j (a f)

def IsAlgClosedFrameCondition : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AlgebraMapSubmoduleCondition i j →
  ∀ X : Frame k F, ∃ X' : Frame k' F', X'.x = j X.x ∧ (∀ f, X'.D (j f) = j (X.D f)) ∧
    ∀ n, X'.R n 0 = .span k' (j '' X.R n 0)

def IsAlgClosedDerivationCondition_2 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AlgebraMapSubmoduleCondition i j →
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), RedAlgebraMapMapAlgebraMapOnFunData d a →
    RedAlgebraMapMapAlgebraMapOnFunData d' a' → (∀ f, a' (j f) = j (a f)) →
      ((∀ P : PlaceImpl k F, P.oneLeFinrank 0 (a P.aevalIff_4)) ↔ ∀ P : PlaceImpl k' F', P.oneLeFinrank 0 (a' P.aevalIff_4)) ∧
      ∀ (X : Frame k F) (X' : Frame k' F'), X'.x = j X.x → ∀ q ∈ X.R 2 0, flipCondition X' a' (j q) = i (flipCondition X a q)

def IsAlgClosedDerivationCondition_3 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AlgebraMapSubmoduleCondition i j →
  ∀ f : F', (∀ (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), RedAlgebraMapMapAlgebraMapOnFunData d' a' →
    (∀ f₀, a' (j f₀) = 0) → a' f = 0) → f ∈ Set.range j

def ArithmeticSubringConditionCondition : Prop := IsAlgClosedGenusCondition ∧ IsAlgClosedFrameCondition ∧ IsAlgClosedDerivationCondition_2 ∧ IsAlgClosedDerivationCondition_3

def IsAlgClosedCondition_4 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AlgebraMapSubmoduleCondition i j →
  ∀ (σ : k ≃+* k) (τ : k' ≃+* k'), (∀ c, τ (i c) = i (σ c)) → AbsoluteValueCastCondition F σ → AbsoluteValueCastCondition F' τ

def FlatIntermediateFieldCondition : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AlgebraMapSubmoduleCondition i j →
  2 ≤ genusImpl k F → ∀ (σ : k ≃+* k) (j' : F →+* F'), AlgebraMapSubmoduleCondition (i.comp σ.toRingHom) j' → AbsoluteValueCastCondition F σ

def TendstoHeightPushCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (f : F), ∃ s : Finset k,
  ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) →
    ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧ j f = f

def IsAlgClosedToRingHomCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (Ω' F' : Type) [Field Ω']
  [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω') (j : F →+* F'),
  AlgebraMapSubmoduleCondition i.toRingHom j → ∀ μ ∈ logBound_13 Ω F, ∀ σ : Ω' ≃ₐ[ℂ] Ω', i μ ∈ logBound_13 Ω' F' ∧ (AbsoluteValueCastCondition F' σ → σ (i μ) = i μ)

def FilterExpCondition_2 : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Derivation ℤ A A), ∃ E : A →+* PowerSeries A,
  ∀ f n, PowerSeries.coeff n (E f) = ((n.factorial : ℚ)⁻¹) • a^[n] f

def MatrixAlgCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F], 2 ≤ genusImpl Ω F →
  ∀ d, ProjectiveVarietiesCondition_3 d → Flat F d → ∀ μ ∈ logBound_13 Ω F, d μ = 0

def IntermediateFieldTrdegCondition_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] (t : Ω), ElimInrCondition L t → ∀ (K : IntermediateField ℂ Ω) (r : ℕ),
  Algebra.trdeg ℂ K = (r + 1 : ℕ) → (∃ x ∈ K, Transcendental L x) →
    ∃ (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω), (d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0) ∧
      (∀ i, ProjectiveVarietiesCondition_3 (d i) ∧ d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c') ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), (∀ x ∈ K, c₀ * d₀ x + ∑ i, c i * d i x = 0) → c₀ = 0 ∧ c = 0

def FrameDerivationCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F) (ι : Type) [Fintype ι]
  (d : ι → Derivation ℤ k k) (a : ι → Derivation ℤ F F), 2 ≤ genusImpl k F → Fintype.card ι + 3 = 3 * genusImpl k F →
  (∀ i, RedAlgebraMapMapAlgebraMapOnFunData (d i) (a i)) →
    ((∀ c : ι → k, Flat F (∑ i, c i • d i) → c = 0) ↔ ∀ q ∈ X.R 2 0, (∀ i, flipCondition X (a i) q = 0) → q = 0)

def FrameGenusCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F),
  3 ≤ genusImpl k F → DerivationCondition_5 X → ∀ j : F ≃ₐ[k] F, j = 1

def CharZeroTrdegCondition_2 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g → 2 ≤ g →
  ∀ σ : Ω ≃+* Ω, (∀ μ ∈ logBound_13 Ω F, σ μ = μ) → AbsoluteValueCastCondition F σ

def ArithmeticSubringConditionCondition_2 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
  ElimInrCondition L t → ∀ N : GenElimCondition L t, (∀ j : F ≃ₐ[Ω] F, j = 1) → (∀ γ : Ω ≃ₐ[N.1] Ω, AbsoluteValueCastCondition F γ) →
    ∃ C : MvPolynomialDenCondition L F t, C.N = N

def CharZeroIntermediateFieldCondition_25 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (M E : IntermediateField K Ω),
  (M ≤ E → E.FG → M.FG) ∧ (IsAlgClosed Ω → ∀ x : Ω, (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)

def CoprimeCardCondition : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b →
  2 * (finitePlaceEqFinrank a b).card = (a - 1) * (b - 1) + 2 * (a + b) ∧ ∃ (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)),
    c (b, 0) ≠ 0 ∧ (a - 1) * (b - 1) ≤ 2 * Z.card ∧ ∀ p ∈ Z, MvPolynomialEvalCondition_17 (finsuppEqAdd a b c) p

def MvPolynomialEvalCondition_23 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℂ) (p : ι → ℂ),
  (∀ l, MvPolynomial.eval p (f l) = 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω) (x : ι → Ω)
    (s : ℕ), (∀ l, MvPolynomial.aeval x (f l) = 0) ∧
    (∀ h : MvPolynomial ι ℂ, MvPolynomial.aeval x h = 0 → MvPolynomial.eval p h = 0) ∧
    Algebra.IsAlgebraic (adjoin ℂ (Set.range x)) Ω ∧ Algebra.trdeg ℂ Ω = s ∧ Fintype.card ι ≤ s + Fintype.card κ

def NumberFieldSmoothCurveCondition_31 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (a b : ℕ) (c : ℕ × ℕ → k),
  2 ≤ a → 2 ≤ b → a.Coprime b → c (b, 0) ≠ 0 →
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IrreducibleSubmoduleCondition k F) (x y : F) (P : PlaceImpl k F), CoeffConditionCondition F a b c x y P

def PlaceCoprimeCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (a b : ℕ) (c : ℕ × ℕ → k)
  (x y : F) (P : PlaceImpl k F), 2 ≤ a → 2 ≤ b → a.Coprime b → CoeffConditionCondition F a b c x y P →
    ∀ Z : Finset (Fin 2 → k), (∀ p ∈ Z, MvPolynomialEvalCondition_17 (finsuppEqAdd a b c) p) → 2 * (genusImpl k F + Z.card) ≤ (a - 1) * (b - 1)

def IntermediateFieldEncardCondition : Prop := ∀ g a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → 2 * g ≤ (a - 1) * (b - 1) →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F) (_ : IrreducibleSubmoduleCondition Ω F) (c : ℕ × ℕ → Ω)
    (x y : F) (P : PlaceImpl Ω F) (s : ℕ), CoeffConditionCondition F a b c x y P ∧ genusImpl Ω F ≤ g ∧ Algebra.trdeg ℂ Ω = s ∧
      g + a + b ≤ s ∧ Algebra.IsAlgebraic (adjoin ℂ (c '' finitePlaceEqFinrank a b)) Ω

def FrameGenusCondition_7 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : IrreducibleSubmoduleCondition Ω F) (X : Frame Ω F) (s : ℕ), genusImpl Ω F = g ∧ Algebra.trdeg ℂ Ω = s ∧
    ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, ProjectiveVarietiesCondition_3 d → RedAlgebraMapMapAlgebraMapOnFunData d a → flipCondition X a q = 0) → q = 0

def GenusTrdegCondition_3 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : IrreducibleSubmoduleCondition Ω F), genusImpl Ω F = g ∧ Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ) ∧
    ∀ d : Derivation ℤ Ω Ω, ProjectiveVarietiesCondition_3 d → Flat F d → d = 0

def GenusTrdegCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F], 2 ≤ genusImpl Ω F →
  Algebra.trdeg ℂ Ω = (3 * genusImpl Ω F - 3 : ℕ) → (∀ d : Derivation ℤ Ω Ω, ProjectiveVarietiesCondition_3 d → Flat F d → d = 0) →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω')
    (j j' : F →+* F'), AlgebraMapSubmoduleCondition i.toRingHom j → AlgebraMapSubmoduleCondition e.toRingHom j' → Set.range i = Set.range e

def GenusIsAlgClosedCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F], 2 ≤ genusImpl Ω F →
  ∀ σ : ℕ → Ω ≃ₐ[ℂ] Ω, (∀ n, AbsoluteValueCastCondition F (σ n)) →
    ∃ (Ω' F' : Type) (_ : Field Ω') (_ : Field F') (_ : Algebra ℂ Ω') (_ : Algebra Ω' F') (_ : IsAlgClosed Ω')
      (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), AlgebraMapSubmoduleCondition i.toRingHom j ∧ AlgebraMapSubmoduleCondition e.toRingHom j' ∧
        ∀ μ μ', e μ = i μ' → {n | σ n μ = μ'}.Infinite

def ArithmeticConditionCondition_22 : Prop := IntermediateFieldAdjoinCondition_3
def ArithmeticCondition_88 : Prop := CardInjectiveSupportMonomialPrimes → ExtStdCondition
def ArithmeticSubringConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → IsAlgClosedGenusCondition
def ArithmeticSubringConditionCondition_12 : Prop := CardInjectiveSupportMonomialPrimes → IsAlgClosedGenusCondition → IsAlgClosedFrameCondition
def ArithmeticSubringConditionCondition_14 : Prop := CardInjectiveSupportMonomialPrimes → IsAlgClosedGenusCondition → IsAlgClosedFrameCondition → IsAlgClosedDerivationCondition_2
def CoreConditionCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → IntermediateFieldAdjoinCondition_3 → IsAlgClosedGenusCondition → IsAlgClosedDerivationCondition_3
def CoreConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → ArithmeticSubringConditionCondition → IsAlgClosedCondition_4
def CoreConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → IntermediateFieldAdjoinCondition_3 → ArithmeticSubringConditionCondition → FlatIntermediateFieldCondition
def FrameConditionSchemeCondition : Prop := CardInjectiveSupportMonomialPrimes → TendstoHeightPushCondition
def CoreConditionCondition_6 : Prop := ArithmeticSubringConditionCondition → IsAlgClosedToRingHomCondition
def CoreConditionCondition_4 : Prop := FilterExpCondition_2
def TopBotCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → FilterExpCondition_2 → MatrixAlgCondition
def CoreCondition_6 : Prop := IntermediateFieldAdjoinCondition_3 → IntermediateFieldTrdegCondition_2
def CoreCondition_8 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → FrameDerivationCondition_2
def CoreCondition_7 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → FrameGenusCondition_4
def CoreCondition_9 : Prop := FlatIntermediateFieldCondition → TendstoHeightPushCondition → CharZeroTrdegCondition_2
def CoreCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → TendstoHeightPushCondition → ArithmeticSubringConditionCondition_2
def CoreCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → Core → ExtStdCondition → ArithmeticSubringConditionCondition → IsAlgClosedCondition_4 → IsAlgClosedToRingHomCondition → MatrixAlgCondition → IntermediateFieldTrdegCondition_2 →
  FrameDerivationCondition_2 → FrameGenusCondition_4 → CharZeroTrdegCondition_2 → ArithmeticSubringConditionCondition_2 → NumberFieldFinrankCondition_5
def ArithmeticSubringConditionCondition_11 : Prop := CharZeroIntermediateFieldCondition_25
def ArithmeticSubringConditionCondition_9 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → IntermediateFieldAdjoinCondition_3 → TendstoHeightPushCondition → IsAlgClosedToRingHomCondition → MatrixAlgCondition → CharZeroIntermediateFieldCondition_25 → GenusLogBoundCondition
def ArithmeticSubringConditionCondition_10 : Prop := CoprimeCardCondition
def ArithmeticSubringConditionCondition_15 : Prop := MvPolynomialEvalCondition_23
def SchemeTowerConstantsCondition : Prop := CardInjectiveSupportMonomialPrimes → NumberFieldSmoothCurveCondition_31
def ArithmeticSubringConditionCondition_16 : Prop := CardInjectiveSupportMonomialPrimes → PlaceCoprimeCondition
def ArithmeticSubringConditionCondition_4 : Prop := CoprimeCardCondition → MvPolynomialEvalCondition_23 → NumberFieldSmoothCurveCondition_31 → PlaceCoprimeCondition → CharZeroIntermediateFieldCondition_25 → IntermediateFieldEncardCondition
def ArithmeticSubringConditionCondition_13 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → IntermediateFieldAdjoinCondition_3 → IntermediateFieldEncardCondition → FrameGenusCondition_7
def ArithmeticSubringConditionCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → IntermediateFieldAdjoinCondition_3 → FrameDerivationCondition_2 → FrameGenusCondition_7 → GenusTrdegCondition_3
def ArithmeticSubringConditionCondition_7 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → IntermediateFieldAdjoinCondition_3 → ArithmeticSubringConditionCondition → FrameDerivationCondition_2 → GenusTrdegCondition
def ArithmeticSubringConditionCondition_8 : Prop := CardInjectiveSupportMonomialPrimes → GenusIsAlgClosedCondition
def ArithmeticSubringConditionCondition_6 : Prop := FlatIntermediateFieldCondition → GenusTrdegCondition_3 → GenusTrdegCondition → GenusIsAlgClosedCondition → FilterConditionCondition_4

end Arithmetic.FunctionFieldCurves.FieldOfModuli
