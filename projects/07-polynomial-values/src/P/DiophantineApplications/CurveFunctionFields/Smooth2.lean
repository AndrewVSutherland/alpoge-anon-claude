module
public import P.DiophantineApplications.CurveFunctionFields.IsModel
public import P.DiophantineApplications.CurveFunctionFields.PowerSeriesPoly

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Module Polynomial IntermediateField Arithmetic.V Finset Corollaries.Curves

structure MatrixIsSymmHermiteHermiteData (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  hOneIdentity_2 : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  algebraMapEqAeval_2 : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  hTableLeAdd : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  traceEqRepr : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  hOneIdentity : D t = 1

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def RelIndexCondition (k : Type) [Field k] [Algebra k K] (t s : K) : Prop :=
  s • KaehlerDifferential.D k K t ∈ regularDifferentials k K

abbrev MatrixIsSymmHermiteHermiteData.CardCarrier (𝓑 : MatrixIsSymmHermiteHermiteData k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def MatrixIsSymmHermiteHermiteData.natDegreeIdentity (𝓑 : MatrixIsSymmHermiteHermiteData k K) (a : 𝓑.CardCarrier) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def MatrixIsSymmHermiteHermiteData.SmoothImpl (𝓑 : MatrixIsSymmHermiteHermiteData k K) : Prop := ∀ a, RelIndexCondition k 𝓑.t (𝓑.natDegreeIdentity a)

structure PadicAlgClCondition (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  [algebra : Algebra k L]
  x : ι → K →ₐ[k] L
  independent : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
    LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set ι), Set.range (x j))) (x i ∘ f)
  adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤
  pd : ι → Derivation k L L
  hEqInProof : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0

attribute [instance] PadicAlgClCondition.field PadicAlgClCondition.charZero PadicAlgClCondition.algebra

def PadicAlgClCondition.intermediateFieldRatFunc {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : PadicAlgClCondition D ι) (I : Set ι) :
    IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

def sizeInProof_4 {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (j : 𝓑.CardCarrier ⊕ ι)
    (a : 𝓑.CardCarrier) : P.L :=
  P.x j (𝓑.natDegreeIdentity a)

end Defs

def CharZeroTranscendentalCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : MatrixIsSymmHermiteHermiteData k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)

def NumberFieldIsIntegralCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})

def CharZeroLinearIndependentCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K),
  LinearIndependent k 𝓑.natDegreeIdentity ∧ (∀ s, RelIndexCondition k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.natDegreeIdentity)) ∧
    Corollaries.Curves.functionFieldGenus k K ≤ Fintype.card 𝓑.CardCarrier ∧
      (𝓑.SmoothImpl → Corollaries.Curves.functionFieldGenus k K = Fintype.card 𝓑.CardCarrier) ∧
        Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def CharZeroTranscendentalCondition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : MatrixIsSymmHermiteHermiteData k K, 𝓑.t = t ∧ 𝓑.SmoothImpl

def EtaleCoordinatesFrameCurParData (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → RelIndexCondition k t s → RelIndexCondition k t (t * s) →
    ∀ σ : Fin (Corollaries.Curves.functionFieldGenus k K) → K, LinearIndependent k σ → (∀ a, RelIndexCondition k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (Corollaries.Curves.functionFieldGenus k K) ∧
        IsModel G t (∑ a : Fin (Corollaries.Curves.functionFieldGenus k K), (e : K) ^ (a : ℕ) * σ a) ∧
        DegreeLe G (n (Corollaries.Curves.functionFieldGenus k K)) ∧ G.IsPrimitive

def UniformlyEncardCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, RelIndexCondition k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : PointImpl K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def CharZeroAdjoinCondition : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E)
    (y : K →ₐ[k] E), IsCurveFunctionField L E ∧ adjoin L (Set.range y) = ⊤ ∧
    (∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) ∧
    ∀ (D₁ : Derivation k L L) (D₂ : Derivation k K K), ∃ D : Derivation k E E,
      (∀ c, D (algebraMap L E c) = algebraMap L E (D₁ c)) ∧ ∀ f, D (y f) = y (D₂ f)

def CharZeroDerivationCondition_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (ι : Type) [Fintype ι] [DecidableEq ι], Nonempty (PadicAlgClCondition D ι)

def DerivationRangeCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι ι' : Type)
  [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (P : PadicAlgClCondition D ι) (P' : PadicAlgClCondition D ι') (e : ι ↪ ι'),
    ∃ ψ : P.L →ₐ[k] P'.L, (∀ i f, ψ (P.x i f) = P'.x (e i) f) ∧ (∀ i g, P'.pd (e i) (ψ g) = ψ (P.pd i g)) ∧
      ∀ j, j ∉ Set.range e → ∀ g, P'.pd j (ψ g) = 0

def DerivationLinearIndependentCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι A : Type)
  [DecidableEq ι] [Fintype A] [DecidableEq A] (P : PadicAlgClCondition D ι) (e : A ↪ ι) (f : A → K), LinearIndependent k f →
    (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0

def ArithmeticCondition_120 : Prop := NumberFieldIsIntegralCondition → CharZeroLinearIndependentCondition
def ArithmeticCondition_170 : Prop := CharZeroTranscendentalCondition → NumberFieldIsIntegralCondition → CharZeroTranscendentalCondition_2
def ArithmeticCondition_304 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → ∃ n, EtaleCoordinatesFrameCurParData n
def ArithmeticCondition_256 : Prop := CharZeroAdjoinCondition → CharZeroDerivationCondition_4
def ArithmeticCondition_198 : Prop := CharZeroTranscendentalCondition → NumberFieldIsIntegralCondition → CharZeroLinearIndependentCondition → CharZeroSquarefreeCondition ∧ CharZeroTranscendentalCondition_3

end Arithmetic.CurveFunctionFields
