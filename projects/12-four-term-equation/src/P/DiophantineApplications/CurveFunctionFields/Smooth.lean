module
public import P.DiophantineApplications.CurveFunctionFields.PowerSeriesPoly
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField Arithmetic.V Finset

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

def RelIndexCondition (k : Type) [Field k] [Algebra k K] (t s : K) : Prop := s • KaehlerDifferential.D k K t ∈ regularDifferentials k K

abbrev MatrixIsSymmHermiteHermiteData.CardCarrier (𝓑 : MatrixIsSymmHermiteHermiteData k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def MatrixIsSymmHermiteHermiteData.s (𝓑 : MatrixIsSymmHermiteHermiteData k K) (a : 𝓑.CardCarrier) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def MatrixIsSymmHermiteHermiteData.SmoothImpl (𝓑 : MatrixIsSymmHermiteHermiteData k K) : Prop := ∀ a, RelIndexCondition k 𝓑.t (𝓑.s a)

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

def PadicAlgClCondition.intermediateFieldGt {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : PadicAlgClCondition D ι) (I : Set ι) : IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

variable {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι))

def inlIdentity (j : 𝓑.CardCarrier ⊕ ι) (a : 𝓑.CardCarrier) : P.L := P.x j (𝓑.s a)

def aevalIff_8 (a : 𝓑.CardCarrier) : Derivation k P.L P.L :=
  ∑ j, (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j • P.pd (.inl j)

def mvPolynomialCardCarrier_2 (p : MvPolynomial 𝓑.CardCarrier P.L) : MvPolynomial 𝓑.CardCarrier P.L :=
  ∑ a, MvPolynomial.X a * ∑ β ∈ p.support, MvPolynomial.monomial β (aevalIff_8 P a (p.coeff β))

def coeffImpl (f : P.L) (m : ℕ) : MvPolynomial 𝓑.CardCarrier P.L :=
  ((m.factorial : P.L)⁻¹) • (mvPolynomialCardCarrier_2 P)^[m] (MvPolynomial.C f)

def formallyUnramifiedIdeal (e : ℕ) : P.L := ∏ j, ((e : P.L) - P.x (.inl j) 𝓑.t)

def mvPolynomialCardCarrier (e D : ℕ) : MvPolynomial 𝓑.CardCarrier P.L := matrixDet_7 (coeffImpl P (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0)) D

def powerSeriesMvPolynomial_2 {M : Type} [Fintype M] (p : M → ι) (f : P.L) : PowerSeries (MvPolynomial M P.L) :=
  PowerSeries.mk fun m => filterInProof_3 (fun i => inlIdentity P (.inr (p i))) (coeffImpl P f m)

structure DimCoeffIdentityInsertPowerSeries {M : Type} [DecidableEq M] (p : M → ι) (Γ : Finset P.L) (S : SubmoduleMonoOneMemPowerSeriesData P.L M) : Prop where
  dimInProof : ∀ g ∈ Γ, g ∈ S.V 0 1
  coeffIdentity_2 : ∀ i, ∀ f ∈ P.intermediateFieldGt (insert (.inr (p i)) (Set.range Sum.inl)), P.pd (.inr (p i)) f / f ∈ S.V (Pi.single i 1) 0
  diff : ∀ i l, (P.x (.inr (p i)) 𝓑.t - P.x (.inr (p l)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0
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
  LinearIndependent k 𝓑.s ∧ (∀ s, RelIndexCondition k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.s)) ∧
    functionFieldGenus k K ≤ Fintype.card 𝓑.CardCarrier ∧ (𝓑.SmoothImpl → functionFieldGenus k K = Fintype.card 𝓑.CardCarrier) ∧
      Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def CharZeroTranscendentalCondition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : MatrixIsSymmHermiteHermiteData k K, 𝓑.t = t ∧ 𝓑.SmoothImpl

def EtaleCoordinatesFrameCurParData (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → RelIndexCondition k t s → RelIndexCondition k t (t * s) →
    ∀ σ : Fin (functionFieldGenus k K) → K, LinearIndependent k σ → (∀ a, RelIndexCondition k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (functionFieldGenus k K) ∧ IsModel G t (∑ a, σ a * (e : K) ^ a.val) ∧
        DegreeLe G (n (functionFieldGenus k K)) ∧ G.IsPrimitive

def UniformlyEncardCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (t : K),
  IsCurveFunctionField k K → D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, RelIndexCondition k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : PointImpl K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def CharZeroAdjoinCondition : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E) (y : K →ₐ[k] E),
    IsCurveFunctionField L E ∧ adjoin L (Set.range y) = ⊤ ∧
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

def CardCarrierPowerSeriesCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K) (ι : Type) [DecidableEq ι]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)),
    (∃ T : P.L →+* PowerSeries (MvPolynomial 𝓑.CardCarrier P.L), (∀ f m, PowerSeries.coeff m (T f) = coeffImpl P f m) ∧
      ∀ f, PowerSeries.derivativeFun (T f) = ∑ a, PowerSeries.C (MvPolynomial.X a) * T (aevalIff_8 P a f)) ∧
    ∀ e D, (mvPolynomialCardCarrier P e D).IsHomogeneous (D ^ 2) ∧ ∀ β, (mvPolynomialCardCarrier P e D).coeff β ∈ P.intermediateFieldGt (Set.range Sum.inl)

def CharZeroSmoothCondition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K),
  𝓑.SmoothImpl → ∀ (ι : Type) [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (D₀ : ℕ) (y : 𝓑.CardCarrier → AlgebraicClosure P.L),
    (∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ D, D₀ ≤ D → MvPolynomial.aeval y (mvPolynomialCardCarrier P e D) = 0) → y = 0

def CharZeroCardCarrierCondition_6 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : MatrixIsSymmHermiteHermiteData k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι))
    (p : M ↪ ι) (e₀ : ℕ), ∃ (Γ : Finset P.L) (A : M → ℕ → M → ℕ → P.L)
      (W : ℕ → M → ℕ → Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L) (κ : PowerSeries (MvPolynomial M P.L))
      (γ χ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
      PowerSeriesConstConstantCoeffData MvPolynomial.X (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ ∧
      (∀ e n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (formallyUnramifiedIdeal P e)) *
          (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
            γ l j • (W e l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
        powerSeries_9 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) *
          powerSeriesMvPolynomial_2 P p (formallyUnramifiedIdeal P e)) ∧
      ∀ S, DimCoeffIdentityInsertPowerSeries P p Γ S →
        (∀ (l : M) (j : ℕ) (i : M) (j' : ℕ), A l j i j' ∈ S.V (Pi.single l (j + 1 : ℤ) + Pi.single i (j' : ℤ)) 3) ∧
        ∀ e ≤ e₀, ∀ (l : M) (j : ℕ) a b, W e l j a b ∈ S.V (Pi.single l (j + 1 : ℤ)) 3

def CharZeroCardCarrierCondition_10 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : MatrixIsSymmHermiteHermiteData k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι))
    (p : M ↪ ι), ∃ Γ : Finset P.L, ∀ η > (0 : ℝ), ∃ D₀ : ℕ, ∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ D : ℕ, D₀ ≤ D →
      ∀ S, DimCoeffIdentityInsertPowerSeries P p Γ S → S.Poly (fun i => Pi.single i 1)
        (filterInProof_3 (fun i => inlIdentity P (.inr (p i))) (mvPolynomialCardCarrier P e D)) 0 (η * D ^ 2)

def ArithmeticCondition_120 : Prop := NumberFieldIsIntegralCondition → CharZeroLinearIndependentCondition
def ArithmeticCondition_170 : Prop := CharZeroTranscendentalCondition → NumberFieldIsIntegralCondition → CharZeroTranscendentalCondition_2
def ArithmeticCondition_304 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → ∃ n, EtaleCoordinatesFrameCurParData n
def ArithmeticCondition_256 : Prop := CharZeroAdjoinCondition → CharZeroDerivationCondition_4
def ArithmeticConditionCondition_26 : Prop := PowerSeriesMatrixCondition_2 → SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13 → CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CardCarrierPowerSeriesCondition → CharZeroSmoothCondition_2
def ArithmeticConditionCondition_125 : Prop := CharZeroAdjoinCondition → CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CardCarrierPowerSeriesCondition → DerivationMatrixCondition_2 → CharZeroCardCarrierCondition_6
def ArithmeticConditionCondition_62 : Prop :=
  CharZeroCardCarrierCondition_6 → CardCarrierPowerSeriesCondition → MatrixDetCondition_14 → ValuationCoeffTaylorData → PowerSeriesCondition_5 → NormedAddCommGroupInnerProduct_9 → PowerSeriesConstantCoeffCondition_4 → CharZeroCardCarrierCondition_10
def ArithmeticCondition_198 : Prop := CharZeroTranscendentalCondition → NumberFieldIsIntegralCondition → CharZeroLinearIndependentCondition → CharZeroSquarefreeCondition ∧ CharZeroTranscendentalCondition_3

end Corollaries.Curves
