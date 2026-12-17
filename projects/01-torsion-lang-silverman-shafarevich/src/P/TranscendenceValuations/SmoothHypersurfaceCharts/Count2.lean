import P.TranscendenceValuations.SmoothHypersurfaceCharts.Local3
import P.TranscendenceValuations.SmoothHypersurfaceCharts.TrdegAlgebraicClosure
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubmodulePiecewiseCondition

noncomputable section

open Matrix IntermediateField Set UniformBounds UniformBoundedness.ReductionModP.J
open DynamicalSetting (AlgebraicClosureCarrier)

namespace ProjectiveVarieties.K

section Defs
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {n m q : ℕ}

def AdjoinRangeCondition_10 (y : Fin q → E) (μ : ValuationSubring E → ℕ) : Prop := adjoin k (range y) = ⊤ ∧
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) ∧ {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite

def matrixInProof_24 (z : Fin n → E) (μ : ValuationSubring E → ℕ) (w : ∀ O : ValuationSubring E, O.ValueGroup)
    (π : (Fin m → Fin n) → E) : Prop := ∀ O (u : Fin n → E) i D, IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) → subringInProof_4 (k := k) u D → ∀ I,
  O.valuation (singleIdentity_2 π (fun s a => D (I s) (z a)) * u i ^ (wt I i - wt I i ⌈/⌉ μ O)) ≤ w O

variable {k}

def ContainsSpecialLinearImpl (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (x : Fin q → E) : Prop :=
  ∃ M > 0, ∃ g ≠ 0, subalgebraInProof_8 D μ M (fun O => (ht x O)⁻¹) g

def UnivRelativeInequalityAtCondition (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (𝒜 : Set (ValuationSubring E)) : Prop :=
  (∀ O ∈ 𝒜, ∃ (u : Fin n → E) (i : Fin n), IsTranscendenceBasisValuation k O u i ∧ IooCarrierCondition O (u i)) ∧ (∀ f, {O ∈ 𝒜 | f ∉ O}.Finite) ∧
    {O ∈ 𝒜 | ¬ ∀ j, DifferentiableOnIccCondition (D j) O univ}.Finite ∧ ∀ M g, (∀ O ∈ 𝒜, ∀ π, IooCarrierCondition O π → BoundedByJacobianPower D O M (g * π ^ (M - M ⌈/⌉ μ O)) 1) → subalgebraInProof_8 D μ M (fun _ => 1) g

variable {L : Type} [Field L] [Algebra k L] [Algebra E L]

structure ValuationSubringAbsoluteValueData (O : ValuationSubring E) (μ : ℕ) (v : AbsoluteValue L ℝ) (F : Subfield L)
    (ξ : Fin n → Derivation k L L) : Prop where
  val : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b
  sub : ∀ a, algebraMap E L a ∈ F
  keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1)
  comm : ∀ i j a, ξ i (ξ j a) = ξ j (ξ i a)
  frame : ∃ (u : Fin n → E) (i : Fin n) (D : Fin n → Derivation k E E) (s : L), IsTranscendenceBasisValuation k O u i ∧ IooCarrierCondition O (u i) ∧ subringInProof_4 u D ∧
    (∀ j a, ξ j (algebraMap E L a) = (if j = i then s else 1) * algebraMap E L (D j a)) ∧
    (∀ c : ℕ, v s ^ c ≤ v (algebraMap E L (u i)) ^ (c - c ⌈/⌉ μ)) ∧
      v s ^ max μ 1 = v (algebraMap E L (u i)) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)

variable (k L) in
structure ValuationSubringSubfieldDerivation (n : ℕ) (μ : ValuationSubring E → ℕ) where
  A : AbsoluteValueIsNonarchimedeanNatData E L
  O : A.P → ValuationSubring E
  F : A.P → Subfield L
  ξ : A.P → Fin n → Derivation k L L
  emb : ∀ p, A.e p = algebraMap E L
  germ : ∀ p, ValuationSubringAbsoluteValueData (O p) (μ (O p)) (A.v p) (F p) (ξ p)

variable {μ : ValuationSubring E → ℕ}

def ValuationSubringSubfieldDerivation.co (X : ValuationSubringSubfieldDerivation k L n μ) (z : Fin n → E) (p : X.A.P) : Matrix (Fin n) (Fin n) L :=
  of fun j a => X.ξ p j (algebraMap E L (z a))

def ValuationSubringSubfieldDerivation.heightImpl (X : ValuationSubringSubfieldDerivation k L n μ) (x : Fin q → E) : ℝ :=
  ∑ᶠ p, Real.log (⨆ i, X.A.v p (algebraMap E L (SmoothHypersurfaces.ackMembership x i)))

structure DerivationMatrixPosValuationData (X : ValuationSubringSubfieldDerivation k L n μ) {r : ℕ} (η : Fin r → Derivation k E E) (c : X.A.P → Matrix (Fin r) (Fin r) L)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  ind : LinearIndependent E η
  detCondition : DetCondition_3 X.A c
  slope : MatrixLinearIndependentCondition_2 X.A c univ (-ε)
  lattice : ∀ p i, ∃ κ : Fin n → L, (∀ j, κ j ∈ X.F p ∧ X.A.v p (κ j) ≤ 1) ∧
    ∀ a, ∑ j, κ j * X.ξ p j (algebraMap E L a) = ∑ j, c p i j * algebraMap E L (η j a)
  closed : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a

def supportMemIdeal {r : ℕ} {J : Type} [Fintype J] (η : Fin r → Derivation k E E) (a b : J → E) (w : List (Fin r)) : E :=
  ∑ j, a j * w.foldr (fun i f => η i f) (b j)

def MatrixCondition_16 {r : ℕ} (η : Fin r → Derivation k E E) (x : Fin q → E) : Prop := ∃ C : ℕ, ∀ (N : ℕ) (J : Type) [Fintype J]
  (a b : J → E), (∀ j, a j ∈ Submodule.span k (range (SmoothHypersurfaces.ackMembership x)) ^ N ∧ b j ∈ Submodule.span k (range (SmoothHypersurfaces.ackMembership x)) ^ N) →
    (∀ w : List (Fin r), w.length ≤ C * N → supportMemIdeal η a b w = 0) → ∀ w, supportMemIdeal η a b w = 0

end Defs

def CharZeroSubringCondition_2 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n q : ℕ) (_ : Fin n → E) (_ : Fin n → Derivation k E E)
    (_ : Fin q → E) (_ : ValuationSubring E → ℕ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E]
  [Algebra k E] (n q : ℕ) z D y μ, subringInProof_4 z D → AdjoinRangeCondition_10 k y μ → Q k E n q z D y μ

def GenIndexLocRedData : Prop := CharZeroSubringCondition_2 fun _ _ _ _ _ _ _ _ D _ μ => ∃ 𝒜, UnivRelativeInequalityAtCondition D μ 𝒜

def AddSubgroupFinsuppCondition : Prop := ∀ (P : Type) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), 0 ≤ H →
  (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) → (∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K) ∨
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ γ ∈ Γ, (γ.sum fun p a => w p * a) = 0) ∧ (H.sum fun p a => w p * a) = 1 ∧
      (K.sum fun p a => w p * a) ≤ 0

def IsAlgebraicValuationSubringCondition_2 : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] (O : ValuationSubring E)
  (π : E) (w : ℝ), IsDiscreteValuationRing O → IooCarrierCondition O π → 0 < w → ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧
    v (algebraMap E L π) = Real.exp (-w) ∧
      ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b

def Germ : Prop := ∀ (k E L : Type) [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [IsAlgClosure E L] (n μ : ℕ) (O : ValuationSubring E) (u : Fin n → E) (i : Fin n)
  (v : AbsoluteValue L ℝ), IntermediateFieldCharZeroCondition k E → IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) → IsNonarchimedean v →
  (∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) →
    ∃ (F : Subfield L) (ξ : Fin n → Derivation k L L), ValuationSubringAbsoluteValueData O μ v F ξ

def NumberFieldFinProdFinEquivCondition : Prop := CharZeroSubringCondition_2 fun k E _ _ _ n _ z D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → ContainsSpecialLinearImpl D μ x ∨ ∃ X : ValuationSubringSubfieldDerivation k (AlgebraicClosure E) n μ,
    DetCondition_3 X.A (X.co z) ∧ X.heightImpl x = 1 ∧ asIdealEqP X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0

def CharZeroAlgebraicClosureCondition_8 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n : ℕ) (_ : Fin n → E) (μ : ValuationSubring E → ℕ)
    (_ : ValuationSubringSubfieldDerivation k (AlgebraicClosure E) n μ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
  (n : ℕ) (z : Fin n → E) D μ (X : ValuationSubringSubfieldDerivation k (AlgebraicClosure E) n μ), subringInProof_4 (k := k) z D → DetCondition_3 X.A (X.co z) →
    Q k E n z μ X

def MvPolynomialIsHomogeneousCondition_10 : Prop := CharZeroAlgebraicClosureCondition_8 fun k E _ _ _ n z μ X => ∀ (l m : ℕ) (x : Fin l → E) (π : (Fin m → Fin n) → E), π ≠ 0 →
  matrixInProof_24 k z μ (fun O => (ht x O)⁻¹) π → 0 < X.heightImpl x → ¬ MatrixLinearIndependentCondition_2 X.A (X.co z) univ 0

def MatrixUnivCondition_2 : Prop := CharZeroAlgebraicClosureCondition_8 fun k E _ _ _ n z _ X => asIdealEqP X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0 →
  ¬ MatrixLinearIndependentCondition_2 X.A (X.co z) univ 0 → ∃ (r : ℕ) (η : Fin r → Derivation k E E) (c : _) (ε : ℝ), 0 < r ∧ r < n ∧ DerivationMatrixPosValuationData X η c ε

def ExpSymSubmoduleValuationSubringData : Prop := CharZeroAlgebraicClosureCondition_8 fun k E _ _ _ _ _ _ X => ∀ (r l : ℕ) (η : Fin r → Derivation k E E) c ε (x : Fin l → E),
  DerivationMatrixPosValuationData X η c ε → MatrixCondition_16 η x

def TrdegFinrankCondition : Prop := ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n l : ℕ) (x : Fin l → E), Algebra.trdeg k E = n →
  ∃ C : ℕ, ∀ N, Module.finrank k ↥(Submodule.span k (range (SmoothHypersurfaces.ackMembership x)) ^ N) ≤ C * (N + 1) ^ n

def CharZeroDerivationCondition_15 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n r : ℕ) (_ : Fin n → E)
    (_ : Fin r → Derivation k E E), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (n r : ℕ)
  (z : Fin n → E) D (η : Fin r → Derivation k E E), subringInProof_4 (k := k) z D → LinearIndependent E η →
    (∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) → Q k E n r z η

def Flat {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E) (u : Fin (r + 1) → E) :
    Prop := ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧
  ∀ w, supportMemIdeal η (fun α : P.support => P.coeff α) (fun α => ∏ i, u i ^ α.1 i) w = 0

def CountImpl : Prop := CharZeroDerivationCondition_15 fun _ _ _ _ _ n r z η => MatrixCondition_16 η z → ∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)

def FlatIntermediateFieldCondition : Prop := CharZeroDerivationCondition_15 fun k E _ _ _ n r z η => (∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)) →
  ∃ (Ω : IntermediateField k E) (y : Fin r → E) (D : Fin r → Derivation Ω E E), (∀ a ∈ Ω, ∀ i, η i a = 0) ∧ IntermediateFieldCharZeroCondition k Ω ∧
    NumberFieldHeightOneSpectrum Ω E ∧ subringInProof_4 y D

def SubringMatrixCondition_2 : Prop := BGtPrimePrimeSetoidData fun k Ω E _ _ _ _ _ _ => ∀ (n r m : ℕ) (z : Fin n → E) D (y : Fin r → E) D' μ w
  (π : (Fin m → Fin n) → E), subringInProof_4 (k := k) z D → subringInProof_4 (k := Ω) y D' → π ≠ 0 → matrixInProof_24 k z μ w π →
    ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ matrixInProof_24 Ω y μ w π'

def IsAlgebraicAdjoinCondition_2 : Prop := CharZeroSubringCondition_2 fun k E _ _ _ _ _ _ D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → ContainsSpecialLinearImpl D μ x → KerIsOfFinAddOrderRangeKerData D μ

def AddSubmonoidProjectiveVarieties_3 (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] (d r q : ℕ)
    (_ : Fin d → Ω) (_ : Fin r → R) (_ : Fin r → Derivation Ω R R) (_ : Fin q → R) (_ : ValuationSubring R → ℕ), Prop) :
    Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [IsScalarTower AlgebraicClosureCarrier Ω R]
  (d r q : ℕ) t z D y μ, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier Ω → IsTranscendenceBasis AlgebraicClosureCarrier t → subringInProof_4 z D → NumberFieldHeightOneSpectrum Ω R → AdjoinRangeCondition_10 Ω y μ → KerIsOfFinAddOrderRangeKerData D μ →
    Q Ω R d r q t z D y μ

def SubmoduleAckMembershipCondition : Prop := AddSubmonoidProjectiveVarieties_3 fun Ω R _ _ _ _ _ _ _ _ t z D y μ => ∃ ν : submoduleInProof_69 Ω R, EvenAevalIdentityValuationData AlgebraicClosureCarrier ν t z D ∧
  (∀ O, KillKillData Ω O → ν.ackMembership O = μ O) ∧ ∀ (I L : Type) [Field L] [Algebra Ω L] ι O, (∀ i j, ι i (y j) ∈ O) → ν I L ι O = 1

def ArithmeticCondition_14 (k : Type) {Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {r : ℕ}
    (D : Fin r → Derivation Ω R R) (μ : ValuationSubring R → ℕ) : Prop := ∃ m > 0, ∃ (l : ℕ) (b : Fin l → R)
  (γ : ValuationSubring R → R), (∀ O, γ O ≠ 0 ∧ ((∀ i, b i ∈ O) → γ O = 1)) ∧ ∀ s : ℕ, ∃ G ≠ 0,
    subalgebraInProof_8 D μ (m * (s + 1)) (fun _ => 1) G ∧ ∀ O (n : ℕ) (u : Fin n → R) i, IsTranscendenceBasisValuation k O u i → ¬ ValuationHeightToolkit.Over Ω O →
      BoundedByJacobianPower D O (m * (s + 1)) G (O.valuation (γ O))

def SubringUniformBoundsCondition : Prop := AddSubmonoidProjectiveVarieties_3 fun Ω R _ _ _ _ _ _ _ _ t z _ y _ => ∀ (l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
  ∃ (l' : ℕ) (b' : Fin l' → R), ∀ (m s : ℕ), CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Fin (s + 1)) fun L _ _ _ _ ι => ∀ (a : (Fin (s + 1) → Fin r) → Ω) D,
    subringInProof_4 (k := AlgebraicClosureCarrier) (UniformBounds.Z t z ι) D → (∀ O, KillKillData AlgebraicClosureCarrier O → (∀ i, algebraMap Ω L (b i) ∈ O) → (∀ i j, ι i (y j) ∈ O) →
      BoundedByJacobianPower D O m (∑ J, a J • ∏ i, ι i (ψ (J i))) 1) → ∀ O : ValuationSubring R, ValuationHeightToolkit.Over AlgebraicClosureCarrier O → (∀ i, b' i ∈ O) →
        ∑ J, a J • ∏ i, ψ (J i) ∈ O

def DerivationIsTranscendenceBasis : Prop := CharZeroCondition_7 fun k _ => ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → R)
  (D : κ → Derivation Ω R R), IntermediateFieldCharZeroCondition k Ω → IsTranscendenceBasis k t → subringInProof_4 y D → NumberFieldHeightOneSpectrum Ω R → ∀ (O : ValuationSubring R) i₀,
    IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) → ∀ n, CharZeroCondition_3 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι =>
      let T := {O' : ValuationSubring L | IsTranscendenceBasisValuation k O' (UniformBounds.Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
      (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
        (IooCarrierCondition O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, subringInProof_4 (k := k) (UniformBounds.Z t y ι) D → ∀ a, DifferentiableOnIccCondition (D a) O' univ)

def NormedAddCommGroupInnerProduct : Prop := AddSubmonoidProjectiveVarieties_3 fun _ _ _ _ _ _ _ _ _ _ _ _ D _ μ => ArithmeticCondition_14 AlgebraicClosureCarrier D μ

def DerivationIntermediateFieldCondition_2 : Prop := CharZeroAlgebraicClosureCondition_8 fun k E _ _ _ _ _ μ X => ∀ (r : ℕ) (η : Fin r → Derivation k E E) c ε (Ω : IntermediateField k E)
  (y : Fin r → E) (D : Fin r → Derivation Ω E E), 0 < r → DerivationMatrixPosValuationData X η c ε → (∀ a ∈ Ω, ∀ i, η i a = 0) → subringInProof_4 y D → ¬ ArithmeticCondition_14 k D μ

def AlgebraicClosureValuationSubring : Prop := CharZeroSubringCondition_2 fun k E _ _ _ n _ z D _ μ => ∀ [Algebra AlgebraicClosureCarrier k] (l m : ℕ) (x : Fin l → E)
  (π : (Fin m → Fin n) → E), IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → Algebra.IsAlgebraic (adjoin k (range x)) E → π ≠ 0 →
    matrixInProof_24 k z μ (fun O => (ht x O)⁻¹) π → ContainsSpecialLinearImpl D μ x

def TrdegCondition (Q : ∀ (k E K : Type) [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] (_p _r : ℕ),
    Prop) : Prop := BGtPrimePrimeSetoidData fun k E K _ _ _ _ _ _ => IntermediateFieldCharZeroCondition k K → ∀ p r : ℕ, Algebra.trdeg k E = p → Algebra.trdeg E K = r →
      Q k E K p r

def TrdegConditionValuationSubring : Prop := TrdegCondition fun k E K _ _ _ _ _ _ p r => ∀ (valuationSubringRatFunc_4 : ValuationSubring E) (u : Fin p → E) i, IsTranscendenceBasisValuation k valuationSubringRatFunc_4 u i →
  (∃ (O : ValuationSubring K) (w : Fin r → K), O.comap (algebraMap E K) = valuationSubringRatFunc_4 ∧
    IsTranscendenceBasisValuation k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)) ∧ ∀ (O : ValuationSubring K) (n : ℕ) (u' : Fin n → K) i',
      IsTranscendenceBasisValuation k O u' i' → O.comap (algebraMap E K) = valuationSubringRatFunc_4 → ∃ w : Fin r → K, IsTranscendenceBasisValuation k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)

def SubringCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i D π, IsTranscendenceBasisValuation k O u i → subringInProof_4 (k := k) u D → IooCarrierCondition O π → ∀ j a,
  (if j = i then u i else 1) * D j a / a ∈ O ∧ (a ∈ O → (if j = i then u i / π else 1) * D j a ∈ O)

def SubalgebraInsertCondition_2 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K) (e : ℕ) : Prop := ∀ π₀ π,
  IooCarrierCondition (O.comap (algebraMap E K)) π₀ → IooCarrierCondition O π → O.valuation (algebraMap E K π₀) = O.valuation π ^ e

def TrdegConditionValuationSubring_2 : Prop := TrdegCondition fun k E K _ _ _ _ _ _ p _ => ∀ (m q : ℕ) (τ : Fin p → E) (π : (Fin m → Fin p) → E)
  (y : Fin q → E) (ℬ : Set (ValuationSubring K)), IsTranscendenceBasis k τ → adjoin k (range y) = ⊤ → range τ ⊆ range y →
  range π ⊆ range y → ℬ.Finite → (∀ O ∈ ℬ, (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), IsTranscendenceBasisValuation k O u i) ∧
    ¬ ∀ i, algebraMap E K (y i) ∈ O) → (∀ O : ValuationSubring K, SmoothHypersurfaces.Over k O →
      DerivationAckMembershipCondition k O {z | O ∈ ℬ → O.valuation z = 1} (algebraMap E K ∘ τ) (algebraMap E K ∘ π)) →
  ∃ μ, AdjoinRangeCondition_10 k y μ ∧ matrixInProof_24 k τ μ (fun O => (ht τ O)⁻¹) π ∧
    ∀ O ∈ ℬ, ∃ e, SubalgebraInsertCondition_2 (E := E) O e ∧ 0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e

def NumberFieldMvPolynomialCondition_5 : Prop := TrdegCondition fun k E K _ _ _ _ _ _ p _ => ∀ (q : ℕ) (τ : Fin p → E) D (y : Fin q → E)
  (A : Subalgebra k K) [IsFractionRing A K], subringInProof_4 (k := k) τ D → A.FG → ∃ ℬ : Set (ValuationSubring K), ℬ.Finite ∧
    (∀ O ∈ ℬ, (A : Set K) ⊆ O ∧ (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), IsTranscendenceBasisValuation k O u i) ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O) ∧
    ∀ μ M g (δ : Fin p → Derivation k K K), AdjoinRangeCondition_10 k y μ → (∀ O ∈ ℬ, ∃ e, SubalgebraInsertCondition_2 (E := E) O e ∧
      0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e) → subalgebraInProof_8 D μ M (fun _ => 1) g →
      (∀ i, ∀ a ∈ A, δ i a ∈ A) → IsIntegral A (algebraMap E K g * evalInProof δ (algebraMap E K ∘ τ) ^ M)

def CharZeroAlgebraicIndependent_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateFieldCharZeroCondition k K → AlgebraicIndependent k τ →
  (∀ O : ValuationSubring K, SmoothHypersurfaces.Over k O → DerivationAckMembershipCondition k O univ τ π) → ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)

def SubalgebraIsFractionRingCondition_5 : Prop := ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] (p m c : ℕ) (A : Fin c → Subalgebra AlgebraicClosureCarrier K)
  [∀ ν, IsFractionRing (A ν) K] (τ : Fin p → K) (π : (Fin m → Fin p) → K), IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K → (∀ ν, (A ν).FG) →
  AlgebraicIndependent AlgebraicClosureCarrier τ → π ≠ 0 → (∀ O : ValuationSubring K, SmoothHypersurfaces.Over AlgebraicClosureCarrier O →
    DerivationAckMembershipCondition AlgebraicClosureCarrier O {z | (∃ ν, (A ν : Set K) ⊆ O) → O.valuation z = 1} τ π) → ∃ (M : ℕ) (f : K), 0 < M ∧ f ≠ 0 ∧
    (∀ O : ValuationSubring K, SmoothHypersurfaces.Over AlgebraicClosureCarrier O → ∃ (h : Fin p → K) (N : Matrix (Fin p) (Fin p) K), (∀ b, h b ≠ 0 ∧
      ∀ D : Derivation AlgebraicClosureCarrier K K, ∑ a, N b a * D (τ a) = D (h b) / h b) ∧
        ∀ i, O.valuation (f * SmoothHypersurfaces.ackMembership τ i) ≤ O.valuation N.det ^ M) ∧
    ∀ ν (δ : Fin p → Derivation AlgebraicClosureCarrier K K), (∀ i, ∀ a ∈ A ν, δ i a ∈ A ν) →
      ∀ i, IsIntegral (A ν) (f * SmoothHypersurfaces.ackMembership τ i * evalInProof δ τ ^ M)

def CharZeroAdjoinCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateFieldCharZeroCondition ℚ K → 𝒯.Finite → (∀ T ∈ 𝒯, T.Finite ∧ adjoin ℚ T = ⊤) → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, SmoothHypersurfaces.Over ℚ O → DerivationAckMembershipCondition ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) →
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, SmoothHypersurfaces.Over ℚ O →
      ∃ ρ, SmoothHypersurfaces.Frame ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * SmoothHypersurfaces.ackMembership τ i * ρ ^ M ∈ O

end ProjectiveVarieties.K
