import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set
open DynamicalSetting (AlgebraicClosureCarrier)
section uniformMordellCountSharpEqRoot
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def pderivDivisibility (D : κ → R → R) (f : Option κ → R) : R := (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det
variable (Ω) in
def aevalIdentity_2 (x : ι → R) : Submodule Ω R := span Ω (range x)
variable (Ω) in
def submoduleInProof_53 (D : κ → R → R) (x : ι → R) : Submodule Ω R := aevalIdentity_2 Ω fun J : Option κ → ι => pderivDivisibility D (x ∘ J)
variable (Ω) in
structure AlgebraicNumbersMatrixIntermediate (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) : Prop where
  mem : insert 1 (range y) ⊆ range x
  top : adjoin Ω (range x) = ⊤
  ne : θ ≠ 0
  pos : 0 < e
  cert : span Ω {θ} * aevalIdentity_2 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ submoduleInProof_53 Ω D x ^ e * aevalIdentity_2 Ω x ^ N
variable (Ω) in
def submoduleAddSubmonoid (D : κ → R → R) (x : ι → R) (θ : R) (a w : ℕ) : Submodule Ω R := span Ω {θ ^ a} * submoduleInProof_53 Ω D x ^ w * aevalIdentity_2 Ω x ^ (a - w * (Fintype.card κ + 1))
def MvPolynomialReflMoveIntegerCases (δ : τ → R → R) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (ρ : ℕ) : Prop :=
  ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I]
def Z (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) : τ ⊕ I × κ → L := Sum.elim (algebraMap Ω L ∘ t) fun p => ι p.1 (y p.2)
variable (k) in
def ValuationCondition [Algebra k L] (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, subringInProof_4 (k := k) (Z t y ι) D → TwoFamGenSymData D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
variable {r : ℕ} (ψ : Fin r → R) {Λ : Type} [Fintype Λ] (j : Λ × Fin r → R →ₐ[Ω] L)
def colIdentity : L := ∏ l, (Matrix.of fun a b => j (l, a) (ψ b)).det
variable (k) in
def Φ [Algebra k L] : IntermediateField k L := adjoin k (range fun π : Equiv.Perm (Λ × Fin r) => colIdentity ψ (j ∘ π) / colIdentity ψ j)
variable (Ω) in
def IsHomogeneousBindCondition : Prop := 0 < r ∧ LinearIndependent Ω ψ ∧ adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤
end uniformMordellCountSharpEqRoot
def IsAlgClosedIsTranscendenceBasis (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, IntermediateFieldCharZeroCondition k Ω → IsTranscendenceBasis k t → subringInProof_4 y D → NumberFieldHeightOneSpectrum Ω R → GeneralType Ω R → p Ω R τ κ t y D
def CharZeroCondition_3 (k Ω R I : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Fintype I]
    (p : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] ι, PadicAlgClCondition ι → p L ι
def CharZeroCondition_7 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k], p k

def GeneralTypeCardCondition : Prop := FrameElimCondition_2 fun Ω R _ _ _ _ _ _ y D => GeneralType Ω R → ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), AlgebraicNumbersMatrixIntermediate Ω y (D ·) x θ e N
def GeneralTypeCardCondition_2 : Prop := FrameElimCondition_2 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, AlgebraicNumbersMatrixIntermediate Ω y (D ·) x θ e N → GeneralType Ω R ∧
  ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ submoduleAddSubmonoid Ω (D ·) x θ a w, TwoFamGenSymData D (e * a + w) (fun _ => 1) g
def SubalgebraSubringCondition_3 : Prop := GeneralTypeCardCondition → GeneralTypeCardCondition_2 → MatrixIsHomogeneousCondition → NumberFieldFinrankCondition_2 → IntermediateFieldIsAlgClosed → AlgebraicIndependentAdjoinCondition_3 → SubringContainsSpecialLinear_2
def CardAevalIdentityCondition : Prop := CharZeroCondition_7 fun k _ => IsAlgClosedIsTranscendenceBasis k fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ M (x : Fin M → R) θ e N, AlgebraicNumbersMatrixIntermediate Ω y (D ·) x θ e N → ∀ a w, w * (Fintype.card κ + 1) ≤ a →
  ∀ U ≤ submoduleAddSubmonoid Ω (D ·) x θ a w, ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), aevalIdentity_2 Ω g = U ∧ range t ⊆ range b ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, CharZeroCondition_3 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, ValuationCondition k t y ι (e * a + w) c b (∏ i, ι i (g (J i)))
def MvPolynomialEvalCondition_4 : Prop := FrameElimCondition_2 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (x : ι → R), ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g,
  TwoFamGenSymData D m (fun O => ht x O ^ a) g → δ ^ (m + a + 1) * g ∈ span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * aevalIdentity_2 Ω μ
def SubmoduleFiniteDimensionalCondition : Prop := FrameElimCondition_2 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, AlgebraicNumbersMatrixIntermediate Ω y (D ·) x θ e N → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) m ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → 0 < m → ∃ (l : ℕ) (K : ℕ → Submodule Ω R), ρ * (Fintype.card κ + 1) ≤ l ∧ MvPolynomialReflMoveIntegerCases (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ submoduleAddSubmonoid Ω (D ·) x θ (m * l) (i * m)) ∧ ∃ d ∈ aevalIdentity_2 Ω x ^ (m * l), d ≠ 0 ∧ θ ^ (m * l) * d ∈ K 0
def PderivDivisibilityAevalIdentity : Prop := FrameElimCondition_2 fun Ω R κ _ _ _ _ _ _ D => ∀ M (x : Fin M → R) l (J : Option κ → Fin M), pderivDivisibility (D ·) (x ∘ J) ≠ 0 → ∀ d ∈ aevalIdentity_2 Ω x ^ l, d ≠ 0 →
  ∃ l', ∃ d' ∈ aevalIdentity_2 Ω x ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ J) P

def submoduleInProof_70 : Prop := IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), IsHomogeneousBindCondition Ω ψ ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Λ × Fin r) fun _ _ _ _ _ ι => ValuationCondition AlgebraicClosureCarrier t y ι m c b (g • colIdentity ψ ι)
def SubmoduleCondition_47 (k : Type) [Field k] : Prop := IsAlgClosedIsTranscendenceBasis k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, TwoFamGenSymData D m (fun _ => 1) (ψ i)) ∧
  ∀ n, CharZeroCondition_3 k Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, ValuationCondition k t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
def SubringMatrixCondition_3 : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [IsScalarTower AlgebraicClosureCarrier Ω L] [Algebra AlgebraicClosureCarrier S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), IntermediateFieldCharZeroCondition AlgebraicClosureCarrier L →
  IsTranscendenceBasis AlgebraicClosureCarrier t → IsTranscendenceBasisValuation AlgebraicClosureCarrier O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : AlgebraicClosureCarrier, ∃ h, φ ⟨algebraMap AlgebraicClosureCarrier L c, h⟩ = algebraMap AlgebraicClosureCarrier S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType (adjoin AlgebraicClosureCarrier (range s)) S → GeneralType Ω L

def EncArrCondition : Prop := FrameElimCondition_2 fun k L σ _ _ _ _ _ z D => ∀ (O : ValuationSubring L) i π D', IsTranscendenceBasisValuation k O z i → IooCarrierCondition O π → subringInProof_4 (k := k) (Function.update z i π) D' →
  (∃ e : ℕ, 0 < e ∧ O.valuation (evalInProof D' z * π / z i - e) < 1) ∧ ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S) Δ, IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨z j.1, h⟩ = w j) → subringInProof_4 (k := k) w Δ → ∀ j (f : O), ∃ h, φ ⟨D j.1 f, h⟩ = Δ j (φ f)
def SubmoduleConditionValuationSubring : Prop := SubmoduleCondition_47 AlgebraicClosureCarrier → ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier F → SubmoduleCondition_47 F
def ValuationSubringElimCondition : Prop := CharZeroCondition_7 fun k _ => IsAlgClosedIsTranscendenceBasis k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ (O : ValuationSubring R) i₀, IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) →
  ∀ n, CharZeroCondition_3 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι => let T := {O' : ValuationSubring L | IsTranscendenceBasisValuation k O' (Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
    (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
    (IooCarrierCondition O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, subringInProof_4 (k := k) (Z t y ι) D → ∀ a, DifferentiableOnIccCondition (D a) O' univ)
def SubmoduleConditionGeneralType : Prop := CharZeroCondition_7 fun k _ => SubmoduleCondition_47 k → IsAlgClosedIsTranscendenceBasis k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => GeneralType k Ω → GeneralType k R
def SubmoduleConditionCondition_30 : Prop := MatrixIsHomogeneousCondition → GeneralTypeIsAlgebraicCondition → SubringContainsSpecialLinear_2 → (∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier F → SubmoduleCondition_47 F) → SubmoduleConditionGeneralType → GeneralTypeIntermediateField_2
def FinrankConditionDimCondition (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (r : ℕ), (Fin r → R) → Prop) : Prop :=
  BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IntermediateFieldCharZeroCondition Ω R → NumberFieldHeightOneSpectrum Ω R → ∀ r ψ, IsHomogeneousBindCondition Ω ψ → p k Ω R r ψ
def ColIdentityCardCondition : Prop := FinrankConditionDimCondition fun k Ω R _ _ _ _ _ r ψ => ∀ (Λ : Type) [Fintype Λ], CharZeroCondition_3 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => colIdentity ψ ι ≠ 0 ∧
  (∀ (Λ' : Type) [Fintype Λ'] (e : Λ' × Fin r ↪ Λ × Fin r), Φ k ψ (ι ∘ e) ≤ Φ k ψ ι) ∧ (4 ≤ Fintype.card Λ → ∀ e : Option (Fin r) ↪ Λ × Fin r,
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ ⨆ i, (ι (e i)).fieldRange) ∧ ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ Φ k ψ ι) ∧ ι z ∘ ψ = c • A.mulVec ν)
def SubfieldCountableCondition : Prop := FinrankConditionDimCondition fun k Ω R _ _ _ _ _ r ψ => GeneralType Ω R → ∃ s₀, ∀ s ≥ s₀, CharZeroCondition_3 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
  Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L
def IntermediateFieldGeneralType_2 : Prop := IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∃ n > 0, CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Fin n) fun L _ _ _ _ _ =>
  ∃ W : IntermediateField AlgebraicClosureCarrier L, GeneralType AlgebraicClosureCarrier W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def SubfieldAddSubmonoidCondition : Prop := MatrixIsHomogeneousCondition → RelativeInequalityAtCardCondition → MvPolynomialCardCondition → NumberFieldSubfieldCondition → IntermediateFieldIsAlgClosed → AlgebraicIndependentAdjoinCondition_3 → ColIdentityCardCondition → SubfieldCountableCondition → submoduleInProof_70 → IntermediateFieldGeneralType_2
def SubmoduleConditionUniformBounds : Prop := MatrixIsHomogeneousCondition → GeneralTypeIsAlgebraicCondition → SubringContainsSpecialLinear_2 → MatrixLogAddSubgroupCondition → NumberFieldSubfieldCondition → IntermediateFieldGeneralType → FiniteDimensionalFinrankCondition → IntermediateFieldGeneralType_2 → GeneralTypeIntermediateField
def UniformBoundsCondition_8 : Prop := UpdateSubringCondition → GeneralTypeIsAlgebraicCondition → SubringContainsSpecialLinear_2 → SubringMatrixCondition_3 → IntermediateFieldTrdegCondition

def CharZeroGeneralTypeCondition : Prop := ∀ (W : Type) [Field W] [CharZero W], GeneralType ℚ W → MvPolynomialAevalCondition ℚ W → Algebra.IsAlgebraic ℚ W
def CharZeroIntermediateFieldCondition_40 : Prop := CharZeroCondition_5 fun Ω R _ _ _ => ∀ [CharZero Ω], MvPolynomialAevalCondition ℚ Ω → MvPolynomialAevalCondition Ω R → NumberFieldHeightOneSpectrum Ω R ∧ ∀ C : IntermediateField Ω R, GeneralType Ω C → C = ⊥
def MvPolynomialSubgroupCondition_3 : Prop := ∀ (L ι ν μ : Type) [Field L] [Algebra AlgebraicClosureCarrier L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ colLeSpan AlgebraicClosureCarrier c,
  ∀ (c' : ι → AlgebraicClosureCarrier) (L' : Type) [Field L'] [Algebra AlgebraicClosureCarrier L'] (finiteIndexInProof : ν → L'), s ∉ colLeSpan AlgebraicClosureCarrier c' → colLeSpan AlgebraicClosureCarrier (Sum.elim c ξ) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim (algebraMap _ L' ∘ c') finiteIndexInProof) →
    (∀ x : ν → AlgebraicClosureCarrier, colLeSpan AlgebraicClosureCarrier (Sum.elim c ξ) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim c' x) → colLeSpan AlgebraicClosureCarrier finiteIndexInProof ≤ colLeSpan AlgebraicClosureCarrier x) → GeneralType AlgebraicClosureCarrier (adjoin AlgebraicClosureCarrier (range (finiteIndexInProof ∘ e))) →
    GeneralType (adjoin AlgebraicClosureCarrier (range c)) (adjoin (adjoin AlgebraicClosureCarrier (range c)) (range (ξ ∘ e)))
def SubfieldValuationSubringCondition_2 : Prop := GeneralTypeIsAlgebraicCondition → FiniteDimensionalFinrankCondition → CharZeroIntermediateFieldCondition_40 → MvPolynomialSubgroupCondition_3 → UniformImpl
def CutOutInWeightEncardCondition : Prop := ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → AlgebraicClosureCarrier), CutOutInWeightImpl δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ CutOutInWeightImpl B Z
def SubringCharZeroCondition : Prop := CutOutInWeightEncardCondition → UniformImpl → UniformlyEncardCondition
def BinaryPolynomialTopCondition : Prop := UniformlyEncardCondition → CountImpl
def CountUniformBoundsCondition : Prop := GT.ForAllDataPolynomialCondition → GeneralTypeIsAlgebraicCondition → CountImpl → NumberFieldPolynomialCondition_8
end UniformBounds
