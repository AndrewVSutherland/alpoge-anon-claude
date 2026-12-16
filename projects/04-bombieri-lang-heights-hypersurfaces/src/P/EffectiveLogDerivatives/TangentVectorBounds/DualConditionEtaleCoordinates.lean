module
public import P.ArithmeticVariants.EtaleCoordinateSystems.Subst
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCharZeroCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open Fintype (card)

open Classical in
def mvPolynomialInProof_183 (X : EtaleCoordinates) {τ : Type} (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.γ ⊕ τ → MvPolynomial ((Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) ℤ :=
  Sum.elim
    (fun j => if h : ∃ k, a k = j then MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose))
      else if j ∈ S.U then 0 else rename (fun l => Sum.inr (Sum.inl l)) (S.H j))
    (fun t => if (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T then 0 else
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l)) (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')))
        (S.R (.inr t)))

open Classical in
def mvPolynomialElimInr (X : EtaleCoordinates) {τ : Type} [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) : Finset (S.γ ⊕ τ) :=
  (S.U.filter fun j => ∀ k, a k ≠ j).disjSum (Finset.univ.filter fun t => (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T)

def elimAlgebraMap_4 (X : EtaleCoordinates) {τ : Type} (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : X.γ ⊕ S.γ → K' :=
  Sum.elim (algebraMap X.K K' ∘ X.c) fun j => x' (.inl j)

def inlInProof_34 {σ τ : Type} (S : MvPolynomialSmallAevalIsLeftData σ) {K' : Type} (x' : S.γ ⊕ τ → K') : S.U → K' := fun j => x' (.inl j)

def elimAlgebraMap_2 (X : EtaleCoordinates) {τ : Type} (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.T → K' := fun i => Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr) i

def elimInl_4 (X : EtaleCoordinates) {τ : Type} (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.U ⊕ S.T → K' :=
  Sum.elim (inlInProof_34 S x') (elimAlgebraMap_2 X S x')

def EtaleCoordinatesRelativeInequality : Prop := ∀ (X : EtaleCoordinates) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (c : S.γ → ℚ)
  (a : Fin X.m ↪ S.γ), S.RelativeInequalityAt c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
    AevalPderivCondition (mvPolynomialElimInr X S a) (fun i => subst (X.z.val ∘ X.y) (mvPolynomialInProof_183 X S a i)) (Sum.elim c ω)

def EtaleCoordinatesSubfieldCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ), X.CardNatAbsCondition g → Subfield.closure (X.z.A : Set X.K) = ⊤

def EtaleCoordinatesCharZeroCondition_5 : Prop := Field.MvPolynomialSpecialisesCondition → ∀ (G : ℕ → ℕ), SizeCalculus.CharZeroMvPolynomialCondition_2 G → ∀ (X : EtaleCoordinates) (g : ℕ) (τ : Type)
  [Fintype τ] (ω : τ → ℚ) (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ) (K' : Type) [Field K']
  [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : PointImpl K' ℚ), X.s + card τ ≤ 2 * g → S.CardNatAbsCondition g →
  S.RelativeInequalityAt c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ mvPolynomialElimInr X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvPolynomialInProof_183 X S a i) = 0) →
    (∀ j, AlgOfSize (G (3 * g)) (inlInProof_34 S x') (x' (.inl j))) ∧ ∀ l, AlgOfSize (G (3 * g)) (elimInl_4 X S x') (x' l)

def EtaleCoordinatesCharZeroCondition_4 : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (τ : Type) [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ))
  (a : Fin X.m ↪ S.γ) (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.CardNatAbsCondition g →
  (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U) →
  (∀ i ∉ mvPolynomialElimInr X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvPolynomialInProof_183 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : mvPolynomialElimInr X S a => x' t) → AlgebraicIndependent ℚ (elimInl_4 X S x')

def EtaleCoordinatesIsAlgebraicCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ), X.CardNatAbsCondition g → ∀ k, IsAlgebraic (gen (X.c ∘ X.j)) (X.c k)

def CharZeroIntermediateFieldCondition_44 : Prop := ∀ (K K' ι : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (x : ι → K'),
  IntermediateField.adjoin K (Set.range x) = ⊤ → ∀ u : Derivation ℚ K' K', (∀ f, u (algebraMap K K' f) = 0) →
    (∀ i, u (x i) = 0) → u = 0

def InjectiveAlgOfSizeCondition : Prop := ∀ (g g' : ℕ) (τ τ' K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') (e : τ → τ')
  (y : τ → K) (y' : τ' → K') (x : K), Function.Injective e → (∀ t, y' (e t) = φ (y t)) → g ≤ g' →
    AlgOfSize g y x → AlgOfSize g' y' (φ x)

def NumberFieldSubmoduleCondition_7 : Prop := Field.FieldCharZeroCharZeroContractionData.CharZeroAlgebraicIndependent_5 → EtaleCoordinatesCharZeroCondition_4 → EtaleCoordinatesIsAlgebraicCondition →
  InjectiveAlgOfSizeCondition → ∀ (X : EtaleCoordinates) (g e : ℕ) (τ : Type) [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.CardNatAbsCondition g → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U) →
  (∀ i ∉ mvPolynomialElimInr X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvPolynomialInProof_183 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : mvPolynomialElimInr X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ j, AlgOfSize e (inlInProof_34 S x') (x' (.inl j))) → (∀ l, AlgOfSize e (elimInl_4 X S x') (x' l)) →
    IsTranscendenceBasis (gen (elimAlgebraMap_4 X S x')) (elimAlgebraMap_2 X S x')

def DualConditionEtaleCoordinates : Prop := DualCondition_2 → EtaleCoordinatesCharZeroCondition_4 → CharZeroIntermediateFieldCondition_44 → InjectiveAlgOfSizeCondition → ∀ (X : EtaleCoordinates)
  (g e : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : PointImpl K' ℚ), X.CardNatAbsCondition g →
  card τ ≤ g → S.CardNatAbsCondition g → 8 * g ≤ e → (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  SubmonoidEtaleCoordinatesIsOpenData z' → (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ mvPolynomialElimInr X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvPolynomialInProof_183 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : mvPolynomialElimInr X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ l, AlgOfSize e (elimInl_4 X S x') (x' l)) → IsTranscendenceBasis (gen (elimAlgebraMap_4 X S x')) (elimAlgebraMap_2 X S x') →
    ∃ (X' : EtaleCoordinates) (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X'), ε.DerivationCondition_7 ω ∧ X'.CardNatAbsCondition e ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.EtaleCoordinatesCondition_2 h J → (∀ t, ht (ω t) ≤ h * J) → X'.EtaleCoordinatesCondition_2 h J) ∧
      ∀ e' r, X'.SystemLeadCondition_3 e' r → Exceptional e' (S.vEqAlgebraicIndependent c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        MvPolynomialAevalCondition_2 e' r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
