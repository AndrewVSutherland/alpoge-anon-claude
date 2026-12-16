module
public import P.ArithmeticVariants.ParameterDependence.ArgCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def evalEqZero_4 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def elimInProof_21 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def DegreeEvalDerivationCondition {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalDerivation c x ϑ a = 0 → ∀ k, derivationInProof_2 c x (a.coeff k) = 0

def EvalDerivationPolynomialCondition {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, derivationInProof_2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * derivationInProof_2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * derivationInProof_2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair_2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair_2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def IntermediateFieldAdjoinCondition_18 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def CharZeroFiniteDimensionalCondition_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ evalDerivation c x ϑ W = 0 ∧
      evalDerivation c x ϑ (Polynomial.derivative W) ≠ 0 ∧ DegreeEvalDerivationCondition c x ϑ W ∧
      ∀ y : K, ∃ q a, derivationInProof_2 c x q ≠ 0 ∧ derivationInProof_2 c x q * y = evalDerivation c x ϑ a

def CharZeroIntermediateFieldCondition_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    AevalCondition_2 (evalEqZero_4 c) c' → ∀ f, derivationInProof_2 c x f = 0 → derivationInProof_2 c' x' f = 0

def MvPolynomialPolynomialCondition : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → DegreeEvalDerivationCondition c x ϑ W →
  evalDerivation c x ϑ W = 0 → (∀ f, derivationInProof_2 c x dl * v f = evalDerivation c x ϑ (el f)) →
  (∀ f, derivationInProof_2 c x f = 0 → derivationInProof_2 c' x' f = 0) → IsUnit (derivationInProof_2 c' x' dl) → evalDerivation c' x' Θ W = 0 →
  (∀ f, derivationInProof_2 c' x' dl * v' f = evalDerivation c' x' Θ (el f)) →
    AevalCondition_2 (evalEqZero_4 (elimInProof_21 c x ϑ v)) (elimInProof_21 c' x' Θ v')

def ModelAevalConditionCondition : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  AevalCondition_2 (evalEqZero_4 (elimInProof_21 c T ϑ v)) (elimInProof_21 c' T' Θ v') → EvalDerivationPolynomialCondition 𝓜 e c T ϑ v →
    EvalDerivationPolynomialCondition 𝓜 e c' T' Θ v'

def CharZeroAlgebraicIndependent_11 : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def CharZeroMvPolynomialCondition_51 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, derivationInProof_2 c x P' = q * aeval x P ∧ ∀ i, derivationInProof_2 c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def MinpolyNatDegreeCondition_2 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    matrixDet_2 X.D η ≠ 0 → matrixDet_2 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      derivationInProof_2 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      matrixDet_2 X.D η' * η' i₀ * derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(matrixDet_2 X.D η * η i₀ * derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def MatrixDetCondition_12 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def MinpolyNatDegreeCondition : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ matrixDet_2 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, matrixDet_2 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def NormedAddCommGroupInnerProduct_3 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ModelInProof γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), AevalConditionIsUnitCondition 𝓜 (evalEqZero_4 c) ∧ AevalConditionIsUnitCondition_2 𝓜 (evalEqZero_4 c) ∧
        derivationInProof_2 c X.T 𝓜.dl ≠ 0 ∧ evalDerivation c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, derivationInProof_2 c X.T 𝓜.dl * v f = evalDerivation c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.primrecGtUnpair_2 β') * matrixDet_2 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def MonotoneConditionCondition_7 : Prop := CharZeroAlgebraicIndependent_11 → CharZeroMvPolynomialCondition_51 → MinpolyNatDegreeCondition_2

def MonotoneConditionCondition_4 : Prop := MatrixDetCondition_12 → MinpolyNatDegreeCondition

def ArithmeticCondition_22 : Prop := IntermediateFieldAdjoinCondition_18 → CharZeroFiniteDimensionalCondition_12 → CharZeroIntermediateFieldCondition_8 → MvPolynomialPolynomialCondition →
  ModelAevalConditionCondition → MinpolyNatDegreeCondition_2 → MinpolyNatDegreeCondition → NormedAddCommGroupInnerProduct_3

def ArgConditionCondition : Prop := NormedAddCommGroupInnerProduct_3 → ArgCondition_4

theorem gateModel (finite : IntermediateFieldAdjoinCondition_18) (generator : CharZeroFiniteDimensionalCondition_12) (free : CharZeroIntermediateFieldCondition_8)
    (cover : MvPolynomialPolynomialCondition) (identities : ModelAevalConditionCondition) (separable : CharZeroAlgebraicIndependent_11)
    (integral : CharZeroMvPolynomialCondition_51) (matrixInProof_75 : MatrixDetCondition_12) (exchange : MonotoneConditionCondition_7) (tree : MonotoneConditionCondition_4)
    (model : ArithmeticCondition_22) (gate : ArgConditionCondition) : ArgCondition_4 :=
  gate (model finite generator free cover identities (exchange separable integral) (tree matrixInProof_75))

end Arithmetic.V.MvPolynomialPolynomialRootClsData
