import P.AbcPolynomialMethod.TangentProximityBounds.MatrixNeZero
import P.AbcPolynomialMethod.Specialization.RootCondition


section

noncomputable section

namespace ExplicitBounds.MvPolynomialPolynomialRootClsData

open MvPolynomial

def evalEqZero_4 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def elimInProof_21 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def DegreeEvalDerivationCondition {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalMvPolynomial c x ϑ a = 0 → ∀ k, mvPolynomialInProof_13 c x (a.coeff k) =
      0

def EvalDerivationPolynomialCondition {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * evalMvPolynomial c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, mvPolynomialInProof_13 c (𝓜.elimPar v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mvPolynomialInProof_13 c (𝓜.elimPar v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * mvPolynomialInProof_13 c (𝓜.elimPar v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.primrecGtUnpair_2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair_2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def CharZeroIntermediateFieldCondition_8 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), AevalCondition_3 (evalEqZero_4 c) c' →
      ∀ f, mvPolynomialInProof_13 c x f = 0 → mvPolynomialInProof_13 c' x' f = 0

def MvPolynomialPolynomialCondition : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → DegreeEvalDerivationCondition c x ϑ W → evalMvPolynomial c x ϑ W = 0 →
    (∀ f, mvPolynomialInProof_13 c x dl * v f = evalMvPolynomial c x ϑ (el f)) →
    (∀ f, mvPolynomialInProof_13 c x f = 0 → mvPolynomialInProof_13 c' x' f = 0) → IsUnit (mvPolynomialInProof_13 c' x' dl)
        →
    evalMvPolynomial c' x' Θ W = 0 → (∀ f, mvPolynomialInProof_13 c' x' dl * v' f = evalMvPolynomial c'
        x' Θ (el f)) →
    AevalCondition_3 (evalEqZero_4 (elimInProof_21 c x ϑ v)) (elimInProof_21 c' x' Θ v')

def ModelAevalConditionCondition : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    AevalCondition_3 (evalEqZero_4 (elimInProof_21 c T ϑ v)) (elimInProof_21 c' T' Θ v') →
    EvalDerivationPolynomialCondition 𝓜 e c T ϑ v → EvalDerivationPolynomialCondition 𝓜 e c' T' Θ v'

def MatrixDetCondition_12 : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem leRflMatrix : MatrixDetCondition_12 := fun _ _ _ M N hM hN =>
  ExplicitBounds.PrimeSubfieldCondition.matrixNeZero_46 M N hM hN

end ExplicitBounds.MvPolynomialPolynomialRootClsData
