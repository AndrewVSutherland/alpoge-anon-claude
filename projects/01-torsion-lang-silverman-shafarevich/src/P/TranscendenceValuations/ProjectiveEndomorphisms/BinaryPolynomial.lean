import P.TranscendenceValuations.ProjectiveEndomorphisms.DPosPull
import P.TranscendenceValuations.UltraproductPlaces.TransitionMap
import P.TranscendenceValuations.UltraproductPlaces.Ideal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)

section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {N : ℕ}
def mvPolynomialIsHomogeneous_2 {R : Type} [One R] (a : Fin N → R) : Fin (N + 1) → R := Fin.cons 1 a
def den (f : FunctionFieldHeights.EncPrimrecCondition k N) (a : Fin N → Ω) : Ω := f.eNNRealIdentity (mvPolynomialIsHomogeneous_2 a) 0
def arithmeticActionImpl (f : FunctionFieldHeights.EncPrimrecCondition k N) (a : Fin N → Ω) : Fin N → Ω := fun l => f.eNNRealIdentity (mvPolynomialIsHomogeneous_2 a) l.succ / den f a
variable (k) in
def finrankLeMinpoly (z : ι → Ω) : ℕ∞ := (AlgebraicIndependent.matroid k Ω).eRk (Set.range z)
variable (k) in
def AlgImpl (z : ι → Ω) (a : Ω) : Prop := IsAlgebraic (Algebra.adjoin k (Set.range z)) a
def subringInProof_3 (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ∀ q ∈ S, aeval z q = 0
def TotalDegreeTopCondition (S : Set (MvPolynomial ι k)) (T : ℕ) : Prop := ∀ q ∈ S, q.totalDegree ≤ T
def Top (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := subringInProof_3 S z ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  (z' : ι → Ω'), subringInProof_3 S z' → colLeSpan k z' ≤ colLeSpan k z → finrankLeMinpoly k z' ≤ finrankLeMinpoly k z
variable (k) in
def HsImpl [Fintype ι] (z : ι → Ω) (D : ℕ) (a : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation a ≤ max 1 (valueGroupInProof O z) ^ D
variable (k) in
def submoduleInProof_39 (ξ η : Fin N → Ω) (p q : ℕ) : Submodule k Ω := Submodule.span k
  {a | ∃ A B : MvPolynomial (Fin N) k, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ a = aeval ξ A * aeval η B}
end
abbrev colIdentityMemValuationSubring (N : ℕ) := MvPolynomial (Fin N) AlgebraicClosureCarrier
abbrev BinaryPolynomialImpl (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) AlgebraicClosureCarrier
abbrev AlgebraicIndependentIntermediate {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ : ι → Ω) : Prop := AlgebraicIndependent AlgebraicClosureCarrier ξ
def subringMvPolynomial_3 {ι : Type} (E : IntermediateField ℚ AlgebraicClosureCarrier) (A : MvPolynomial ι AlgebraicClosureCarrier) : Prop := ∀ m, A.coeff m ∈ E

def MvPolynomialIdealCondition : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)), 2 ≤ T → TotalDegreeTopCondition S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι AlgebraicClosureCarrier)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω), Top S z → colLeSpan AlgebraicClosureCarrier z ∈ Ps) ∧ ∀ a : ι → AlgebraicClosureCarrier, subringInProof_3 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a
def idealMvPowerSeries_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω) (q : κ → MvPolynomial ι AlgebraicClosureCarrier), 2 ≤ T → TotalDegreeTopCondition S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AlgebraicIndependentIntermediate (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ AlgebraicClosureCarrier, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def submonoidInProof : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω), 2 ≤ T → TotalDegreeTopCondition S T → Top S z → ∃ r : MvPolynomial ι AlgebraicClosureCarrier, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → AlgebraicClosureCarrier, subringInProof_3 S a → eval a r ≠ 0 → colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a
def MvPolynomialTopCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι AlgebraicClosureCarrier), 2 ≤ T → TotalDegreeTopCondition S T → Top S z →
  (∀ i, AlgImpl AlgebraicClosureCarrier (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ AlgebraicClosureCarrier, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, HsImpl AlgebraicClosureCarrier (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      HsImpl AlgebraicClosureCarrier (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def BinaryPolynomialTopCondition : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ : Fin N → Ω), 2 ≤ T →
  TotalDegreeTopCondition S T → AlgebraicIndependentIntermediate ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)}.encard ≤ (T ^ c : ℕ)
def BinaryPolynomialTotalDegreeCondition : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)), 2 ≤ T → TotalDegreeTopCondition S T → ∃ q q' : colIdentityMemValuationSubring N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → AlgebraicClosureCarrier, subringInProof_3 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AlgebraicIndependentIntermediate ξ ∧ AlgebraicIndependentIntermediate η ∧
      subringInProof_3 S (Sum.elim ξ η) ∧ colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b)
def IsAlgClosedDenCondition : Prop := ∀ N (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (η : Fin N → Ω),
  den Φ η ≠ 0 → ∀ l, AlgImpl AlgebraicClosureCarrier (arithmeticActionImpl Φ η) (η l)
def BinaryPolynomialIsAlgClosedCondition : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField AlgebraicClosureCarrier Ω), 2 ≤ T → TotalDegreeTopCondition S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticActionImpl Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, AlgImpl AlgebraicClosureCarrier ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (arithmeticActionImpl Φ η))) → (∃ l, ¬ AlgImpl AlgebraicClosureCarrier ξ (arithmeticActionImpl Φ η l)) → Φ.d ≤ T ^ c
def CharZeroIsAlgClosedCondition : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Ω), IsAlgebraic F a →
  (∀ g : Ω ≃ₐ[F] Ω, g a = a) → a ∈ (algebraMap F Ω).range
def IntermediateFieldIsAlgClosed : Prop := ∀ N (E : IntermediateField ℚ AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (η : Fin N → Ω)
  (s : Ω) (A B : colIdentityMemValuationSubring N) (T : ℕ), AlgebraicIndependentIntermediate η → B ≠ 0 → A.totalDegree ≤ T → B.totalDegree ≤ T → aeval η B * s = aeval η A →
  (∀ g : Ω ≃+* Ω, (∀ c ∈ E, g (algebraMap AlgebraicClosureCarrier Ω c) = algebraMap AlgebraicClosureCarrier Ω c) → (∀ l, g (η l) = η l) → g s = s) →
    ∃ A' B' : colIdentityMemValuationSubring N, subringMvPolynomial_3 E A' ∧ subringMvPolynomial_3 E B' ∧ B' ≠ 0 ∧ A'.totalDegree ≤ T ∧ B'.totalDegree ≤ T ∧ aeval η B' * s = aeval η A'
def IsAlgClosedAlgCondition : Prop := ∀ N (Ω Ω' : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (ξ : Fin N → Ω)
  (finiteIndexInProof η' : Fin N → Ω'), AlgebraicIndependentIntermediate ξ → AlgebraicIndependentIntermediate finiteIndexInProof → (∀ l, AlgImpl AlgebraicClosureCarrier finiteIndexInProof (η' l)) →
    ∃ η : Fin N → Ω, colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) = colLeSpan AlgebraicClosureCarrier (Sum.elim finiteIndexInProof η')
def BinaryPolynomialTopCondition_4 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  TotalDegreeTopCondition S T → Top S (Sum.elim ξ η) → AlgebraicIndependentIntermediate ξ → (∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier ξ η p a) ∧
      finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def CharZeroMvPolynomialCondition_43 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

end ProjectiveDynamics.K
