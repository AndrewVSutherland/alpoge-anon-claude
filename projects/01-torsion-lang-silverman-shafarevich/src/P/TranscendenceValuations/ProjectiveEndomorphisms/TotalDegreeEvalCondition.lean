import P.TranscendenceValuations.ProjectiveEndomorphisms.UniformCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.DenTotalDegree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)

def CardMvPolynomialCondition_22 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ EffectiveElimination.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)), 2 ≤ T → TotalDegreeTopCondition S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι AlgebraicClosureCarrier)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω), Top S z → colLeSpan AlgebraicClosureCarrier z ∈ Ps) ∧ ∀ a : ι → AlgebraicClosureCarrier, subringInProof_3 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a
def CardMvPolynomialCondition_21 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ EffectiveElimination.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω) (q : κ → MvPolynomial ι AlgebraicClosureCarrier), 2 ≤ T → TotalDegreeTopCondition S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AlgebraicIndependentIntermediate (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ AlgebraicClosureCarrier, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def CardMvPolynomialCondition_24 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ EffectiveElimination.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω), 2 ≤ T → TotalDegreeTopCondition S T → Top S z → ∃ r : MvPolynomial ι AlgebraicClosureCarrier, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → AlgebraicClosureCarrier, subringInProof_3 S a → eval a r ≠ 0 → colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a
def CardMvPolynomialCondition_23 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ EffectiveElimination.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι AlgebraicClosureCarrier), 2 ≤ T → TotalDegreeTopCondition S T → Top S z →
  (∀ i, AlgImpl AlgebraicClosureCarrier (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ AlgebraicClosureCarrier, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, HsImpl AlgebraicClosureCarrier (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      HsImpl AlgebraicClosureCarrier (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def BinaryPolynomialTopCondition_2 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ : Fin N → Ω), 2 ≤ T →
  TotalDegreeTopCondition S T → AlgebraicIndependentIntermediate ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)}.encard ≤ (T ^ c : ℕ)
def BinaryPolynomialTotalDegreeCondition_6 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)), 2 ≤ T → TotalDegreeTopCondition S T → ∃ q q' : colIdentityMemValuationSubring N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → AlgebraicClosureCarrier, subringInProof_3 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AlgebraicIndependentIntermediate ξ ∧ AlgebraicIndependentIntermediate η ∧
      subringInProof_3 S (Sum.elim ξ η) ∧ colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b)
def BinaryPolynomialIsAlgClosedCondition_2 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField AlgebraicClosureCarrier Ω), 2 ≤ T → TotalDegreeTopCondition S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticActionImpl Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, AlgImpl AlgebraicClosureCarrier ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (arithmeticActionImpl Φ η))) → (∃ l, ¬ AlgImpl AlgebraicClosureCarrier ξ (arithmeticActionImpl Φ η l)) → Φ.d ≤ T ^ c
def BinaryPolynomialTopCondition_3 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  TotalDegreeTopCondition S T → Top S (Sum.elim ξ η) → AlgebraicIndependentIntermediate ξ → (∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier ξ η p a) ∧
      finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def CharZeroMvPolynomialCondition_56 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 20 N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i
def FiniteDimensionalFinrankCondition_7 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 40 N, ∀ E p₀ D θ (μ : CastMatrixCondition E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → AlgebraicClosureCarrier) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AlgebraicIndependentIntermediate ξ → ExpExpSymCondition E R ψ B → aeval η B ≠ 0 →
  BinaryPolynomialTotalDegreeCondition_2 ξ η (Φ.d ^ c) (fun a b => subringInProof_5 Φ H a ∧ subringInProof_5 Φ' H b ∧ μ.equivPerm_2 cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomialImpl N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      subringInProof_5 Φ H a → subringInProof_5 Φ' H b → μ.equivPerm_2 cc ψ a b ≤ β₀ + 1 / R
def BinaryPolynomialTopCondition_5 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 40 N, ∀ (S : Set (BinaryPolynomialImpl N)) (Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → TotalDegreeTopCondition S R → Top S (Sum.elim ξ η) →
  AlgebraicIndependentIntermediate ξ → (∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)) →
  BinaryPolynomialTotalDegreeCondition_2 ξ η (Φ.d ^ c) (fun a b => matrixInProof_24 Φ U a ∧ matrixInProof_24 Φ' U b ∧ computableGt_8 (arithmeticActionImpl Φ a) ≤ U ∧ ∀ l, affineHeightEqLogHeight (arithmeticActionImpl Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomialImpl N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → matrixInProof_24 Φ U a → matrixInProof_24 Φ' U b →
      ∀ l, affineHeightEqLogHeight (arithmeticActionImpl Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + computableGt_8 (arithmeticActionImpl Φ a))
def NumberFieldGeneralPositionCondition_7 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : EncPrimrecCondition K N e) (X Y : Set (MvPolynomialCarrier K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y → GeneralPositionImpl (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * computableGt_8 a ≤ computableGt_8 (arithmeticActionImpl g a) + e ^ c * U
def NumberFieldGeneralPositionCondition_5 : Prop := ∀ N, ∃ c ≤ EffectiveElimination.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : EncPrimrecCondition K N e) (X Y : Set (MvPolynomialCarrier K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y → GeneralPositionImpl (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      SubmoduleLiftCondition g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • mvPolynomialIsHomogeneous_2 a ∈ X → ∀ i,
        affineHeightEqLogHeight (fderivEqAdd g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U
def TotalDegreeEvalCondition_2 : Prop := ∀ N c₀, ∃ L k : ℕ, L + k ≤ EffectiveElimination.Q.T (105 + 20 * N) (N + c₀) ∧ ∀ W, k ≤ W → ∀ w : AddMonoidAlgebraCondition N L W c₀ (W ^ k), ∃ (q q' : colIdentityMemValuationSubring N) (G : Fin N → colIdentityMemValuationSubring N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
end ProjectiveDynamics.K
