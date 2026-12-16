import P.TranscendenceValuations.CurvePlaces.MeasureNNRealCondition
import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.CurvePlaces.Uniformly

set_option autoImplicit false
noncomputable section
namespace UniformPoints.Y
open MvPolynomial IntermediateField Set GT Module NumberField
open UniformBounds (IsAlgClosedCharZeroCondition_5 CharZeroCondition_5 UniformBoundsCondition_2 BGtPrimePrimeSetoidData IntermediateFieldCharZeroCondition LeadInlCarrier NumberFieldHeightOneSpectrum)
open UniformBounds.GeneralPosition (CutOutInWeight points)
open UniformPoints.W (ackIterateSuccApply)
open UniformPoints.S (totalDegreeGt_2 rtImpl)
open BoundedComplexity (matrixInProof_9 MatrixSymCondition subgroupInProof_4 U)
open ValuationHeightToolkit (colLeSpan)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier Irred)
def submoduleInProof_53 (k d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ ackIterateSuccApply k (100 ^ d) s) ∧ ∀ s, p s (C s)
section
variable {K ι ν : Type} [Field K] [Algebra AlgebraicClosureCarrier K]
def starIdentity_3 (T : Set (MvPolynomial (ι ⊕ ν) AlgebraicClosureCarrier)) (κ : ι → K) : Set (ν → K) := {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}
def castInProof_2 (n : ℕ) (x : ι → K) (a : K) : Prop := ∃ P : MvPolynomial (Option ι) AlgebraicClosureCarrier, matrixInProof_9 n P ∧ aeval (·.elim a x) P = 0 ∧ ∃ a' : K, aeval (·.elim a' x) P ≠ 0
end
def SubalgebraEndCondition (s : ℕ) (p : ∀ (K ι : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype ι] (N : ℕ), Set (MvPolynomial (ι ⊕ Fin N) AlgebraicClosureCarrier) → (ι → K) → Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IsAlgClosed K] [Uncountable K] [Fintype ι] N T κ, card ι + N ≤ s → (∀ A ∈ T, matrixInProof_9 s A) → p K ι N T κ
def StdSubgroupCondition : Prop := submoduleInProof_53 19 1 fun g C => ∀ (K : Type) [Field K] [CharZero K], ∀ M ≤ g, ∀ n (x : Fin M → K) (T : Fin n → Fin M), adjoin ℚ (range x) = ⊤ → IsTranscendenceBasis ℚ (x ∘ T) →
  (∀ b, EffectiveEliminationInputs.EffectiveForm.AlgOfSize g (x ∘ T) (x b)) → GeneralType ℚ K → ∀ (F : Type) [Field F] [NumberField F] (y : Fin M → F), finrank ℚ F ≤ g → (discr F).natAbs ≤ g → colLeSpan ℚ x ≤ colLeSpan ℚ y →
    EffectiveEliminationInputs.EffectiveForm.Exceptional C (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ C
def TightValInvCornerData : Prop := submoduleInProof_53 19 2 fun g C => ∀ (K σ : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype σ] (w : σ → K), MatrixSymCondition g w → GeneralType AlgebraicClosureCarrier (adjoin AlgebraicClosureCarrier (range w)) → adjoin AlgebraicClosureCarrier (range w) ≠ ⊥ →
  ∃ P ∉ colLeSpan AlgebraicClosureCarrier w, matrixInProof_9 C P ∧ ∀ y : σ → AlgebraicClosureCarrier, (∀ i, y i ∈ GrpLeadingCoeffNeZeroTheory.intermediateFieldAlgebraicNumbers_2 g) → colLeSpan AlgebraicClosureCarrier w ≤ colLeSpan AlgebraicClosureCarrier y → eval y P = 0
def CardAlgebraicIndependentCondition : Prop := ∀ (K ι : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IsAlgClosed K] [Uncountable K] [Fintype ι] (G : ℕ → ℕ), Monotone G → (∀ n, n ≤ G n) → ∀ t : ι → K,
  ∃ n ≤ (U 30 ∘ G)^[card ι + 1] (card ι), ∃ ξ : ι → K, MatrixSymCondition n ξ ∧ subgroupInProof_4 (G n) (colLeSpan AlgebraicClosureCarrier ξ) t
def MvPolynomialAdjoinCondition_3 : Prop := BGtPrimePrimeSetoidData fun k F L _ _ _ _ _ _ => ∀ (F' L' π σ : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Fintype π] [Fintype σ] (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (η : π → F) (p : π → F') (w : Option σ → L) (w' : Option σ → L'), adjoin k (range η) = ⊤ → adjoin k (range p) = ⊤ → colLeSpan k η ≤ colLeSpan k p → adjoin F (range w) = ⊤ → adjoin F' (range w') = ⊤ →
    AlgebraicIndependent F (w ∘ some) → AlgebraicIndependent F' (w' ∘ some) → aeval w (map (aeval η).toRingHom R) = 0 → aeval w' (map (aeval p).toRingHom R) = 0 →
      map (aeval p).toRingHom R ≠ 0 → R.degreeOf none ≤ totalDegreeGt_2 F' w' → GeneralType F' L' → GeneralType F L
def SubmoduleSubgroupCondition : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → submoduleInProof_53 7 3 fun s C => SubalgebraEndCondition s fun K ι _ _ _ _ T κ => ∀ η : ι → K, MatrixSymCondition s η → subgroupInProof_4 C (colLeSpan AlgebraicClosureCarrier η) κ → (∃ e, UniformBounds.GeneralPosition.Dominates e (starIdentity_3 T κ)) → ∃ e, UniformBounds.GeneralPosition.Dominates e (starIdentity_3 T η)
def SubmoduleCondition_13 : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => rtImpl β fun o l => p (i o l)
  let G := {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ totalDegreeGt_2 k (w p)}
  IntermediateFieldCharZeroCondition k L → Irred univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) → ∀ p ∈ G, ∀ p' ∈ G, GeneralType k (adjoin k (range (w p))) → adjoin k (range (w p)) = adjoin k (range (w p'))
def FinrankValuationConditionCondition : Prop := submoduleInProof_53 7 3 fun s C => ∀ (K ι π : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IsAlgClosed K] [Uncountable K] [Fintype ι] [Fintype π] (S : Set (ι ⊕ π → K)) (κ : ι → K), card ι + card π ≤ s → BoundedComplexity.logDet s S →
  ∀ q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes, ∃ p, Sum.elim κ p ∈ S ∧ q ≤ colLeSpan K p ∧ ∀ l, castInProof_2 C κ (p l)
def SubmoduleAevalCondition : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → submoduleInProof_53 7 4 fun s C => SubalgebraEndCondition s fun K _ _ _ _ N T κ => ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ starIdentity_3 T κ, eval x P = 0) →
  ∀ W ≤ adjoin K (range ξ), GeneralType K W → ∃ (a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K), (∀ o, (a o).totalDegree ≤ C ∧ ∀ α, castInProof_2 C κ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
    W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))
def LieRingLieAlgebraCondition_2 : Prop := submoduleInProof_53 7 2 fun s C => BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => ∀ (F L κ μ : Type) [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Algebra Ω L] [Algebra k L] [IsScalarTower Ω F L] [IsScalarTower k Ω L]
  [Fintype κ] [Fintype μ] (j : R →ₐ[Ω] L) q (t : Fin q → Ω) (y : κ → R) (ω : F) (w : μ → L) (e : μ → Ω), let z := Sum.elim (algebraMap Ω R ∘ t) y
  IsAlgClosed F → Algebra.IsAlgebraic Ω F → NumberFieldHeightOneSpectrum Ω R → LeadInlCarrier F j → IsTranscendenceBasis k t → adjoin k (range e) = ⊤ → V.TotalDegreeCondition k s z → card μ ≤ s →
    (∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) → (∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ κ)) k),
      P.totalDegree ≤ s ∧ aeval (·.elim a (j ∘ z)) P = 0) → GeneralType F (adjoin F (range w)) → adjoin F (range w) ≠ ⊥ →
      ∃ (E : IntermediateField Ω R) (d : ℕ) (u : Fin d → E) (θ : E) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k), let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) (u ·)))
        0 < d ∧ GeneralType Ω E ∧ IsTranscendenceBasis Ω u ∧ (adjoin k (range x) : Set R) = E ∧ P ≠ 0 ∧ aeval x P = 0 ∧ q + d + P.totalDegree ≤ C
def SubmoduleUniformBoundsCondition_2 : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → MvPolynomialElimCondition_2 → submoduleInProof_53 8 1 fun s C => SubalgebraEndCondition s fun K _ _ _ _ N T η => MatrixSymCondition s η → (∃ e, UniformBounds.GeneralPosition.Dominates e (starIdentity_3 T η)) → ∃ n ≤ C, ∃ ξ : Fin n × Fin N → K,
  (∀ i, (fun l => ξ (i, l)) ∈ starIdentity_3 T η) ∧ (∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ starIdentity_3 T η) → colLeSpan AlgebraicClosureCarrier (Sum.elim η ξ) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim η x)) ∧
    ∃ W ≤ adjoin AlgebraicClosureCarrier (range (Sum.elim η ξ)), W ≠ ⊥ ∧ GeneralType AlgebraicClosureCarrier W
def SubmoduleUniformBoundsCondition : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → MvPolynomialElimCondition_2 → submoduleInProof_53 19 3 fun s C => SubalgebraEndCondition s fun K ι _ _ _ N T η => MatrixSymCondition s η → (∃ e, UniformBounds.GeneralPosition.Dominates e (starIdentity_3 T η)) → ∃ n ≤ C, ∃ P : MvPolynomial (ι ⊕ Fin n × Fin N) AlgebraicClosureCarrier, matrixInProof_9 C P ∧
  (∃ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ starIdentity_3 T η) ∧ aeval (Sum.elim η x) P ≠ 0) ∧ ∀ (κ : ι → ℚ) (x : Fin n × Fin N → ℚ), colLeSpan AlgebraicClosureCarrier η ≤ colLeSpan AlgebraicClosureCarrier (fun i => (κ i : AlgebraicClosureCarrier)) →
    (∀ i, (fun l => (x (i, l) : AlgebraicClosureCarrier)) ∈ starIdentity_3 T fun i => (κ i : AlgebraicClosureCarrier)) → eval (fun o => ((Sum.elim κ x o : ℚ) : AlgebraicClosureCarrier)) P = 0
def MvPolynomialTotalDegreeCondition_13 (k d : ℕ) (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop := submoduleInProof_53 k d fun s C => ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∀ N ≤ s, ∀ t : Set k,
  AlgebraicIndepOn ℚ id t → ∀ X : Set (Fin N → k), p s C (adjoin ℚ t) X
def MvPolynomialTotalDegreeCondition_34 : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → MvPolynomialElimCondition_2 → MvPolynomialTotalDegreeCondition_13 20 1 fun s C Ω X => (∃ T : Set (MvPolynomial _ _), (∀ A ∈ T, A.totalDegree ≤ s ∧ ∀ α, A.coeff α ∈ Ω) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
  (∃ e, UniformBounds.GeneralPosition.Dominates e X) → ValFrameCondition C Ω X
def SubmoduleCutOutInWeightCondition : Prop := submoduleInProof_53 7 3 fun s C => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N ≤ s, ∀ X : Set (Fin N → k), CutOutInWeight s X → (∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight C Z) ∧
  ∀ M ≤ s, ∀ f : (Fin N → k) →ₗ[k] Fin M → k, CutOutInWeight C {y | ∀ P, (∀ x ∈ X, eval (f x) P = 0) → eval y P = 0}
def SubringCharZeroCondition : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → MvPolynomialElimCondition_2 → MvPolynomialTotalDegreeCondition_13 21 1 fun s C Ω X => CutOutInWeight s X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ points Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight C Z ∧ ∀ e, ¬ UniformBounds.GeneralPosition.Dominates e Z
def PointsUniformCondition : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → MvPolynomialElimCondition_2 → PointBounds.Uniform ∧ PointBounds.Lang ∧ PointBounds.Count
end UniformPoints.Y
