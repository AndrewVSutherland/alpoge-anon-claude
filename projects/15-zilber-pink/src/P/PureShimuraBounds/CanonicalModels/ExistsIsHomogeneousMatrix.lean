import P.PureShimuraBounds.CanonicalModels.MatrixIdentity
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinearImpl Z) {P : MvPolynomial σ ℂ}
theorem isHomogeneousInProof_70 [DecidableEq σ] {c : subringInProof_17 σ j → ℂ} (h : ∀ μ : {μ : subringInProof_17 σ j // Finsupp.weight 1 (finsuppAntidiagIffDegree μ) ≠ j}, c μ.1 = 0) :
    (valuationLtOne_3 c).IsHomogeneous j := fun μ n => by
  obtain ⟨μ, rfl⟩ : μ ∈ Set.range finsuppAntidiagIffDegree := by_contra fun q => n (coeffEqZero_5 _ q)
  exact by_contra fun q => n ((coeffIdentity_27 _ _).trans (h ⟨μ, q⟩))
include z
theorem ncardBound_2 [LstSubgroupCondition ℂ β] {S : Unit × β → Prop} (supportEqUpdate : ElimCardValuationSubringCondition (A 1 Z) S) (cc : contDiffAtEqFderiv ℂ β ≤ A 1 Z) {b} (h : S ((), b)) :
    ∃ b, S ((), b) ∧ MvPolynomialMatrixCondition ℂ (A 4 Z) b := by
  obtain ⟨c, c1, ofNatCond⟩ := (ForAllDataInProof.intermediateFieldInProof_10 Unit _ (A 1 Z) ((sAImpl z).factorialBoundIdentity 1) (Nat.zero_le _) cc _ supportEqUpdate () () b h).1
  rw [addIdentity_20] at ofNatCond
  have al : MvPolynomialMatrixCondition ℂ (A 1 (A 3 Z)) c := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit _ _ ((sAImpl z).factorialBoundIdentity 3) (Nat.zero_le _) (cc.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) Z)) _ _ (·.elim) ofNatCond
  rw [addIdentity_20] at al
  exact ⟨c, c1, al⟩
theorem pMembership (l : Fintype.card σ ≤ Z) (l' : j ≤ Z) {x : ι → σ → ℂ} (s : ∀ y i, IsAlgebraicSubringCondition Z (x y i)) (p : P.IsHomogeneous j) (n : P ≠ 0)
    (e : ∀ y, eval (x y) P = 0) : ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous j ∧ matrixInProof_9 (A 4 Z) Q ∧ ∀ y, eval (x y) Q = 0 := by
  classical
  have : mulIdentity (cardGt z) (Fintype.card σ) 0 := ⟨l⟩
  have : mulIdentity (cardGt z) j 0 := ⟨l'⟩
  have : ∀ y, CsImpl ℂ (cardGt z) (x y) 0 := fun y => ⟨fun i => s y i.1⟩
  have evalIdentity_4 := subringEqP p.totalDegree_le
  obtain ⟨μ₀, n₀⟩ : ∃ μ : subringInProof_17 σ j, P.coeff (finsuppAntidiagIffDegree μ) ≠ 0 := by_contra fun q => n (evalIdentity_4.symm.trans
    (Finset.sum_eq_zero fun μ _ => (congrArg (monomial (finsuppAntidiagIffDegree μ)) (not_not.1 fun t => q ⟨μ, t⟩)).trans (map_zero _)))
  have supportEqUpdate : ElimCardValuationSubringCondition (A 1 Z) fun c : Unit × (subringInProof_17 σ j → ℂ) => (∀ μ : {μ : subringInProof_17 σ j // Finsupp.weight 1 (finsuppAntidiagIffDegree μ) ≠ j}, c.2 μ.1 = 0) ∧
      (∀ y, eval (x y) (valuationLtOne_3 c.2) = 0) ∧ c.2 μ₀ ≠ 0 := addSubmonoidImp z
  obtain ⟨c, ⟨c1, c2, c3Impl⟩, al⟩ := ncardBound_2 z supportEqUpdate (containsSpecialLinearIntermediate z _) (b := fun μ => P.coeff (finsuppAntidiagIffDegree μ))
    ⟨fun μ => by_contra fun n => μ.2 (p n), fun y => (congrArg _ evalIdentity_4).trans (e y), n₀⟩
  exact ⟨valuationLtOne_3 c, fun t => c3Impl ((coeffIdentity_27 c μ₀).symm.trans (by rw [t]; rfl)), isHomogeneousInProof_70 c1,
    matrixInProof_211 (fun μ => al (μ, ())) ((containsSpecialLinearIntermediate z _).trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) Z)), c2⟩
theorem existsIsHomogeneousMatrix (l : Fintype.card σ ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) {x x' : ι → σ → ℂ} {a b : ι → Option κ → ℂ}
    (s : ∀ y, (∀ i, IsAlgebraicSubringCondition Z (x y i) ∧ IsAlgebraicSubringCondition Z (x' y i)) ∧ ∀ i, IsAlgebraicSubringCondition Z (a y i) ∧ IsAlgebraicSubringCondition Z (b y i)) (y₀ : ι) (o : κ)
    {S : (κ → MvPolynomial σ ℂ) → ℂ → Prop} (e : ∀ Q ρ, S Q ρ ↔ (∀ y i, eval (x y) (Q i) * b y (some i) = a y (some i) * eval (x y) (Q o)) ∧
      (∀ y, eval (x' y) (Q o) * b y none = ρ * (a y none * eval (x y) (Q o))) ∧ eval (x y₀) (Q o) ≠ 0)
    {Q ρ} (p : ∀ i, (Q i).IsHomogeneous j) (h : S Q ρ) : ∃ Q ρ, (∀ i, (Q i).IsHomogeneous j ∧ matrixInProof_9 (A 4 Z) (Q i)) ∧ S Q ρ := by
  classical
  have : mulIdentity (cardGt z) (Fintype.card σ) 0 := ⟨l.1⟩
  have : mulIdentity (cardGt z) j 0 := ⟨l.2.1⟩
  have : mulIdentity (cardGt z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, CsImpl ℂ (cardGt z) (x y) 0 := fun y => ⟨fun i => ((s y).1 i.1).1⟩
  have : ∀ y, CsImpl ℂ (cardGt z) (x' y) 0 := fun y => ⟨fun i => ((s y).1 i.1).2⟩
  have : ∀ y i, CsImpl ℂ (cardGt z) (a y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).1⟩
  have : ∀ y i, CsImpl ℂ (cardGt z) (b y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).2⟩
  have supportEqUpdate : ElimCardValuationSubringCondition (A 1 Z) fun c : Unit × (κ → subringInProof_17 σ j → ℂ) × ℂ =>
      (∀ i (μ : {μ : subringInProof_17 σ j // Finsupp.weight 1 (finsuppAntidiagIffDegree μ) ≠ j}), c.2.1 i μ.1 = 0) ∧
      (∀ y i, eval (x y) (valuationLtOne_3 (c.2.1 i)) * b y (some i) = a y (some i) * eval (x y) (valuationLtOne_3 (c.2.1 o))) ∧
      (∀ y, eval (x' y) (valuationLtOne_3 (c.2.1 o)) * b y none = c.2.2 * (a y none * eval (x y) (valuationLtOne_3 (c.2.1 o)))) ∧
        eval (x y₀) (valuationLtOne_3 (c.2.1 o)) ≠ 0 := addSubmonoidImp z
  obtain ⟨c, ⟨c1, c2⟩, al⟩ := ncardBound_2 z supportEqUpdate (containsSpecialLinearIntermediate z _) (b := (fun i μ => (Q i).coeff (finsuppAntidiagIffDegree μ), ρ)) ⟨fun i μ => by_contra fun n => μ.2 (p i n), by
    simp only [fun i => subringEqP (p i).totalDegree_le]
    exact (e Q ρ).1 h⟩
  exact ⟨fun i => valuationLtOne_3 (c.1 i), c.2, fun i => ⟨isHomogeneousInProof_70 (c1 i), matrixInProof_211 (fun μ => al (.inl (i, μ, ()))) ((containsSpecialLinearIntermediate z _).trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) Z))⟩,
    (e _ _).2 c2⟩
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
