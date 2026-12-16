module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.SValid

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {J : ColumnFunctional BinaryIndex} {W : ℝ}

def BelowInProof [Fintype ρ] [Fintype κ] (J : ColumnFunctional BinaryIndex) (W : ℝ) (s : FilteredColumnSystem BinaryIndex ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, IsShiftSubgradient J s sh → IsRowAllocation s.v sh w → r + logWeightPlusEntropy s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

private theorem inlEqToBlocks (h : IsRowAllocation (s.directSum s').v sh w) :
    IsRowAllocation s.v (fun i => sh (.inl i)) w.toBlocks₁₁ ∧
      IsRowAllocation s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ ∧
      logWeightPlusEntropy (s.directSum s').v w = logWeightPlusEntropy s.v w.toBlocks₁₁ + logWeightPlusEntropy s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ => h.supp _ _ rfl
  refine ⟨⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inl j) (.inl i), fun j => ?_, fun i => ?_⟩,
    ⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inr j) (.inr i), fun j => ?_, fun i => ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₁₁] using h.row (.inl j)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₁₁] using h.col (.inl i)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₂₂] using h.row (.inr j)
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₂₂] using h.col (.inr i)
  · simp [logWeightPlusEntropy, Fintype.sum_sum_type, h₁, h₂, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (haddImpl : IsAdmissibleLocalCondition I E J) (hs : s.IsAdmissible (LocalImpl I E))
  (hs' : s'.IsAdmissible (LocalImpl I E))
include haddImpl hs hs'

theorem inlGt_10 (h : IsShiftSubgradient J (s.directSum s') sh) : IsShiftSubgradient J s fun i => sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [haddImpl s s' hs hs', show (s.directSum s').withShifts (Sum.elim β s'.β) = (s.withShifts β).directSum s' from rfl,
    haddImpl (s.withShifts β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular] at this
  beta_reduce
  linarith

theorem inrGt_15 (h : IsShiftSubgradient J (s.directSum s') sh) : IsShiftSubgradient J s' fun i => sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [haddImpl s s' hs hs', show (s.directSum s').withShifts (Sum.elim s.β β) = s.directSum (s'.withShifts β) from rfl,
    haddImpl s (s'.withShifts β) hs hs'] at this
  simp [Fintype.sum_sum_type, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular] at this
  beta_reduce
  linarith

theorem BelowInProof.mprInProof {r r' : ℝ} (h : BelowInProof J W s r) (h' : BelowInProof J W s' r') :
    BelowInProof J W (s.directSum s') (r + r') := by
  intro sh w hsh hw
  obtain ⟨h₁, h₂, hc⟩ := inlEqToBlocks hw
  have := h _ _ (inlGt_10 haddImpl hs hs' hsh) h₁
  have := h' _ _ (inrGt_15 haddImpl hs hs' hsh) h₂
  rw [hc, haddImpl s s' hs hs', mul_add]
  linarith

end sum

theorem matrixEqZero_125 [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : IsRowAllocation (1 : Matrix ρ ρ ℤ) sh w) : logWeightPlusEntropy (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff : ∀ j i, j ≠ i → w j i = 0 := fun j i hji => h.supp j i (Matrix.one_apply_ne hji)
  have hdiag : ∀ j, w j j = 1 := fun j =>
    (sum_eq_single j (fun i _ hi => hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

theorem belowWittVector [Fintype ρ] [DecidableEq ρ] (hdiag : LocalWittVectorCondition I E J) {x : ρ → PartitionPath BinaryIndex}
    (hx : ∀ j, LocalImpl I E (x j)) (β : ρ → ℝ) : BelowInProof J W (FilteredColumnSystem.identitySystem x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : logWeightPlusEntropy (FilteredColumnSystem.identitySystem x β).v w = 0 := matrixEqZero_125 hw
  simp [h0, hdiag x β hx]

theorem rLeLog {P : Finset ℕ} {Δ : ℕ → ColumnFunctional BinaryIndex} : IsAdmissibleLocalCondition_2 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ),
      s.IsAdmissible (LocalImpl I E) →
      ∀ r, BelowInProof J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : FilteredColumnSystem BinaryIndex ρ κ), ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, Real.log ℓ) * J s - ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := fun _ => by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, hsh, hw, hc⟩ := h s hs ε hε
    have := hr sh w hsh hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hNeInProof
    push_neg at hNeInProof
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w hsh hw => by
      have := hNeInProof sh w hsh hw
      rw [key] at this
      linarith
    linarith

def addSubmonoidInProof_7 (haddImpl : IsAdmissibleLocalCondition I E J) (hdiag : LocalWittVectorCondition I E J) (W : ℝ) :
    AddSubmonoid (MvPolynomialSubringCondition I E × ℝ) where
  carrier := {x | ∃ a : MatrixValidIsAdmissibleSData I E, x.1 = idealInclusion a.valid ∧ BelowInProof J W a.s x.2}
  zero_mem' := ⟨⟨isAdmissibleInProof_7⟩, rfl, by
    simpa [aevalEqZero_2] using belowWittVector (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨isAdmissibleInProof_3 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, idealInclusionIdentity_5],
      h.mprInProof haddImpl a.valid b.valid h'⟩

end ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory
