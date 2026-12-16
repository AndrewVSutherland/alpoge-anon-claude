module
public import P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} {ρ κ ρ' κ' : Type}

structure MemFromBlocksData (Q : PartitionPath N → Prop) where
  x : PartitionPath N
  mem : Q x
  β : ℝ

namespace MemFromBlocksData
instance : Preorder (MemFromBlocksData Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def mvPolynomialPolynomial_2 (ϑ : ℝ) (l : MemFromBlocksData Q) : MemFromBlocksData Q := ⟨l.x, l.mem, l.β + ϑ⟩
def linearIndependentEqInl (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : FilteredColumnSystem N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def uNeFinrank (f : ColumnFunctional N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : ℝ :=
  f ((linearIndependentEqInl v l).subInProof φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem cardIdentity_35 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ v l = f ((linearIndependentEqInl v l).subInProof φ) + Fintype.card ρ * φ := by
  unfold uNeFinrank; congr!

variable (hz : Q PartitionPath.zero) (h : ColumnFunctionalAxioms Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem isAdmissibleInProof_6 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : ((linearIndependentEqInl v l).subInProof φ).IsAdmissible Q :=
  FilteredColumnSystem.isAdmissibleInProof_6 hz (fun i => (l i).mem) φ
include h

theorem wittVectorEqCard [DecidableEq ρ] (φ : ℝ) :
    f (FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ => hz]; simp

theorem valueEqZero_86 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : uNeFinrank f φ v l = 0 := by
  classical
  rw [cardIdentity_35, ← h.leAntisymmHsEq (isAdmissibleInProof_6 hz φ v l) (FilteredColumnSystem.isAdmissibleInProof (fun _ => hz) fun _ : ρ => -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    wittVectorEqCard hz h]
  ring

theorem matrixEqCard_3 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPolynomialPolynomial_2 (-φ) ⟨PartitionPath.zero, hz, 0⟩) =
      uNeFinrank f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := isAdmissibleInProof_6 hz φ v l
  have hs' := isAdmissibleInProof_6 hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ => mvPolynomialPolynomial_2 (-φ) ⟨PartitionPath.zero, hz, 0⟩)
  have h₁ := h.monoSelLe hs' hs (Equiv.refl ρ) Sum.inl (fun _ i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, mvPolynomialPolynomial_2])
  have h₂ := h.monoSelLe hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, mvPolynomialPolynomial_2, hφ])
  rw [cardIdentity_35, cardIdentity_35, le_antisymm h₂ h₁]; ring

theorem subIdentity_32 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f (φ - ϑ) v (fun i => mvPolynomialPolynomial_2 ϑ (l i)) = uNeFinrank f φ v l := by
  classical
  have e : (linearIndependentEqInl v fun i => mvPolynomialPolynomial_2 ϑ (l i)).subInProof (φ - ϑ) =
      ((linearIndependentEqInl v l).subInProof φ).withShifts fun i => ((linearIndependentEqInl v l).subInProof φ).β i + ϑ := by
    simp only [FilteredColumnSystem.subInProof, linearIndependentEqInl, mvPolynomialPolynomial_2, FilteredColumnSystem.withShifts, FilteredColumnSystem.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [cardIdentity_35, cardIdentity_35, e, h.raise _ ϑ (isAdmissibleInProof_6 hz φ v l)]; ring

theorem fromColsIdentity_3 [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MemFromBlocksData Q) :
    (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)).IsAdmissible Q ∧
    f ((linearIndependentEqInl (fromBlocks v w 0 v') (Sum.elim l l')).subInProof φ) =
      f (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)) := by
  have hb : (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)).IsAdmissible Q :=
    (isAdmissibleInProof_6 hz φ v l).elimEqMatrix (isAdmissibleInProof_6 hz φ v' l').1
      fun j => ⟨Sum.inr j, fun j' => by simp [FilteredColumnSystem.subInProof, one_apply], fun k => by simp⟩
  refine ⟨hb, h.leAntisymmHsEq hb (isAdmissibleInProof_6 hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [FilteredColumnSystem.subInProof, FilteredColumnSystem.blockUpperTriangular, linearIndependentEqInl, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem matrixEqAdd_7 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MemFromBlocksData Q) :
    uNeFinrank f φ (fromBlocks v 0 0 v') (Sum.elim l l') = uNeFinrank f φ v l + uNeFinrank f φ v' l' := by
  classical
  have ha := h.add _ _ (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ v' l')
  rw [FilteredColumnSystem.directSum, ← fromCols_zero] at ha
  rw [cardIdentity_35, cardIdentity_35, cardIdentity_35, (fromColsIdentity_3 hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem addLeMatrix_3 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → MemFromBlocksData Q) : uNeFinrank f φ v l + uNeFinrank f φ v' l' ≤ uNeFinrank f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := fromColsIdentity_3 hz h φ v l w v' l'
  have ht := (h.add _ _ (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ v' l')).symm.trans_le
    (h.triangular _ (fromCols w 0) _ (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ v' l') hb)
  rw [cardIdentity_35, cardIdentity_35, cardIdentity_35, hw, Fintype.card_sum]
  push_cast
  linarith

theorem mulBoundInProof_37 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (q : Matrix κ κ' ℤ) (l' : κ' → MemFromBlocksData Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : uNeFinrank f φ (v * q) l' ≤ uNeFinrank f φ v l := by
  classical
  have := h.mono ((linearIndependentEqInl v l).subInProof φ) ((linearIndependentEqInl (v * q) l').subInProof φ) 1 1 (fromBlocks q 0 0 1)
    (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, fromCols_mul_fromBlocks]) ?_
  · rw [cardIdentity_35, cardIdentity_35]; linarith
  rintro (i | i) (i' | i') hNeInProof
  · obtain ⟨hx, hβ⟩ := hq i i' hNeInProof; exact ⟨hx.symm, hβ⟩
  · exact (hNeInProof rfl).elim
  · exact (hNeInProof rfl).elim
  · exact ⟨rfl, le_rfl⟩

theorem mulBoundInProof_36 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ (p * v) l ≤ uNeFinrank f φ v l := by
  classical
  have hd := FilteredColumnSystem.isAdmissibleInProof (Q := Q) (fun _ : ρ' => hz) fun _ => -φ
  have hd₀ := FilteredColumnSystem.isAdmissibleInProof (Q := Q) (fun _ : ρ => hz) fun _ => -φ
  have hs := isAdmissibleInProof_6 hz φ v l
  have hs' := isAdmissibleInProof_6 hz φ (p * v) l
  have hb : ((FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ).blockUpperTriangular (fromCols v 0)
      ((linearIndependentEqInl (p * v) l).subInProof φ)).IsAdmissible Q :=
    hd₀.elimEqMatrix hs'.1 fun j => ⟨Sum.inr j, fun j' => by simp [FilteredColumnSystem.subInProof, one_apply], fun k => by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.mprInProof hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.triangular _ (fromCols v 0) _ hd₀ hs' hb
    rw [FilteredColumnSystem.directSum] at h₁ h₂
    rw [← FilteredColumnSystem.directSum, h.add _ _ hs hd, wittVectorEqCard hz h] at h₁
    rw [← FilteredColumnSystem.directSum, h.add _ _ hd₀ hs', wittVectorEqCard hz h] at h₂
    rw [cardIdentity_35, cardIdentity_35]; linarith
  · simp only [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.subInProof, FilteredColumnSystem.identitySystem, linearIndependentEqInl, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') hNeInProof
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (hNeInProof rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at hNeInProof

theorem rankEqOne (φ : ℝ) (l : MemFromBlocksData Q) :
    uNeFinrank f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (FilteredColumnSystem.twoColumnTest l.x PartitionPath.zero (-φ - l.β)) - (-φ - l.β) := by
  have e := h.leAntisymmHsEq (FilteredColumnSystem.starIdentityIsAdmissible l.mem hz l.β (-φ))
    (isAdmissibleInProof_6 hz φ (of fun _ _ : Unit => 1) fun _ => l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [cardIdentity_35, e, h.starIdentityEqAdd l.mem hz]
  simp
  ring
end MemFromBlocksData

theorem ColumnFunctionalAxioms.diagHxLe (h : ColumnFunctionalAxioms Q f) {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  have hp : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
    ⟨fun b => by cases b <;> simpa [FilteredColumnSystem.twoColumnTest], fun _ => ⟨true, fun _ => by simp [FilteredColumnSystem.twoColumnTest]⟩⟩
  have := h.monoSelLe hp (FilteredColumnSystem.isAdmissibleInProof (fun _ : Unit => hx') fun _ => ϑ) (Equiv.refl Unit)
    (fun _ => true)
    (fun _ _ => by simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.identitySystem]) (fun _ => by simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.identitySystem])
    (fun _ => by simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.identitySystem])
  simpa [h.diag _ _ fun _ => hx'] using this

variable [DecidableEq N]
theorem BGtIsAdmissibleSubData.tendstoGtAtBot (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) (l : MemFromBlocksData Q) :
    Tendsto (fun φ => MemFromBlocksData.uNeFinrank f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ => -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendstoAtTop_6 l.x.norm).comp hg) (fun φ => ?_) (fun φ => ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.bGt.diagHxLe l.mem hQ.zero _)).trans_eq
      (MemFromBlocksData.rankEqOne hQ.zero hf.bGt φ l).symm
  · exact (MemFromBlocksData.rankEqOne hQ.zero hf.bGt φ l).trans_le (BGtIsAdmissibleSubData.subLeNorm hQ h hf l.mem _).1

def BGtIsAdmissibleSubData.aevalIffMonotone (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) : PreorderMonotoneMonotoneShiftData (MemFromBlocksData Q) where
  o := ⟨PartitionPath.zero, hQ.zero, 0⟩
  sh := MemFromBlocksData.mvPolynomialPolynomial_2
  monotoneInProof_6 _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [MemFromBlocksData.mvPolynomialPolynomial_2]; linarith)
  addBound_27 _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  lBound _ := And.intro rfl (add_zero _).le
  lBound_2 _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := MemFromBlocksData.uNeFinrank f
  valueEqZero_86 φ := MemFromBlocksData.valueEqZero_86 hQ.zero hf.bGt φ
  matrixEqCard_3 _ _ hφ := MemFromBlocksData.matrixEqCard_3 hQ.zero hf.bGt hφ
  subIdentity_32 φ ϑ := MemFromBlocksData.subIdentity_32 hQ.zero hf.bGt φ ϑ
  matrixEqAdd_7 φ := MemFromBlocksData.matrixEqAdd_7 hQ.zero hf.bGt φ
  mulBoundInProof_37 φ := MemFromBlocksData.mulBoundInProof_37 hQ.zero hf.bGt φ
  mulBoundInProof_36 φ := MemFromBlocksData.mulBoundInProof_36 hQ.zero hf.bGt φ
  addLeMatrix_3 φ := MemFromBlocksData.addLeMatrix_3 hQ.zero hf.bGt φ
  tendstoGtAtBot := BGtIsAdmissibleSubData.tendstoGtAtBot hQ h hf

end ArithmeticProofFramework
