module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ElimBound

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory

structure MatrixAttributeFromColsData (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure MatrixAttributeFromColsData.MatrixColRowSumProdDistribData (τ τ' : MatrixAttributeFromColsData C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem cBound_19 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem cBound_11 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem MatrixAttributeFromColsData.existsCBoundVecMulOne (τ : MatrixAttributeFromColsData C R) : ∃ f g, τ.MatrixColRowSumProdDistribData τ f g := by
  classical
  exact ⟨1, 1, cBound_11, cBound_11, vecMul_one _, by simp⟩

theorem MatrixAttributeFromColsData.existsCBoundCol (τ τ' τ'' : MatrixAttributeFromColsData C R) (h : ∃ f g, τ.MatrixColRowSumProdDistribData τ' f g)
    (h' : ∃ f g, τ'.MatrixColRowSumProdDistribData τ'' f g) : ∃ f g, τ.MatrixColRowSumProdDistribData τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, cBound_19 b.col a.col, cBound_19 b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (MatrixAttributeFromColsData C R) where
  le τ τ' := ∃ f g, τ.MatrixColRowSumProdDistribData τ' f g
  le_refl := MatrixAttributeFromColsData.existsCBoundVecMulOne
  le_trans := MatrixAttributeFromColsData.existsCBoundCol

theorem MatrixAttributeFromColsData.existsDiagonalOfNotNot (τ : MatrixAttributeFromColsData C R) : ∃ f g, τ.MatrixColRowSumProdDistribData ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (MatrixAttributeFromColsData C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := MatrixAttributeFromColsData.existsDiagonalOfNotNot

variable (r : PreorderMatrixColTagData C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def isIntegralToSubring (τ : ι → MatrixAttributeFromColsData C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def matrixAckMembership (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def algebraMapIdentity (τ : ι → MatrixAttributeFromColsData C R) : ℝ≥0 := r.N Prod.snd Prod.snd (isIntegralToSubring τ)
def submoduleMembership_2 (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (isIntegralToSubring τ) (matrixAckMembership τ t))

theorem submoduleMembershipBound (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : algebraMapIdentity r τ ≤ submoduleMembership_2 r τ t :=
  elimBound_9 r _ _ _ _ _

theorem submoduleMembershipBound_3 (τ : ι → MatrixAttributeFromColsData C R) : submoduleMembership_2 r τ (0 : Matrix κ ι ℚ) ≤ algebraMapIdentity r τ := by
  classical
  have e : fromRows (isIntegralToSubring τ) (matrixAckMembership τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * isIntegralToSubring τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [matrixAckMembership]
  rw [submoduleMembership_2, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem submoduleMembershipBound_4 (τ : ι → MatrixAttributeFromColsData C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    submoduleMembership_2 r τ (s * t) ≤ submoduleMembership_2 r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (isIntegralToSubring τ) (matrixAckMembership τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (isIntegralToSubring τ) (matrixAckMembership τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, matrixAckMembership, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [submoduleMembership_2, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

theorem submoduleMembershipBound_2 (σ : κ → MatrixAttributeFromColsData C R) (τ : ι → MatrixAttributeFromColsData C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    submoduleMembership_2 r τ (s * t) + algebraMapIdentity r σ ≤ algebraMapIdentity r τ + submoduleMembership_2 r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).MatrixColRowSumProdDistribData (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : matrixAckMembership σ s * F = matrixAckMembership τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [matrixAckMembership, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : isIntegralToSubring σ * F = G * isIntegralToSubring τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [isIntegralToSubring, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [submoduleMembership_2, submoduleMembership_2, algebraMapIdentity, algebraMapIdentity, ← hout]
  refine elimBound_5 r Prod.snd (matrixAckMembership σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem elimEqFromBlocks (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    isIntegralToSubring (Sum.elim τ τ') x y =
      fromBlocks (isIntegralToSubring τ) 0 0 (isIntegralToSubring τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [isIntegralToSubring] <;>
    split_ifs <;> simp_all

theorem elimEqAdd_5 (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) :
    algebraMapIdentity r (Sum.elim τ τ') = algebraMapIdentity r τ + algebraMapIdentity r τ' := by
  refine (leAntisymmHsEq r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (elimEqFromBlocks τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem submoduleMembershipEqElim (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : submoduleMembership_2 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (isIntegralToSubring τ) (matrixAckMembership τ t))
          (fromRows 0 (matrixAckMembership τ' w)) 0 (fromRows (isIntegralToSubring τ') (matrixAckMembership τ' t'))) := by
  refine leAntisymmHsEq r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [isIntegralToSubring, matrixAckMembership] <;> split_ifs <;> simp_all

theorem submoduleMembershipIdentity_3 (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    submoduleMembership_2 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = submoduleMembership_2 r τ t + submoduleMembership_2 r τ' t' ∧
      submoduleMembership_2 r τ t + submoduleMembership_2 r τ' t' ≤ submoduleMembership_2 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (matrixAckMembership τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [matrixAckMembership]
  rw [submoduleMembershipEqElim, submoduleMembershipEqElim, h0]
  exact r.block _ _ _ _ _ _ _

def lengthInProof (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : ℝ≥0 := submoduleMembership_2 r τ t - algebraMapIdentity r τ

theorem submoduleMembershipIdentity (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) :
    (lengthInProof r τ t : ℝ) = submoduleMembership_2 r τ t - algebraMapIdentity r τ :=
  NNReal.coe_sub (submoduleMembershipBound r τ t)

theorem matrixEqZero_126 (τ : ι → MatrixAttributeFromColsData C R) : lengthInProof r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (submoduleMembershipBound_3 r τ)

theorem mulEqM (σ : κ → MatrixAttributeFromColsData C R) (τ : ι → MatrixAttributeFromColsData C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    lengthInProof r τ (s * t) ≤ lengthInProof r σ s ∧ lengthInProof r τ (s * t) ≤ lengthInProof r τ t := by
  have h1 := NNReal.coe_le_coe.2 (submoduleMembershipBound_2 r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (submoduleMembershipBound_4 r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [submoduleMembershipIdentity, submoduleMembershipIdentity] <;> linarith

theorem elimIdentity_71 (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    lengthInProof r (Sum.elim τ τ') (fromBlocks t 0 0 t') = lengthInProof r τ t + lengthInProof r τ' t' ∧
      lengthInProof r τ t + lengthInProof r τ' t' ≤ lengthInProof r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := submoduleMembershipIdentity_3 r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (elimEqAdd_5 r τ τ')
  have h1Impl := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb h1Impl h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, submoduleMembershipIdentity] <;> linarith

def rankBoundElimIdentity : PreorderMatrixRankBoundElimLamData ℚ (MatrixAttributeFromColsData C R) where
  rk _ τ t := lengthInProof r τ t
  eRkIffIsAlgebraic _ τ := matrixEqZero_126 r τ
  rankBound_3 _ σ τ s t _ h := mulEqM r σ τ s t h
  hMap_53 _ _ τ τ' t t' w _ _ _ := elimIdentity_71 r τ τ' t t' w

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
