import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

open Arithmetic.MilnorWood.Order

namespace Arithmetic.MilnorWood.TranspositionSystems

private theorem vIdentity_17 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) (h : v ∉ e) :
    matrixGeneralLinearGroup e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [matrixGeneralLinearGroup, Sym2.lift_mk]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private theorem eIdentity_4 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) : matrixGeneralLinearGroup e (matrixGeneralLinearGroup e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [matrixGeneralLinearGroup, Sym2.lift_mk]

private theorem addIdentity_1102 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (v : V) (i : Fin d)
    (l : List (Fin d)) : (cardEqPos ε v (i :: l)).2.length =
      (if v ∈ ε i then 1 else 0) + (cardEqPos ε (matrixGeneralLinearGroup (ε i) v) l).2.length := by
  by_cases h : v ∈ ε i
  · simp [cardEqPos, h, Nat.add_comm]
  · simp [cardEqPos, h, vIdentity_17 _ _ h]

private theorem sublistInProof {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) :
    ∀ (l : List (Fin d)) (v : V), (cardEqPos ε v l).2.Sublist l
  | [], v => by simp [cardEqPos]
  | i :: l, v => by
    by_cases h : v ∈ ε i
    · simp only [cardEqPos, h, ite_true]
      exact (sublistInProof ε l _).cons_cons i
    · simp only [cardEqPos, h, ite_false]
      exact (sublistInProof ε l v).cons i

private theorem sumEqCard_13 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (A : Finset V) :
    ∀ l : List (Fin d), (∀ i ∈ l, ∀ v ∈ A, matrixGeneralLinearGroup (ε i) v ∈ A) →
      ∑ v ∈ A, (cardEqPos ε v l).2.length = (l.map fun i => Finset.card {v ∈ A | v ∈ ε i}).sum
  | [], _ => by simp [cardEqPos]
  | i :: l, hA => by
    have hl : ∀ j ∈ l, ∀ v ∈ A, matrixGeneralLinearGroup (ε j) v ∈ A := fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hi : ∀ v ∈ A, matrixGeneralLinearGroup (ε i) v ∈ A := hA i List.mem_cons_self
    have hsum : ∑ v ∈ A, (cardEqPos ε (matrixGeneralLinearGroup (ε i) v) l).2.length = ∑ v ∈ A, (cardEqPos ε v l).2.length :=
      Finset.sum_nbij' (fun v => matrixGeneralLinearGroup (ε i) v) (fun v => matrixGeneralLinearGroup (ε i) v) hi hi
        (fun v _ => eIdentity_4 _ v) (fun v _ => eIdentity_4 _ v) (fun _ _ => rfl)
    simp only [addIdentity_1102, Finset.sum_add_distrib, hsum, sumEqCard_13 ε A l hl, List.map_cons,
      List.sum_cons, Finset.sum_boole, Nat.cast_id]

private theorem cardIdentity_143 {V : Type} [DecidableEq V] (e : Sym2 V) (he : ¬e.IsDiag) (A : Finset V)
    (hA : ∀ v ∈ A, matrixGeneralLinearGroup e v ∈ A) :
    Finset.card {v ∈ A | v ∈ e} = if ∃ v ∈ A, v ∈ e then 2 else 0 := by
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mk_isDiag_iff] at he
    have hp : p ∈ A → q ∈ A := fun h => by simpa [matrixGeneralLinearGroup, Sym2.lift_mk] using hA p h
    have hq : q ∈ A → p ∈ A := fun h => by simpa [matrixGeneralLinearGroup, Sym2.lift_mk] using hA q h
    split_ifs with h
    · obtain ⟨v, hvImpl, hMatrixMembership⟩ := h
      have hCoeffMemComap : p ∈ A := by
        rcases Sym2.mem_iff.1 hMatrixMembership with rfl | rfl
        · exact hvImpl
        · exact hq hvImpl
      have : ({v ∈ A | v ∈ s(p, q)} : Finset V) = {p, q} := by
        ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨hCoeffMemComap, Or.inl rfl⟩
          · exact ⟨hp hCoeffMemComap, Or.inr rfl⟩
      rw [this, Finset.card_pair he]
    · simp only [not_exists, not_and] at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v hvImpl => h v hvImpl

private theorem kIdentity_2 {d : ℕ} (normalForm : MvPolynomialHouseExpHouseData) (l : List (Fin d)) (hl : KillingFormToSubmoduleCondition l) : existsNumberFieldFinrank (matrixNeNatAbs l) = l := by
  have hex : ∃ l', KillingFormToSubmoduleCondition l' ∧ matrixNeNatAbs l' = matrixNeNatAbs l := ⟨l, hl, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact (normalForm d (matrixNeNatAbs l)).unique hspec ⟨hl, rfl⟩

private theorem finRangeEqSum {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ S)).map f).sum = ∑ i ∈ S, f i := by
  have key : ∀ l : List (Fin n),
      ((l.filter (· ∈ S)).map f).sum = (l.map fun i => if i ∈ S then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a ∈ S <;> simp [h, ih]
  rw [key, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]


private theorem finRangeIdentity_2 (normalForm : MvPolynomialHouseExpHouseData) {d : ℕ} (S : Finset (Fin d)) :
    existsNumberFieldFinrank (cardLeAdd S) = (List.finRange d).filter (· ∈ S) :=
  kIdentity_2 normalForm _ ((((List.pairwise_lt_finRange _).filter _).imp ne_of_lt).isChain)

private theorem subIdentity_333 {d : ℕ} :
    ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → toFunInvFun l = l.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [toFunInvFun]
  | a :: b :: l, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have hstepImpl : polynomialIdentity_2 (some a) (some b) = 1 :=
      Int.sign_eq_one_of_pos (by have : (a : ℕ) < b := hab; omega)
    rw [toFunInvFun, hstepImpl, subIdentity_333 (b :: l) hl.of_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons]
    push_cast
    ring

private theorem epsilonEqSub (normalForm : MvPolynomialHouseExpHouseData) (branch : AnalyticOnNhdSubfieldCondition) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (h : endInProof_2 ε v (cardLeAdd S) ≠ 1) :
    epsilonInProof (endInProof_2 ε v (cardLeAdd S)) = ((existsNumberFieldFinrank (endInProof_2 ε v (cardLeAdd S))).length : ℤ) - 1 := by
  have hMvPolynomialEqK : ((cardEqPos ε v ((List.finRange d).filter (· ∈ S))).2).Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter _).sublist (sublistInProof ε _ v)
  have hdel : endInProof_2 ε v (cardLeAdd S) = matrixNeNatAbs (cardEqPos ε v ((List.finRange d).filter (· ∈ S))).2 := by
    rw [endInProof_2, finRangeIdentity_2 normalForm]
  have hNeInProof : (cardEqPos ε v ((List.finRange d).filter (· ∈ S))).2 ≠ [] := by
    intro h0
    exact h (by rw [hdel, h0]; rfl)
  rw [hdel, kIdentity_2 normalForm _ (hMvPolynomialEqK.imp ne_of_lt).isChain, (branch d).1 _ (hMvPolynomialEqK.imp ne_of_lt).isChain]
  exact subIdentity_333 _ hMvPolynomialEqK hNeInProof

private theorem unfoldSubgroupMem {d : ℕ} (S : Finset (Fin d)) : cardLeAdd S ∈ intermediateFieldGt S := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem powIdentity_275 (arithmeticCondition_4 : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (g : Order.DualNumberInProof (d + 2)) (v : V) (j : ℕ)
    (h : endInProof_2 ε (subalgebraMatrixInl ε v g) (g ^ j) = 1) : endInProof_2 ε v (g ^ j) = 1 := by
  have hW := arithmeticCondition_4 d V ε
  have hmul : ∀ u a b, subalgebraMatrixInl ε u (a * b) = subalgebraMatrixInl ε (subalgebraMatrixInl ε u a) b ∧
      endInProof_2 ε u (a * b) = endInProof_2 ε u a * endInProof_2 ε (subalgebraMatrixInl ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  have hback : ∀ u, subalgebraMatrixInl ε (subalgebraMatrixInl ε u g) g⁻¹ = u := fun u => by
    rw [← (hmul u g g⁻¹).1, mul_inv_cancel, (hW u).2.1]
  have hfix : subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) (g ^ j) = subalgebraMatrixInl ε v g := by
    rw [← ((hW _).2.2.2.2 (g ^ j)).2.1, h, (hW _).2.1]
  have hend : subalgebraMatrixInl ε (subalgebraMatrixInl ε v (g ^ j)) g = subalgebraMatrixInl ε v g := by
    rw [← (hmul v (g ^ j) g).1, ← pow_succ, pow_succ', (hmul v g (g ^ j)).1, hfix]
  have hvImpl : subalgebraMatrixInl ε v (g ^ j) = v := by
    rw [← hback (subalgebraMatrixInl ε v (g ^ j)), hend, hback]
  have h1 : endInProof_2 ε v (g ^ (j + 1)) = endInProof_2 ε v g := by
    rw [pow_succ', (hmul v g (g ^ j)).2, h, mul_one]
  have h2 : endInProof_2 ε v (g ^ (j + 1)) = endInProof_2 ε v (g ^ j) * endInProof_2 ε v g := by
    rw [pow_succ, (hmul v (g ^ j) g).2, hvImpl]
  exact mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)

private theorem iccEqRange_7 (normalForm : MvPolynomialHouseExpHouseData) (branch : AnalyticOnNhdSubfieldCondition) (arithmeticCondition_4 : ForAllDataGenCondition) (least : ProjectiveVarietiesCondition_8)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (n : ℕ) : ∀ v : V, (∀ j ∈ Set.Icc 1 (n + 1), endInProof_2 ε v (cardLeAdd S ^ j) ≠ 1) →
      epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
        ((existsNumberFieldFinrank (endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ j)) (cardLeAdd S))).length : ℤ) - 2 * n - 1 := by
  have hW := arithmeticCondition_4 d V ε
  have hmul : ∀ u a b, subalgebraMatrixInl ε u (a * b) = subalgebraMatrixInl ε (subalgebraMatrixInl ε u a) b ∧
      endInProof_2 ε u (a * b) = endInProof_2 ε u a * endInProof_2 ε (subalgebraMatrixInl ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  induction n with
  | zero =>
    intro v hNeInProof
    have h1 := hNeInProof 1 ⟨le_rfl, le_rfl⟩
    rw [pow_one] at h1
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, (hW v).2.1, CharP.cast_eq_zero,
      mul_zero, sub_zero]
    exact epsilonEqSub normalForm branch ε S v h1
  | succ n ih =>
    intro v hNeInProof
    set c := cardLeAdd S with hc
    set w := subalgebraMatrixInl ε v c with hw
    have hne' : ∀ j ∈ Set.Icc 1 (n + 1), endInProof_2 ε w (c ^ j) ≠ 1 := fun j hj h0 =>
      hNeInProof j ⟨hj.1, by have := hj.2; omega⟩ (powIdentity_275 arithmeticCondition_4 ε c v j h0)
    have hP : endInProof_2 ε v (c ^ (n + 1 + 1)) = endInProof_2 ε v c * endInProof_2 ε w (c ^ (n + 1)) := by
      rw [pow_succ' c (n + 1), (hmul v c _).2]
    have hneq : endInProof_2 ε v (c ^ (n + 1 + 1)) ≠ endInProof_2 ε v c := by
      intro h
      rw [hP] at h
      exact hNeInProof (n + 1) ⟨by omega, by omega⟩
        (powIdentity_275 arithmeticCondition_4 ε c v (n + 1) (mul_left_cancel (h.trans (mul_one _).symm)))
    have hl := least d V ε S v (c ^ (n + 1 + 1)) (Subgroup.pow_mem _ (unfoldSubgroupMem S) _)
      (hNeInProof (n + 1 + 1) ⟨by omega, le_rfl⟩) hneq
    rw [cardIdentity_7, hP, inv_mul_cancel_left] at hl
    have h1 := hNeInProof 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at h1
    have hbase := epsilonEqSub normalForm branch ε S v h1
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), ((existsNumberFieldFinrank (endInProof_2 ε (subalgebraMatrixInl ε v (c ^ j)) c)).length : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((existsNumberFieldFinrank (endInProof_2 ε (subalgebraMatrixInl ε w (c ^ j)) c)).length : ℤ) +
          ((existsNumberFieldFinrank (endInProof_2 ε v c)).length : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, (hW v).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', (hmul v c _).1]
    rw [hP, hsum]
    have := ih w hne'
    push_cast
    linarith

private theorem sumEqCard_15 (normalForm : MvPolynomialHouseExpHouseData) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (hε : ∀ i, ¬(ε i).IsDiag) (A : Finset V)
    (hA : ∀ i ∈ S, ∀ v ∈ A, matrixGeneralLinearGroup (ε i) v ∈ A) :
    ∑ v ∈ A, (existsNumberFieldFinrank (endInProof_2 ε v (cardLeAdd S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i} := by
  set L := (List.finRange (d + 2)).filter (· ∈ S) with hL
  have hPairwiseEqPairwiseLtFinRange : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hKIdentityIdentity_2 : existsNumberFieldFinrank (cardLeAdd S) = L := kIdentity_2 normalForm L (hPairwiseEqPairwiseLtFinRange.imp ne_of_lt).isChain
  have hnfImpl : ∀ v, existsNumberFieldFinrank (endInProof_2 ε v (cardLeAdd S)) = (cardEqPos ε v L).2 := fun v => by
    rw [endInProof_2, hKIdentityIdentity_2]
    exact kIdentity_2 normalForm _ (((hPairwiseEqPairwiseLtFinRange.sublist (sublistInProof ε L v)).imp ne_of_lt).isChain)
  have hCoeffMemL : ∀ i ∈ L, ∀ v ∈ A, matrixGeneralLinearGroup (ε i) v ∈ A := fun i hi => hA i (by simpa [hL] using hi)
  simp only [hnfImpl]
  rw [sumEqCard_13 ε A L hCoeffMemL, hL, finRangeEqSum,
    Finset.sum_congr rfl fun i _ => cardIdentity_143 (ε i) (hε i) A (hA i ‹_›)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem normalFormBranch : ArithmeticCondition_418 := by
  intro normalForm branch arithmeticCondition_4 least d V _ _ ε S
  exact ⟨fun v n hNeInProof => iccEqRange_7 normalForm branch arithmeticCondition_4 least ε S n v hNeInProof,
    fun hε A hA => sumEqCard_15 normalForm ε S hε A hA⟩

end Arithmetic.MilnorWood.TranspositionSystems
