import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace arithmeticLevelSeven_6

theorem unfoldLeAntisymmEq_19 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ π) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem dirEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) (a b : Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, unfoldLeAntisymmEq_19]; rfl

def permInProof_7 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem permIdentity_4 : permInProof_7 0 = 2 := by decide
theorem permIdentity_8 : permInProof_7 1 = 3 := by decide
theorem permEqZero : permInProof_7 2 = 0 := by decide
theorem permEqOne : permInProof_7 3 = 1 := by decide

theorem arithmeticIdentity_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ((σ * permInProof_7 : Perm (Fin 4)) : Fin 4 → Fin 4)) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [dirEq, dirEq, dirEq, dirEq]
  simp only [Perm.coe_mul, Function.comp_apply, permIdentity_4, permIdentity_8, permEqZero, permEqOne]
  exact max_comm _ _

theorem arithmeticEqSub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Arithmetic.LevelSeven.subringIdentity D (x / y) = D x / x - D y / y := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem sumEqZero_62 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (b : Fin 4) :
    ∑ i, u i * (D (u i) / u i - D (u b) / u b) = 0 := by
  have h1 : ∀ i, u i * (D (u i) / u i - D (u b) / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [aevalElim_16.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, aevalElim_16.eq, map_zero,
    zero_mul, sub_zero]

theorem powLeMax_49 {A B C E e1 e2 e3Impl : Γ} (hA : A ≠ 0) (hC : C ≤ A) (hE : E ≤ A)
    (h : A * e1 ≤ max (C * e2) (E * e3Impl)) :
    A * B * e1 ^ 7 ≤ max (C * B * e2 ^ 7) (E * B * e3Impl ^ 7) := by
  have key : ∀ X e : Γ, X ≤ A → A * e1 ≤ X * e → A * B * e1 ^ 7 ≤ X * B * e ^ 7 := by
    intro X e hX h1
    have hpos : (0 : Γ) < A ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7 : ∀ Y : Γ, Y ^ 7 = Y ^ 6 * Y := fun Y => pow_succ Y 6
    have e1' : A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have e2' : B * (X * e) ^ 7 = X ^ 6 * (X * B * e ^ 7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := e1'
      _ ≤ B * (X * e) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X ^ 6 * (X * B * e ^ 7) := e2'
      _ ≤ A ^ 6 * (X * B * e ^ 7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E e3Impl hE h)

theorem powLeMax_35 {A B C e1 e2 e3Impl : Γ} (hA : A ≤ C) (hB : B ≤ C) (h : e1 ≤ max e2 e3Impl) :
    A * B * e1 ^ 7 ≤ max (A * C * e2 ^ 7) (C * B * e3Impl ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))

theorem maxBound_160 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (a b c d : Fin 4)
    (hcov : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb : u a * (D (u a) / u a - D (u b) / u b) + u c * (D (u c) / u c - D (u b) / u b)
      + u d * (D (u d) / u d - D (u b) / u b) = 0)
    (hPa : u b * (D (u b) / u b - D (u a) / u a) + u c * (D (u c) / u c - D (u a) / u a)
      + u d * (D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp : ∀ x y, pp D w u x y =
      w (u x) * w (u y) * w (D (u x) / u x - D (u y) / u y) ^ 7 / maxCoordinateValuation w u ^ 2 := by
    intro x y
    unfold pp
    rw [arithmeticEqSub D (aevalElim_16.ne x) (aevalElim_16.ne y), map_mul, map_mul, map_pow]
  have hmono : Monotone (fun x : Γ => x / maxCoordinateValuation w u ^ 2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have hm2Impl : ∀ x y : Γ, max (x / maxCoordinateValuation w u ^ 2) (y / maxCoordinateValuation w u ^ 2) = max x y / maxCoordinateValuation w u ^ 2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, hm2Impl, hm2Impl, hm2Impl]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax : ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have hNeInProof : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (aevalElim_16.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set comapIffValuation_3 := D (u c) / u c
  set vandermondeEqProd := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have hplImpl : w (u a) * w (va - vb) ≤ max (w (u c) * w (comapIffValuation_3 - vb)) (w (u d) * w (vandermondeEqProd - vb)) := by
      have e : u a * (va - vb) = -(u c * (comapIffValuation_3 - vb) + u d * (vandermondeEqProd - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := powLeMax_49 (B := w (u b)) (hNeInProof a) (hmax c) (hmax d) hplImpl
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have hplImpl : w (u b) * w (vb - va) ≤ max (w (u c) * w (comapIffValuation_3 - va)) (w (u d) * w (vandermondeEqProd - va)) := by
      have e : u b * (vb - va) = -(u c * (comapIffValuation_3 - va) + u d * (vandermondeEqProd - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := powLeMax_49 (B := w (u a)) (hNeInProof b) (hmax c) (hmax d) hplImpl
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w comapIffValuation_3 va,
      Valuation.map_sub_swap w vandermondeEqProd va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have htriImpl : w (va - vb) ≤ max (w (va - comapIffValuation_3)) (w (comapIffValuation_3 - vb)) := by
      have e : va - vb = (va - comapIffValuation_3) + (comapIffValuation_3 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (powLeMax_35 (hmax a) (hmax b) htriImpl)
  · have htriImpl : w (va - vb) ≤ max (w (va - vandermondeEqProd)) (w (vandermondeEqProd - vb)) := by
      have e : va - vb = (va - vandermondeEqProd) + (vandermondeEqProd - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (powLeMax_35 (hmax a) (hmax b) htriImpl)

theorem iEqJ_28 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (i j : Fin 3)
    (hi : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hj : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u) : i = j := by
  have hsym : ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [arithmeticEqSub D (aevalElim_16.ne b) (aevalElim_16.ne a),
      arithmeticEqSub D (aevalElim_16.ne a) (aevalElim_16.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag : ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (aevalElim_16.ne a)]
    unfold Arithmetic.LevelSeven.subringIdentity
    simp
  have mulOneMonomialIdentityGt := hsym 0 1
  have hAddEqAddComm_3 := hsym 0 2
  have hAddEqAddComm_4 := hsym 0 3
  have hAddEqAddComm_2 := hsym 1 3
  have hAddEqValuation_2 := hsym 2 1
  have f32 := hsym 2 3
  have hInlIdentity_16 := maxBound_160 D u aevalElim_16 w 0 1 2 3 (by decide)
    (by have h := sumEqZero_62 D u aevalElim_16 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sumEqZero_62 D u aevalElim_16 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hIsAlgebraicIdentity_3 := maxBound_160 D u aevalElim_16 w 2 3 0 1 (by decide)
    (by have h := sumEqZero_62 D u aevalElim_16 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sumEqZero_62 D u aevalElim_16 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hIsAlgebraicIdentity_6 := maxBound_160 D u aevalElim_16 w 0 2 1 3 (by decide)
    (by have h := sumEqZero_62 D u aevalElim_16 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sumEqZero_62 D u aevalElim_16 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hFinrankIdentity_10 := maxBound_160 D u aevalElim_16 w 1 3 0 2 (by decide)
    (by have h := sumEqZero_62 D u aevalElim_16 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sumEqZero_62 D u aevalElim_16 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hKeyIdentity_4 := maxBound_160 D u aevalElim_16 w 0 3 1 2 (by decide)
    (by have h := sumEqZero_62 D u aevalElim_16 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sumEqZero_62 D u aevalElim_16 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have k21 := maxBound_160 D u aevalElim_16 w 2 1 0 3 (by decide)
    (by have h := sumEqZero_62 D u aevalElim_16 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sumEqZero_62 D u aevalElim_16 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hk0Impl : max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans hInlIdentity_16 ?_) (le_trans hIsAlgebraicIdentity_3 ?_) <;>
      simp only [mulOneMonomialIdentityGt, hAddEqAddComm_3, hAddEqAddComm_4, hAddEqAddComm_2, hAddEqValuation_2, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hk1Impl : max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans hIsAlgebraicIdentity_6 ?_) (le_trans hFinrankIdentity_10 ?_) <;>
      simp only [mulOneMonomialIdentityGt, hAddEqAddComm_3, hAddEqAddComm_4, hAddEqAddComm_2, hAddEqValuation_2, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hk2Impl : max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans hKeyIdentity_4 ?_) (le_trans k21 ?_) <;>
      simp only [mulOneMonomialIdentityGt, hAddEqAddComm_3, hAddEqAddComm_4, hAddEqAddComm_2, hAddEqValuation_2, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hc4Impl : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases hc4Impl a with rfl | rfl | rfl | rfl <;> rcases hc4Impl b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, mulOneMonomialIdentityGt, hAddEqAddComm_3, hAddEqAddComm_4, hAddEqAddComm_2, hAddEqValuation_2, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have hn0Impl : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
    rw [dirEq, dirEq]
    rfl
  have hn1 : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
    rw [dirEq, dirEq]
    rfl
  have hn2 : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
    rw [dirEq, dirEq]
    rfl
  have hc3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [hn0Impl, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt hk2Impl (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt hk2Impl (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt hk1Impl (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt hk1Impl (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt hk0Impl (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt hk0Impl (max_lt hj hi)) hj) hi)))

theorem primrecSuccIff_58 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem primrecSuccIff_51 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, primrecSuccIff_58 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith

theorem eqOrNeZeroLtIffLt_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) {g h : F} (H : S.finsuppStrictBound g < S.finsuppStrictBound h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [primrecSuccIff_51 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)

theorem powMemUnivImage_3 {F : Type} [Field F] {L : List F} {N : ℕ} {g x : F}
    (hg : g ∈ univImage N L) (hx : x ∈ L) (hx0 : x ≠ 0) (k : ℤ) :
    g * x ^ k ∈ univImage (N + k.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  refine ⟨(e + Pi.single i k : Fin L.length → ℤ), fun j => ?_, ?_⟩
  · have := he j
    have := abs_nonneg k
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
      have := abs_add_le (e j) k
      push_cast; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; push_cast; linarith
  · have h1 : ∀ j, L.get j ^ ((e + Pi.single i k : Fin L.length → ℤ) j) =
        L.get j ^ e j * L.get j ^ ((Pi.single i k : Fin L.length → ℤ) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply]; exact zpow_add₀ hx0 _ _
      · simp [Pi.single_eq_of_ne hj]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

theorem univImageMembership_6 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ univImage N L) : g⁻¹ ∈ univImage N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem gMemUnivImage_6 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {g : F}
    (hg : g ∈ univImage N L) : g ∈ univImage M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩

theorem keyRoot_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem subringIdentityIff_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c * u d * subringIdentity D (u c / u d) ^ 7) < w (u a * u b * subringIdentity D (u a / u b) ^ 7) := by
  have hn : maxCoordinateValuation w u ≠ 0 := by
    have h0 : w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))

theorem arithmeticStrictBound_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT : ∀ a b c d : Fin 4, u a * u b * subringIdentity D (u a / u b) ^ 7 ≠ 0 →
      v (u c * u d * subringIdentity D (u c / u d) ^ 7) < v (u a * u b * subringIdentity D (u a / u b) ^ 7) →
      v' (u c * u d * subringIdentity D (u c / u d) ^ 7) < v' (u a * u b * subringIdentity D (u a / u b) ^ 7))
    (i : Fin 3) (h : Arithmetic.LevelSeven.pairedWronskianRatio D v (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D v u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D v' (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D v' u := by
  obtain ⟨differentiableOnIdentity, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D v u = pp D v u differentiableOnIdentity.1 differentiableOnIdentity.2 := hab
  have key : ∀ c d, pp D v u c d < Arithmetic.LevelSeven.maxWronskianRatio D v u →
      pp D v' u c d < Arithmetic.LevelSeven.maxWronskianRatio D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX : u differentiableOnIdentity.1 * u differentiableOnIdentity.2 * subringIdentity D (u differentiableOnIdentity.1 / u differentiableOnIdentity.2) ^ 7 ≠ 0 := by
      intro h0
      have : pp D v u differentiableOnIdentity.1 differentiableOnIdentity.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((subringIdentityIff_2 D v' u hu _ _ c d).2
      (hT _ _ c d hX ((subringIdentityIff_2 D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ differentiableOnIdentity)
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at h ⊢
  unfold toFunInvFun at h ⊢
  rw [dirEq, dirEq] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))

theorem subringIdentityMembership_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4)
    (hab : subringIdentity D (u a / u b) ≠ 0) (hcd : subringIdentity D (u c / u d) ≠ 0) :
    u a * u b * subringIdentity D (u a / u b) ^ 7 / (u c * u d * subringIdentity D (u c / u d) ^ 7) ∈ univImageUniv D δ q u := by
  have hu' : ∀ a, u a ∈ rangeEqTop D δ u := fun a => by
    simp only [rangeEqTop, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom : ∀ a b, subringIdentity D (u a / u b) ∈ rangeEqTop D δ u := fun a b => by
    simp only [rangeEqTop, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL : ∀ {x : F}, x ∈ rangeEqTop D δ u → x ∈ rangeEqTop D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1 : (1 : F) ∈ univImage 0 (rangeEqTop D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := powMemUnivImage_3 (powMemUnivImage_3 (powMemUnivImage_3
    (powMemUnivImage_3 (powMemUnivImage_3 (powMemUnivImage_3 h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he : u a * u b * subringIdentity D (u a / u b) ^ 7 / (u c * u d * subringIdentity D (u c / u d) ^ 7) =
      1 * u a ^ (1 : ℤ) * u b ^ (1 : ℤ) * subringIdentity D (u a / u b) ^ (7 : ℤ) * u c ^ (-1 : ℤ) *
        u d ^ (-1 : ℤ) * subringIdentity D (u c / u d) ^ (-7 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact gMemUnivImage_6 (by norm_num) hm

theorem subringIdentityStrictBound_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (B : Set F) (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') (a b c d : Fin 4)
    (hX : u a * u b * subringIdentity D (u a / u b) ^ 7 ≠ 0)
    (hlt : (C.S e.1).w e.2 (u c * u d * subringIdentity D (u c / u d) ^ 7) <
      (C.S e.1).w e.2 (u a * u b * subringIdentity D (u a / u b) ^ 7)) :
    (C.S e'.1).w e'.2 (u c * u d * subringIdentity D (u c / u d) ^ 7) <
      (C.S e'.1).w e'.2 (u a * u b * subringIdentity D (u a / u b) ^ 7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a * u b * subringIdentity D (u a / u b) ^ 7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY : u c * u d * subringIdentity D (u c / u d) ^ 7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab : subringIdentity D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd : subringIdentity D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := subringIdentityMembership_4 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have hY0Impl : 0 < v (u c * u d * subringIdentity D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have hHgmem : 0 < v' (u c * u d * subringIdentity D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ hY0Impl, div_le_one₀ hHgmem] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)

theorem arithmeticStrictBound_12 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B : Set F) (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (hdisj : ∀ (w : Valuation F Γ) (i j : Fin 3), Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u →
      Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u → i = j)
    (hZImpl : ∀ x, NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) :
    ∃ i : Fin 3, ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u := by
  have hu := aevalElim_16.ne
  obtain ⟨i, hi⟩ := hZImpl C.root
  have dir : ∀ (x : C.V) (d : (C.S x).Dir) (k : Fin 3),
      Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (toFunInvFun k u) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u →
      Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w d) (toFunInvFun k u) < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) u :=
    fun x d k => arithmeticStrictBound_14 D u hu _ _
      (fun _ _ _ _ _ h => eqOrNeZeroLtIffLt_3 (C.S x) d h) k
  refine ⟨i, fun y => keyRoot_5 C
    (fun x => Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := hZImpl e'.1
  have h2 := arithmeticStrictBound_14 D u hu _ _
    (fun a b c d hX h => subringIdentityStrictBound_11 D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj

theorem primrecSuccIff_38 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem primrecSuccIff_39 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, primrecSuccIff_38 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem eqOrNeZeroLtIffLt_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DualNumberInProof p K F D) (d : S.Dir) {g h : F}
    (H : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [primrecSuccIff_39 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)

theorem arithmeticLevelSeven_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem keyRoot_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)
    (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem dirInProof_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)
    {u : Fin 4 → F} (s : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B) (x : C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  keyRoot_4 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prodIdentity_138 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem xLeY_32 {X N Y : Γ} (hX : primrecSucc X = 0) (hY : primrecSucc Y = 0) (hl : logLeNatAbs X = logLeNatAbs N)
    (hN : N ≤ Y) (hXN : X ≠ 0 → N ≠ 0) : X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | hClosedBallMembership
  · exact zero_le
  have inlInr := hXN hClosedBallMembership
  have hY0Impl : Y ≠ 0 := fun h => inlInr (le_antisymm (h ▸ hN) zero_le)
  have h1 : logLeNatAbs N ≤ logLeNatAbs Y := by
    rcases (primrecSuccIff_38 inlInr hY0Impl).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (primrecSuccIff_38 hClosedBallMembership hY0Impl).2 (.inl c)
  · exact (primrecSuccIff_38 hClosedBallMembership hY0Impl).2 (.inr ⟨c, by rw [hX, hY]⟩)

theorem levelSevenSmall (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) :
    ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.levelSeven x
  have h2 : (C.S x).finsuppStrictBound 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, hq0Impl⟩ := hG.1.1.1 K F D u aevalElim_16 (C.S x).finsuppStrictBound (C.S x).δ0 t h2 (C.S x).subgroupEquivIdentity ht.1
  refine ⟨q0, hq0Impl, fun σ E hE => ?_⟩
  obtain ⟨hR0Impl, hnnInProof, -⟩ := hG.1.2.1 K F D u aevalElim_16 (C.S x).finsuppStrictBound (C.S x).δ0 q0 h2 (C.S x).subgroupEquivIdentity hq0Impl
  obtain ⟨d⟩ := dirInProof_5 C aevalElim_16 hB x
  have hd2Impl : (C.S x).w d 2 < 1 := by
    have := eqOrNeZeroLtIffLt_5 (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u aevalElim_16 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hd2Impl
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, hY0Impl, hNotMemEmpty_2, hIndepIdentity⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have hValuationLeOne : normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      isUnitIffEval ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold normedFieldEqNorm; rw [dif_pos hex']
  set c := hex'.choose with hCEqAdd
  have hc : c.1 0 = σ 0 ∧ GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
    funext i; simp
  have hagImpl := hG.1.2.2.2.2.1 K F D (u ∘ σ) (arithmeticLevelSeven_7 aevalElim_16 σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ hq0Impl (C.frob x) d (σ⁻¹ * c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [hnnInProof σ] at hagImpl
  have hX : isUnitIffEval (C.S x).finsuppStrictBound (u ∘ σ) c.2 ≤ Y := by
    have e1 : isUnitIffEval (C.S x).finsuppStrictBound (u ∘ σ) c.2 = isUnitIffEval (C.S x).finsuppStrictBound (u ∘ c.1) c.2 := by
      rw [prodIdentity_138, prodIdentity_138, hc.1]
    rw [e1]
    refine xLeY_32 (N := normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ hY0Impl ?_ hNotMemEmpty_2 ?_
    · unfold isUnitIffEval; rw [← map_pow]; exact (C.S x).hPrimrecSuccEqZero _
    · rw [hValuationLeOne]; unfold isUnitIffEval; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [hValuationLeOne]; unfold isUnitIffEval; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt : (C.S x).finsuppStrictBound 2 ^ 49 * dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u <
      dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 hR0Impl) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hEImpl : (C.S x).finsuppStrictBound E ≤ (C.S x).finsuppStrictBound (E - c.2) ∨ (C.S x).finsuppStrictBound E ≤ (C.S x).finsuppStrictBound c.2 := by
    have := (C.S x).finsuppStrictBound.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [prodIdentity_138] at hagImpl hX ⊢
  rcases hEImpl with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) hagImpl) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) hIndepIdentity

theorem nDivisibility_7 {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (n : ℤ) (a : ι) (h : ∀ d, d ≠ a → n ∣ f d) : n ∣ f a := by
  have hsub : Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have hrestImpl : n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0 : n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left hrestImpl).mp h0

theorem nDvdPrimrecSucc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (B : Set F) (T : (F → F) → (F → F) → Set F) (C : ValuationEvalCondition D B T) (g : F)
    (hg : ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n : ℤ) (polynomialMvPolynomial_6 : (Σ x, (C.S x).Dir) → Prop)
    (edgeInProof_6 : ∀ e e', C.Edge e e' → e.2 ∉ C.evalInProof_2 e.1 → polynomialMvPolynomial_6 e → ∀ d, d ≠ e'.2 → polynomialMvPolynomial_6 ⟨e'.1, d⟩)
    (coreInProof_95 : ∀ e, (¬ ∃ e', C.Edge e e') → polynomialMvPolynomial_6 e → n ∣ primrecSucc ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.evalInProof_2 e.1 → polynomialMvPolynomial_6 e → n ∣ primrecSucc ((C.S e.1).w e.2 g) := by
  suffices H : ∀ m, ∀ e : (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.evalInProof_2 e.1 → polynomialMvPolynomial_6 e →
      n ∣ primrecSucc ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE : ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨hexc, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, subgroupZMod_3⟩ := C.edge e e' hee'
    have h1 := (subgroupZMod_3 g (hg e.1 e.2)).1
    have hd : n ∣ primrecSucc ((C.S e'.1).w e'.2 g) := by
      refine nDivisibility_7 (fun d => primrecSucc ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (edgeInProof_6 e e' hee' he hP d hd)
      show d ∉ C.evalInProof_2 e'.1
      rw [hexc, Set.mem_singleton_iff]
      exact hd
    have h2 : primrecSucc ((C.S e.1).w e.2 g) = -primrecSucc ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact coreInProof_95 e hE hP

def AlgebraMapCondition_29 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < maxCoordinateValuation w u ∧
    ∀ c : K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1

namespace existsArithmeticLevelSeven

theorem primrecSuccIff_24 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem primrecSuccIff_68 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, primrecSuccIff_24 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem univImageMembership_5 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F}
    (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem arithmeticMembership_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  unfold Arithmetic.LevelSeven.rangeEqTop
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem memAppendLeftMem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) : u a / u b ∈ univImageUniv D δ q u :=
  univImageMembership_5 (by norm_num) (List.mem_append_left _ (arithmeticMembership_7 D δ u a))
    (List.mem_append_left _ (arithmeticMembership_7 D δ u b)) (hu b)

theorem eqOrNeZeroLtIffLt_4 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) {g h : F} (H : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [primrecSuccIff_68 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)

theorem notLtAbsurdLe_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.finsuppStrictBound g ≤ S.finsuppStrictBound h :=
  not_lt.1 fun c => absurd H (not_le.2 (eqOrNeZeroLtIffLt_4 S d c))

theorem keyRoot {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem arithmeticLevelSeven_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (s : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valueEqZero_1151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (h : D (b / a) = 0) : D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp

theorem arithmeticLevelSeven_31 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (hl : SubmoduleCondition D w δ q u) (σ : Perm (Fin 4))
    (hz : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < smallerPairValuationRatio w (u ∘ σ) ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) ∧
      (¬ CondSuccCondition D w (u ∘ σ) → smallerPairValuationRatio w (u ∘ σ) < 1) := by
  have hsvImpl := arithmeticLevelSeven_18 aevalElim_16 σ
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [dirEq]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [dirEq] using h
  have hS := hG.1.2.1 K F D u aevalElim_16 w δ q hw hap hq
  have hlowImpl : Arithmetic.LevelSeven.SubmoduleCondition D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ * σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) hsvImpl w δ q hw hap hq hlowImpl (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩

theorem algebraMapLtOne_8 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w : Valuation F Γ)
    (hN : ¬ CondSuccCondition D w v → smallerPairValuationRatio w v < 1) (h0 : w (v 0) = maxCoordinateValuation w v) (h1 : w (v 1) = maxCoordinateValuation w v) :
    ∃ c : K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1 : v 1 ≠ 0 := aevalElim_16.ne 1
  have hA : maxCoordinateValuation w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key : w (v 0 + v 1) < w (v 1) := by
    by_cases hn : CondSuccCondition D w v
    · exact hn.2.1
    have hs := hN hn
    have hM : max (w (v 2)) (w (v 3)) < maxCoordinateValuation w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1 : Γ))
      have : smallerPairValuationRatio w v = 1 := by
        unfold smallerPairValuationRatio
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum : v 0 + v 1 = -(v 2 + v 3) := by
      have := aevalElim_16.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key

theorem aEqOne_9 {a : Γ} (ha : a ≠ 0) (hl : logLeNatAbs a = 0) (ho : primrecSucc a = 0) :
    a = 1 := by
  have h1 : (1 : Γ) ≠ 0 := one_ne_zero
  have l1 : logLeNatAbs (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [logLeNatAbs] <;> rfl
  have oneMemPow : primrecSucc (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [primrecSucc] <;> rfl
  apply le_antisymm
  · rw [primrecSuccIff_24 ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, oneMemPow]⟩
  · rw [primrecSuccIff_24 h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, oneMemPow]⟩

theorem valuationNeZeroIffEq_4 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hh : h ≠ 0) (he : S.finsuppStrictBound g = S.finsuppStrictBound h)
    (hc : ∃ c : K, S.finsuppStrictBound (g / h - algebraMap K F c) < 1) (d : S.Dir) : S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr : S.finsuppStrictBound (g / h) = 1 := by rw [Valuation.map_div, he, div_self listHeightLog]
  have hc1 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
    have e : algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd : S.w d (algebraMap K F c) = 1 := by
    have hNeInProof : algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.finsuppStrictBound, hc1]; exact one_ne_zero
    refine aEqOne_9 ((Valuation.ne_zero_iff _).2 hNeInProof) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [logLeNatAbs] <;> rfl
  have hsdImpl : S.w d (g / h - algebraMap K F c) < 1 := by
    have := eqOrNeZeroLtIffLt_4 S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd : S.w d (g / h) = 1 := by
    have e : g / h = (g / h - algebraMap K F c) + algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact hsdImpl), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd

theorem ltOrEqElimLe_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.finsuppStrictBound g = S.finsuppStrictBound h → ∃ c : K, S.finsuppStrictBound (g / h - algebraMap K F c) < 1)
    (H : S.finsuppStrictBound g ≤ S.finsuppStrictBound h) (d : S.Dir) : S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (eqOrNeZeroLtIffLt_4 S d l).le)
    (fun e => (valuationNeZeroIffEq_4 S hh e (hc e) d).le)

theorem ltOrEqElimLe {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.finsuppStrictBound g = S.finsuppStrictBound h → ∃ c : K, S.finsuppStrictBound (g / h - algebraMap K F c) < 1)
    (H : S.finsuppStrictBound h ≤ S.finsuppStrictBound g) (d : S.Dir) : S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (eqOrNeZeroLtIffLt_4 S d l).le)
    (fun e => (valuationNeZeroIffEq_4 S hh e.symm (hc e.symm) d).ge)

theorem lenEdgeLe {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {B : Set F}
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (i j : Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he : C.Edge e e') (H : (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := memAppendLeftMem D ((C.S e.1).δ e.2) (C.q e.1 e.2) u aevalElim_16.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0 : ∀ (v : Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (aevalElim_16.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H

theorem leTotalRootLe (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B : Set F) (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (a b : Fin 4)
    (hc : ∀ x, (C.S x).finsuppStrictBound (u a) = (C.S x).finsuppStrictBound (u b) →
      ∃ c : K, (C.S x).finsuppStrictBound (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb : u b ≠ 0 := aevalElim_16.ne b
  have ha : u a ≠ 0 := aevalElim_16.ne a
  rcases le_total ((C.S C.root).finsuppStrictBound (u a)) ((C.S C.root).finsuppStrictBound (u b)) with h0 | h0
  · left
    have hP : ∀ x, (C.S x).finsuppStrictBound (u a) ≤ (C.S x).finsuppStrictBound (u b) := fun y =>
      keyRoot C (fun x => (C.S x).finsuppStrictBound (u a) ≤ (C.S x).finsuppStrictBound (u b))
        (fun e e' he hx => notLtAbsurdLe_2 (C.S e'.1) e'.2
          (lenEdgeLe u aevalElim_16 C a b e e' he
            (ltOrEqElimLe_2 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => ltOrEqElimLe_2 (C.S x) hb (hc x) (hP x) d
  · right
    have hP : ∀ x, (C.S x).finsuppStrictBound (u b) ≤ (C.S x).finsuppStrictBound (u a) := fun y =>
      keyRoot C (fun x => (C.S x).finsuppStrictBound (u b) ≤ (C.S x).finsuppStrictBound (u a))
        (fun e e' he hx => notLtAbsurdLe_2 (C.S e'.1) e'.2
          (lenEdgeLe u aevalElim_16 C b a e e' he
            (ltOrEqElimLe (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => ltOrEqElimLe (C.S x) hb (hc x) (hP x) d

theorem addEqZero_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D v)
    (h01Impl : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    D (v i / (v 0 + v 1)) = 0 := by
  have h1 : v 1 ≠ 0 := aevalElim_16.ne 1
  have hA0Impl : v 0 + v 1 ≠ 0 := aevalElim_16.off 0 1 (by decide)
  have hA : D ((v 0 + v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, h01Impl, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0 + v 1)) = 0 := valueEqZero_1151 D hA
  rcases hi with rfl | rfl
  · have e : v 0 / (v 0 + v 1) = v 0 / v 1 * (v 1 / (v 0 + v 1)) := by field_simp
    rw [e, Derivation.leibniz, h01Impl, hA']
    simp
  · exact hA'

theorem subringIdentityIdentity_125 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D v)
    (h01Impl : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (v 0 + v 1) * subringIdentity D (v i / v 3) = -(v 2 * subringIdentity D (v 2 / v 3)) ∧
      (v 0 + v 1) * subringIdentity D (v i / v 2) = v 3 * subringIdentity D (v 2 / v 3) := by
  have hNeInProof := aevalElim_16.ne
  have hA0Impl : v 0 + v 1 ≠ 0 := aevalElim_16.off 0 1 (by decide)
  have hviImpl : v i ≠ 0 := hNeInProof i
  have h2 : v 2 ≠ 0 := hNeInProof 2
  have h3 : v 3 ≠ 0 := hNeInProof 3
  have hc := addEqZero_29 D v aevalElim_16 h01Impl i hi
  have hsum : v 0 + v 1 = -(v 2 + v 3) := by
    have := aevalElim_16.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD : ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0 + v 1) * D ((v 0 + v 1) / v j) := by
    intro j hj
    have e : v i / v j = v i / (v 0 + v 1) * ((v 0 + v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have frameInProof_9 : D ((v 0 + v 1) / v 3) = -D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hD2Impl : D ((v 0 + v 1) / v 2) = (v 3 / v 2) ^ 2 * D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold subringIdentity
  constructor
  · rw [hD 3 h3, frameInProof_9]
    field_simp
  · rw [hD 2 h2, hD2Impl]
    field_simp

theorem powBoundInProof_1715 {s X Y Z O P A N : Γ} (hA : A ≠ 0) (hkeyImpl : A * O = Z * P)
    (hs1 : s ≤ 1) (hs : s * X ≤ A) (hZImpl : Z ≤ A) :
    s ^ 2 * (X * Y * O ^ 7 / N ^ 2) ≤ Y * Z * P ^ 7 / N ^ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7 : A ^ 7 ≠ 0 := pow_ne_zero 7 hA
  have hPowEqPowLtOne_3 : A ^ 7 * O ^ 7 = Z ^ 7 * P ^ 7 := by rw [← mul_pow, ← mul_pow, hkeyImpl]
  have hKeyIdentity_5 : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have hPowEqPowSucc_2 : A ^ 7 = A * A ^ 6 := pow_succ' A 6
  have e1 : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by
    calc s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s ^ 2 * X * Y * (A ^ 7 * O ^ 7) := by ac_rfl
      _ = s ^ 2 * X * Y * (Z ^ 7 * P ^ 7) := by rw [hPowEqPowLtOne_3]
      _ = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by rw [hKeyIdentity_5, sq]; ac_rfl
  have hle : s * (s * X) * Z ^ 6 ≤ A ^ 7 := by
    rw [hPowEqPowSucc_2]
    calc s * (s * X) * Z ^ 6 ≤ 1 * A * A ^ 6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' hZImpl 6)
      _ = A * A ^ 6 := by rw [one_mul]
  have H : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 ≤ Y * Z * P ^ 7 * A ^ 7 := by
    rw [e1, mul_comm (Y * Z * P ^ 7)]
    exact mul_le_mul_left hle _
  calc s ^ 2 * (X * Y * O ^ 7) = s ^ 2 * (X * Y * O ^ 7) * A ^ 7 * (A ^ 7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y * Z * P ^ 7 * A ^ 7 * (A ^ 7)⁻¹ := mul_le_mul_left H _
    _ = Y * Z * P ^ 7 := mul_inv_cancel_right₀ h7 _

theorem powBoundInProof_1568 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w : Valuation F Γ) (h01Impl : D (v 0 / v 1) = 0)
    (h3 : w (v 3) ≤ w (v 0 + v 1)) (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    smallerPairValuationRatio w v ^ 2 * pp D w v i j ≤ pp D w v 2 3 := by
  have hNeInProof := aevalElim_16.ne
  have hA0Impl : v 0 + v 1 ≠ 0 := aevalElim_16.off 0 1 (by decide)
  have hwA : w (v 0 + v 1) ≠ 0 := (map_ne_zero w).2 hA0Impl
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := aevalElim_16.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2 : w (v 2) ≤ w (v 0 + v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA : ∀ k, w (v k) ≤ maxCoordinateValuation w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (hNeInProof 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have hscImpl : smallerPairValuationRatio w v ≤ 1 ∧ smallerPairValuationRatio w v * w (v i) ≤ w (v 0 + v 1) := by
    unfold smallerPairValuationRatio
    have hm1 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ maxCoordinateValuation w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have hmAImpl : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0 + v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ hLtOfLtOfLeDistinct_2]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (maxCoordinateValuation w v * (maxCoordinateValuation w v)⁻¹) := by
            rw [mul_comm (maxCoordinateValuation w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0 + v 1) := by rw [mul_inv_cancel₀ hLtOfLtOfLeDistinct_2, mul_one]; exact hmAImpl
  obtain ⟨k3, k2Impl⟩ := subringIdentityIdentity_125 D v aevalElim_16 h01Impl i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact powBoundInProof_1715 hwA (by rw [← map_mul, ← map_mul, k2Impl]) hscImpl.1 hscImpl.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact powBoundInProof_1715 hwA (by rw [← map_mul, ← map_mul, k3, Valuation.map_neg])
      hscImpl.1 hscImpl.2 h2

theorem arithmeticIdentity_58 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    Arithmetic.LevelSeven.pp D w v j i = Arithmetic.LevelSeven.pp D w v i j := by
  unfold Arithmetic.LevelSeven.pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom : Arithmetic.LevelSeven.subringIdentity D ((v i / v j)⁻¹) = - Arithmetic.LevelSeven.subringIdentity D (v i / v j) := by
    unfold Arithmetic.LevelSeven.subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg : v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]

theorem arithmeticEqZero_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (h : D (v i / v j) = 0) : Arithmetic.LevelSeven.pp D w v i j = 0 := by
  unfold Arithmetic.LevelSeven.pp Arithmetic.LevelSeven.subringIdentity
  simp [h]

theorem addStrictBound_27 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w : Valuation F Γ) (h01Impl : D (v 0 / v 1) = 0)
    (hPowIdentity_9 : w (v 3) ≤ w (v 0 + v 1) → ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      smallerPairValuationRatio w v ^ 2 * pp D w v i j ≤ pp D w v 2 3)
    (hz : Arithmetic.LevelSeven.pairedWronskianRatio D w v < smallerPairValuationRatio w v ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w v) :
    w (v 0 + v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hscImpl : smallerPairValuationRatio w v ^ 2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold smallerPairValuationRatio
    have hpos : 0 < maxCoordinateValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (aevalElim_16.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23 : Arithmetic.LevelSeven.pp D w v 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_right _ _
  have hZImpl : ∀ i j : Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      Arithmetic.LevelSeven.pp D w v i j = 0 := by
    intro i j hij
    apply arithmeticEqZero_6
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (aevalElim_16.ne _)]; exact D.map_one_eq_zero
    · exact h01Impl
    · exact valueEqZero_1151 D h01Impl
  have hC : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      smallerPairValuationRatio w v ^ 2 * Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (hPowIdentity_9 h i j hi hj) h23
    · rw [arithmeticIdentity_58 D w v j i]
      exact le_trans (hPowIdentity_9 h j i hj hi) h23
  have hT : ∀ i j : Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      smallerPairValuationRatio w v ^ 2 * Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le hscImpl) h23
    · rw [arithmeticIdentity_58 D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le hscImpl) h23
  have key : ∀ i j : Fin 4, smallerPairValuationRatio w v ^ 2 * Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [hZImpl _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
  have hle : smallerPairValuationRatio w v ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w v ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)

theorem valueEqZero_1268 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : D x = 0) (hy : D y = 0) : D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp

theorem offInjective (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4))
    (h1 : D (u (σ 0) / u (σ 1)) = 0) (h2 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0) : False := by
  have hNeInProof : ∀ k, u (σ k) ≠ 0 := fun k => aevalElim_16.ne _
  have hoff : u (σ 0) + u (σ 1) ≠ 0 := aevalElim_16.off _ _ (σ.injective.ne (by decide))
  have hn1 : u (σ 1) ≠ 0 := hNeInProof 1
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans aevalElim_16.eq
    simpa [Fin.sum_univ_four] using this
  have c1 : D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (hNeInProof 1)]; exact D.map_one_eq_zero
  have e3Impl : u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0) + u (σ 1))) * (u (σ 0) / u (σ 1) + 1) := by
    field_simp
  have c3Impl : D (u (σ 3) / u (σ 1)) = 0 := by
    rw [e3Impl, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2 : u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1) + 1 + u (σ 3) / u (σ 1)) := by
    have h : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2 : D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, c3Impl, D.map_one_eq_zero]; simp
  have call : ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, c3Impl]
  have hallImpl : ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := aevalElim_16.atTopAlgebraMap
  apply hij
  rw [← div_div_div_cancel_right₀ (hNeInProof 1) (u i) (u j)]
  exact valueEqZero_1268 D (hallImpl i) (hallImpl j)

end existsArithmeticLevelSeven

theorem existsArithmeticLevelSeven (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u) :
    ∃ x, AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ := by
  by_contra hno
  have hValuationEqNotLt : ∀ x, ¬ AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ := fun x hx => hno ⟨x, hx⟩
  have hsvImpl := Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.arithmeticLevelSeven_18 aevalElim_16 σ
  have hT : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) <
        smallerPairValuationRatio (C.S x).finsuppStrictBound (u ∘ σ) ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) ∧
      (¬ CondSuccCondition D (C.S x).finsuppStrictBound (u ∘ σ) → smallerPairValuationRatio (C.S x).finsuppStrictBound (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := hlowImpl x
    exact Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.arithmeticLevelSeven_31 hG K F D u aevalElim_16 (C.S x).finsuppStrictBound
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).subgroupEquivIdentity hq hl σ (hz x)
  have hc : ∀ x, (C.S x).finsuppStrictBound (u (σ 0)) = (C.S x).finsuppStrictBound (u (σ 1)) →
      ∃ c : K, (C.S x).finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop : (C.S x).finsuppStrictBound (u (σ 0)) = maxCoordinateValuation (C.S x).finsuppStrictBound u
    · exact Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.algebraMapLtOne_8 K F D (u ∘ σ) hsvImpl (C.S x).finsuppStrictBound
        (hT x).2 (by rw [unfoldLeAntisymmEq_19]; exact htop) (by rw [unfoldLeAntisymmEq_19]; exact he ▸ htop)
    · by_contra hNeInProof
      push_neg at hNeInProof
      refine hValuationEqNotLt x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (hNeInProof c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).finsuppStrictBound (u i)) (Finset.mem_univ _)
  have hsub : ∀ i j : Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have h01Impl : D (u (σ 0) / u (σ 1)) = 0 := by
    rcases Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.leTotalRootLe K F D u aevalElim_16 B C (σ 0) (σ 1) hc
      with h | h
    · exact Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.valueEqZero_1151 D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt : ∀ x, (C.S x).finsuppStrictBound (u (σ 0) + u (σ 1)) < (C.S x).finsuppStrictBound (u (σ 3)) := fun x =>
    Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.addStrictBound_27 K F D (u ∘ σ) hsvImpl (C.S x).finsuppStrictBound h01Impl
      (fun h3 i j hi hj =>
        Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.powBoundInProof_1568 K F D (u ∘ σ) hsvImpl (C.S x).finsuppStrictBound h01Impl
          h3 i j hi hj) (hT x).1
  have h3 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.eqOrNeZeroLtIffLt_4 (C.S x) d (hlt x))
  exact Arithmetic.LevelSeven.arithmeticLevelSeven_6.existsArithmeticLevelSeven.offInjective K F D u aevalElim_16 σ h01Impl h3

theorem addIdentity_702 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : AlgebraMapCondition_29 K w u σ) :
    w (u (σ 2)) = maxCoordinateValuation w u ∧ w (u (σ 3)) = maxCoordinateValuation w u ∧ w (u (σ 0) + u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨h01Impl, h0ltImpl, hnc⟩ := hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := aevalElim_16.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : maxCoordinateValuation w u = w (u j) := hj
  have hOneNeZeroIdentity_2 : w (u (σ 1)) < maxCoordinateValuation w u := h01Impl ▸ h0ltImpl
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hByIdentity_682 : ¬ (w (u (σ 2)) < maxCoordinateValuation w u ∧ w (u (σ 3)) < maxCoordinateValuation w u) := by
    rintro ⟨h2, h3⟩
    have hallImpl : ∀ i, w (u (σ i)) < maxCoordinateValuation w u := by
      intro i; fin_cases i
      · exact h0ltImpl
      · exact hOneNeZeroIdentity_2
      · exact h2
      · exact h3
    have := hallImpl (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2 : w (u (σ 2)) = maxCoordinateValuation w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => hByIdentity_682 ⟨h2, ?_⟩)
    have e : u (σ 3) = -(u (σ 0) + u (σ 1) + u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h0ltImpl hOneNeZeroIdentity_2) h2
  have h3 : w (u (σ 3)) = maxCoordinateValuation w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => hByIdentity_682 ⟨?_, h3⟩)
    have e : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h0ltImpl hOneNeZeroIdentity_2) h3
  have hne1 : u (σ 1) ≠ 0 := aevalElim_16.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl h01Impl.ge)
  · have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← h01Impl]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aevalElim_16.ne (σ 0))))).2 hlt

theorem algebraMapIdentity_476 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : AlgebraMapCondition_29 K w u σ) (isNonarchimedeanFactorial : K)
    (hka : w ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3))) = 1 ∧
      ∀ a : K, ¬ w (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := addIdentity_702 D u aevalElim_16 w σ hx
  obtain ⟨h01Impl, h0ltImpl, hnc⟩ := hx
  have hu0 : u (σ 0) ≠ 0 := aevalElim_16.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := aevalElim_16.ne (σ 1)
  have hw0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hAddLeArithmetic : u (σ 0) + u (σ 1) ≠ 0 := aevalElim_16.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hh1Impl : w ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0 : algebraMap K F isNonarchimedeanFactorial * u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at hh1Impl; exact zero_ne_one hh1Impl
  have hwc : w (u (σ 0) + u (σ 1)) = w (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) := by
    rw [map_div₀] at hh1Impl; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 hh1Impl
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, aevalCoeff_6⟩ : ∃ r, r = u (σ 0) / (u (σ 0) + u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr : w r = 1 := by rw [aevalCoeff_6, map_div₀, hbe, div_self hw0]
  have hg : u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) =
      r * ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3))) := by
    rw [aevalCoeff_6]; field_simp
  have hra : w (r - A) < 1 := by
    have e : r - A = (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - A) +
        -(r * ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1 : w (1 - r) = 1 := by
    have e : 1 - r = u (σ 1) / (u (σ 0) + u (σ 1)) := by rw [aevalCoeff_6]; field_simp; ring
    rw [e, map_div₀, ← h01Impl, hbe, div_self hw0]
  have hwA : w A = 1 := by
    have hsub : w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have hAddEqAddMem : w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, hwA,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e : 1 - r = (1 - A) - (r - A) := by ring
    have : w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1 : 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hAddEqAddMem; exact zero_ne_one hAddEqAddMem
  have hFinrankIdentity_2 : 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e : u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r) * (1 - A)) := by
    have valuationEqOne_5 : u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 hFinrankIdentity_2, aevalCoeff_6]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, valuationEqOne_5]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, hAddEqAddMem, mul_one, div_one]
  exact hra

namespace lcmBound

theorem multiplicativeIff {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aEqB_8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a = logLeNatAbs b) (h' : primrecSucc a = primrecSucc b) : a = b :=
  le_antisymm ((multiplicativeIff ha hb).2 (.inr ⟨h, h'.ge⟩)) ((multiplicativeIff hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem primrecSuccIff {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  rw [← not_le, multiplicativeIff hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem valueEqZero_15 : logLeNatAbs 1 = 0 := by have := mulBoundInProof_5 one_ne_zero one_ne_zero; simp at this; exact this
theorem normRightCongrRight : primrecSucc 1 = 0 := by have := primrecSuccIdentity one_ne_zero one_ne_zero; simp at this; exact this

theorem mMemUnivImage {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) :
    a ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem getMemUnivImage {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem levelSevenMembership {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (u : Fin 4 → F) (i : Fin 4) : u i ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem unfoldMemAppendLeftMem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) (δ q : F → F) : u i / u j ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  exact getMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D δ u i))
    (List.mem_append_left _ (levelSevenMembership D δ u j)) (hu j)

theorem eqOrNeZeroLtIffLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {p : ℕ}
    (S : DualNumberInProof p K F D) (d : S.Dir) {g h : F} (H : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [primrecSuccIff (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)

theorem lLeSubring {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (topIdentity : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ primrecSucc ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.evalInProof_2 x → P ⟨x, d⟩ → k ∣ primrecSucc ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (topIdentity _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : primrecSucc ((C.S y).w d' g) = -primrecSucc ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => primrecSucc ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.evalInProof_2 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

theorem algebraMapLtOne_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (h : F) (h0 : h ≠ 0) (hd : ∀ d, primrecSucc (S.w d h) = 0) :
    ∃ isNonarchimedeanFactorial : K, S.finsuppStrictBound (h / algebraMap K F isNonarchimedeanFactorial - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0 : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw : S.finsuppStrictBound (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle : ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn : S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have subgroupZMod_3 : primrecSucc (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c * algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, primrecSuccIdentity hn hn1, S.const] at this
      simpa using this
    have hlg : logLeNatAbs (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, valueEqZero_15]
    exact le_of_eq (aEqB_8 hn one_ne_zero (by rw [hlg, valueEqZero_15]) (by rw [subgroupZMod_3, normRightCongrRight]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.finsuppStrictBound (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (show S.finsuppStrictBound (algebraMap K F c' - h / algebraMap K F c) <
      S.finsuppStrictBound (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have hValueNonneg_36 : algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c * c', ?_⟩
  have e : h / algebraMap K F (c * c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'

def BelowInProof {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (x : C.V) (d : (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩

theorem arithmeticLevelSeven_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨π.symm i, π.symm j, by simpa using h⟩

theorem arithmeticIdentity_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [dirEq]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h


theorem primrecSuccEqZero_107 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (B : Set F) (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ) (d : (C.S x).Dir) :
    primrecSucc ((C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3)) ^ 7 * ((u (σ 0) + u (σ 1)) / u (σ 3)) ^ 2)) = 0 := by
  have hS : EquivPermCondition_2 := hG.1.2.1
  have hZImpl : ForAllDataNonnegativeCondition := hG.2.2.2.2.1
  obtain ⟨q0, rEqZero, hl⟩ := hlowImpl x
  obtain ⟨t, hb, -⟩ := C.levelSeven x
  have hSmallIdentity_8 := (hS K F D u aevalElim_16 (C.S x).finsuppStrictBound (C.S x).δ0 q0 (C.S x).small (C.S x).subgroupEquivIdentity rEqZero).2.1
  have hw2Impl : ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := eqOrNeZeroLtIffLt (C.S x) d' (show (C.S x).finsuppStrictBound 2 < (C.S x).finsuppStrictBound 1 by simpa using (C.S x).small)
    simpa using this
  have finrankLog_3 : SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [hSmallIdentity_8 σ]
    exact hl (σ * π) E hE
  have hnn : Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) := by
    rw [arithmeticIdentity_29]; exact hz x
  have hFlatEqBy : Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold valuationIdentity_5 at h1 ⊢
    rw [(hS K F D u aevalElim_16 ((C.S x).w d') ((C.S x).δ d') (C.q x d') (hw2Impl d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := hZImpl K F D (u ∘ σ) (arithmeticLevelSeven_20 aevalElim_16 σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ rEqZero
    (C.frob x) finrankLog_3 hnn
  exact H.2 hFlatEqBy hx.1 (by rw [unfoldLeAntisymmEq_19]; exact hx.2.1) hx.2.2 d

namespace primrecSuccEqZero_81

theorem valueEqZero_106 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ᶠ i, f i ≤ 0) (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

theorem keyRoot_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem yNePrimrecSucc_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)
    (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d'⟩) = logLeNatAbs (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨x, d'⟩)) → ∀ d', primrecSucc (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      logLeNatAbs (val e') = logLeNatAbs (val e) - l * primrecSucc (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e)) {e0} (n0 : val e0 ≠ 0) (b0Impl : b (logLeNatAbs (val e0))) :
    ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (logLeNatAbs (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then logLeNatAbs (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → m x = logLeNatAbs (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, b1Impl⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, b0Impl⟩
  rw [hm x0 d0 n1 b1Impl] at hx
  set M := logLeNatAbs (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M ∧ primrecSucc (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ b1Impl)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (primrecSucc (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < logLeNatAbs (val e') := by rw [el, (p d').2, c]; nlinarith
      have bbImpl := hb _ _ b1Impl lt.le
      exact absurd (hm e'.1 e'.2 n' bbImpl ▸ hx e'.1 ⟨e'.2, n', bbImpl⟩) (not_le.2 lt)
    · exact h
  have all := keyRoot_3 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show primrecSucc (val e) = 0 from o, show logLeNatAbs (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have starIdentitySubEqAddNeg := (top _ (all x0) d0).2.2
  exact ⟨_, n1, starIdentitySubEqAddNeg, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; aEqB_8 n n1 c (o.trans starIdentitySubEqAddNeg.symm)⟩

theorem dirInProof_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) {u : Fin 4 → F} (s : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  keyRoot_3 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem mulBoundInvNeZeroEq {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  have h := mulBoundInProof_5 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valueEqZero_15] at h; linarith

theorem primrecSuccIdentity_173 {a : Γ} (ha : a ≠ 0) : primrecSucc a⁻¹ = -primrecSucc a := by
  have h := primrecSuccIdentity ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, normRightCongrRight] at h; omega

theorem powEqMul_58 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem primrecSuccIdentity_156 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valueNeZero_525 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) :
    smallerPairValuationRatio w a ≠ 0 := by
  have h : ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA : maxCoordinateValuation w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold smallerPairValuationRatio
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem subringIdentityMembership_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) : subringIdentity D (u i / u j) ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  refine mMemUnivImage (by norm_num) (List.mem_append_left _ ?_)
  unfold Arithmetic.LevelSeven.rangeEqTop
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

def MonicCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (a : Fin 4 → F) (i j : Fin 4) : Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l : Fin 4, w (a k * a l * subringIdentity D (a k / a l) ^ 7) ≤ w (a i * a j * subringIdentity D (a i / a j) ^ 7)

theorem arithmeticEqSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (i j : Fin 4) (h : MonicCondition D w a i j) :
    Arithmetic.LevelSeven.maxWronskianRatio D w a = smallerPairValuationRatio w a * w (subringIdentity D (a i / a j)) ^ 7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx : w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have h01Impl : max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : maxCoordinateValuation w a = max (w (a i)) (w (a j)) := by
    unfold maxCoordinateValuation
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (max_le ?_ ?_)
    · fin_cases k
      · exact le_trans h0 (le_max_left _ _)
      · exact le_trans h1 (le_max_left _ _)
      · exact le_trans h2 (le_max_right _ _)
      · exact le_trans h3 (le_max_right _ _)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  have hm : max (w (a i)) (w (a j)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w a = pp D w a i j := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (maxCoordinateValuation w a ^ 2)⁻¹
  rw [hep]
  unfold pp smallerPairValuationRatio
  rw [h01Impl, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl

def getInProof {F : Type} [Field F] (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t ^ e t}

theorem aMemGet {F : Type} [Field F] {L : List F} {a : F} (ha : a ∈ L)
    (h0 : a ≠ 0) : a ∈ getInProof 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem mulMemGet {F : Type} [Field F] {L : List F} {N M : ℕ} {g h : F}
    (hg : g ∈ getInProof N L) (hh : h ∈ getInProof M L) :
    g * h ∈ getInProof (N + M) L := by
  obtain ⟨e, he, constantZeroNumberField, rfl⟩ := hg
  obtain ⟨f, hf, hsfImpl, rfl⟩ := hh
  refine ⟨fun t => e t + f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h : e t = 0
    · exact hsfImpl t (by simpa [h] using ht)
    · exact constantZeroNumberField t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha : L.get t = 0
    · have h1 : e t = 0 := by by_contra h; exact constantZeroNumberField t h ha
      have h2 : f t = 0 := by by_contra h; exact hsfImpl t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm

theorem getMembership {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ getInProof N L) : g⁻¹ ∈ getInProof N L := by
  obtain ⟨e, he, constantZeroNumberField, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => constantZeroNumberField t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]

theorem powMemGet {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ getInProof N L) (n : ℕ) :
    g ^ n ∈ getInProof (n * N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemGet ih hg

theorem gMemUnivImage_3 {F : Type} [Field F] {L : List F} {N M : ℕ} {g : F}
    (hg : g ∈ getInProof N L) (hNM : N ≤ M) : g ∈ univImage M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩

theorem subringIdentityMembership_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (δ q : F → F) (i j k l : Fin 4)
    (hij : subringIdentity D (u i / u j) ≠ 0) (existsDenCast : subringIdentity D (u k / u l) ≠ 0) :
    u k * u l * subringIdentity D (u k / u l) ^ 7 / (u i * u j * subringIdentity D (u i / u j) ^ 7) ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  have mu : ∀ m, u m ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => gamEquiv D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (levelSevenMembership D δ u m)
  have finsuppAntidiagIffDegree : ∀ m n, subringIdentity D (u m / u n) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => gamEquiv D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold Arithmetic.LevelSeven.rangeEqTop
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine gMemUnivImage_3 (mulMemGet
    (mulMemGet (mulMemGet
      (aMemGet (mu k) (hu k)) (aMemGet (mu l) (hu l)))
      (powMemGet (aMemGet (finsuppAntidiagIffDegree k l) existsDenCast) 7))
    (getMembership (mulMemGet
      (mulMemGet (aMemGet (mu i) (hu i))
        (aMemGet (mu j) (hu j)))
      (powMemGet (aMemGet (finsuppAntidiagIffDegree i j) hij) 7)))) (by norm_num)

theorem iffKeyDivEqMulInv {F : Type} [Field F] (w w' : Valuation F Γ) {a b : F}
    (hb : b ≠ 0) (h : w (a / b) ≤ 1 ↔ w' (a / b) ≤ 1) : w a ≤ w b ↔ w' a ≤ w' b := by
  have key : ∀ x y : Γ, y ≠ 0 → (x ≤ y ↔ x / y ≤ 1) := by
    intro x y hy
    constructor
    · intro hxy
      calc x / y = x * y⁻¹ := div_eq_mul_inv _ _
        _ ≤ y * y⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hy
    · intro hxy
      calc x = x / y * y := (div_mul_cancel₀ x hy).symm
        _ ≤ 1 * y := by gcongr
        _ = y := one_mul y
  rw [key _ _ ((Valuation.ne_zero_iff _).2 hb), key _ _ ((Valuation.ne_zero_iff _).2 hb),
    ← map_div₀, ← map_div₀]
  exact h

theorem monicCondition_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {B : Set F} (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (σ : Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (i j : Fin 4)
    (h : MonicCondition D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom : subringIdentity D (u (σ i) / u (σ j)) ≠ 0) :
    MonicCondition D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hallImpl⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr : ∀ a b : F, b ≠ 0 → a / b ∈ univImageUniv D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => iffKeyDivEqMulInv _ _ hb (hT _ hr).2.2
  have algebraicIndependentMemAdjoin : ∀ m n : Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (unfoldMemAppendLeftMem D u hu _ _ _ _)).1
  refine ⟨hi, hj, algebraicIndependentMemAdjoin _ _ h0, algebraicIndependentMemAdjoin _ _ h1, algebraicIndependentMemAdjoin _ _ h2, algebraicIndependentMemAdjoin _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k) * u (σ l) * subringIdentity D (u (σ k) / u (σ l)) ^ 7) ≤
    (C.S e'.1).w e'.2 (u (σ i) * u (σ j) * subringIdentity D (u (σ i) / u (σ j)) ^ 7)
  by_cases existsDenCast : subringIdentity D (u (σ k) / u (σ l)) = 0
  · rw [existsDenCast]; simp
  have hb : u (σ i) * u (σ j) * subringIdentity D (u (σ i) / u (σ j)) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (subringIdentityMembership_6 D u hu _ _ _ _ _ _ hom existsDenCast)).1 (hallImpl k l)

theorem subringIdentityIdentity_175 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem tStrictBound_5 {x y z t T c : Γ} (h : x * y * t ^ 7 < c * (x * z * T ^ 7))
    (hc : c * z ≤ y) : t < T := by
  have h1 : c * (x * z * T ^ 7) ≤ x * y * T ^ 7 := by
    calc c * (x * z * T ^ 7) = x * (c * z) * T ^ 7 := by ac_rfl
      _ ≤ x * y * T ^ 7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3 : t ^ 7 < T ^ 7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3

theorem tStrictBound_4 {s s' q T t : Γ} (hs : s < s') (hq : q ≠ 0) (hT : T ≠ 0)
    (h : s' * q * t ^ 7 ≤ s * q * T ^ 7) : t < T := by
  by_contra hh
  have hpos : 0 < q * T ^ 7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1 : s * q * T ^ 7 < s' * q * T ^ 7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2 : s' * q * T ^ 7 ≤ s' * q * t ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)

theorem kIdentity_10 {k : Fin 4} (h : k.val < 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all

theorem kIdentity_8 {k : Fin 4} (h : 2 ≤ k.val) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all

theorem nIdentity_40 {n x y : Fin 4} (hn : n.val < 2 ↔ x.val < 2)
    (hy : x.val < 2 ↔ y.val < 2) (hxy : x ≠ y) : n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega

theorem gNeMonicCondition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (ht : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound a < smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a) :
    ∃ g : F, g ≠ 0 ∧ ∀ d, ∃ i j, MonicCondition D (S.w d) a i j ∧ S.w d (subringIdentity D (a i / a j)) = S.w d g := by
  have hs0 : ∀ k, S.finsuppStrictBound (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have evalIdentity_144 : ∀ k l, subringIdentity D (a k / a l) = subringIdentity D (a k) - subringIdentity D (a l) := fun k l =>
    subringIdentityIdentity_175 D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.finsuppStrictBound (a k) * S.finsuppStrictBound (a l) * S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l)) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hDir_38 : ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.finsuppStrictBound (subringIdentity D (a k)) (subringIdentity D (a l)), mul_comm (S.finsuppStrictBound (a k))]
  have hClosedBallMembership : ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
  have hPowEqZeroLtIff : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have hArithmeticIdentity_31 : ∀ k l, X k l = Arithmetic.LevelSeven.pp D S.finsuppStrictBound a k l * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    intro k l
    rw [Arithmetic.LevelSeven.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, evalIdentity_144, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => Arithmetic.LevelSeven.pp D S.finsuppStrictBound a c.1 c.2)
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a = Arithmetic.LevelSeven.pp D S.finsuppStrictBound a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax : ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, hArithmeticIdentity_31, hArithmeticIdentity_31, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D S.finsuppStrictBound a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt : ∀ k l, Arithmetic.LevelSeven.pp D S.finsuppStrictBound a k l < smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a →
      X k l < smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * E := by
    intro k l h
    rw [hArithmeticIdentity_31, hE, hArithmeticIdentity_31, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h hPowEqZeroLtIff
  have ht' : max (Arithmetic.LevelSeven.pp D S.finsuppStrictBound a 0 1) (Arithmetic.LevelSeven.pp D S.finsuppStrictBound a 2 3) <
      smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a := ht
  have h01Impl := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have hE0 : E ≠ 0 := by
    intro h0
    have h1 : Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound a = 0 := by
      rw [hep]
      have h2 := hArithmeticIdentity_31 c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have hScNeZero : smallerPairValuationRatio S.finsuppStrictBound a ≠ 0 := valueNeZero_525 S.finsuppStrictBound a ha
  have hDir_10 : ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)
  have hValueIdentity : smallerPairValuationRatio S.finsuppStrictBound a ≤ 1 := by
    unfold smallerPairValuationRatio
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (hDir_10 0) (hDir_10 1))
  have hMulIdentity_26 : smallerPairValuationRatio S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a =
      min (max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1))) (max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3))) := by
    unfold smallerPairValuationRatio; exact div_mul_cancel₀ _ hnA
  have hcqImpl : ∀ q, smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * S.finsuppStrictBound (a q) ≤
      min (max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1))) (max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3))) := by
    intro q
    rw [← hMulIdentity_26, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' hValueIdentity) (hDir_10 q)) _
  have hP : ∀ q, smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * S.finsuppStrictBound (a q) ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) := fun q =>
    (hcqImpl q).trans (min_le_left _ _)
  have hQ : ∀ q, smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * S.finsuppStrictBound (a q) ≤ max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3)) := fun q =>
    (hcqImpl q).trans (min_le_right _ _)
  have hPowEqZeroLtIff_2 : 0 < smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ hScNeZero) hE0)
  have hPowEqMulLeOfLeOneLeft_2 : smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * E ≤ E := mul_le_of_le_one_left' (pow_le_one' hValueIdentity 2)
  have hinImpl : ∀ k l : Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl : l.val < 2 := h.1 hk
      rcases kIdentity_10 hk with rfl | rfl <;>
        rcases kIdentity_10 hl with rfl | rfl
      · rw [hClosedBallMembership]; exact hPowEqZeroLtIff_2
      · exact h01Impl
      · rw [hDir_38]; exact h01Impl
      · rw [hClosedBallMembership]; exact hPowEqZeroLtIff_2
    · have hl : 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases kIdentity_8             hk with rfl | rfl <;>
        rcases kIdentity_8           hl with rfl | rfl
      · rw [hClosedBallMembership]; exact hPowEqZeroLtIff_2
      · exact h23
      · rw [hDir_38]; exact h23
      · rw [hClosedBallMembership]; exact hPowEqZeroLtIff_2
  obtain ⟨i0, j0Impl, hi0Impl, hj0, hEi⟩ : ∃ i0 j0Impl : Fin 4, i0.val < 2 ∧ 2 ≤ j0Impl.val ∧ X i0 j0Impl = E := by
    by_cases h1 : c0.1.val < 2
    · by_cases h2 : c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ hinImpl _ _ (iff_of_true h1 h2)) hPowEqMulLeOfLeOneLeft_2) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2 : c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [hDir_38]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ hinImpl _ _ (iff_of_false h1 h2)) hPowEqMulLeOfLeOneLeft_2) (lt_irrefl _)
  have hgen : ∀ p p' q : Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.finsuppStrictBound (a p) < S.finsuppStrictBound (a p') → smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * S.finsuppStrictBound (a q) ≤ S.finsuppStrictBound (a p')) →
      S.finsuppStrictBound (a p') ≤ S.finsuppStrictBound (a p) := by
    intro p p' q hpp' hpq hc
    by_contra hlt0
    have hlt' := not_le.1 hlt0
    have hT : S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a q)) ≠ 0 := by
      intro h0; apply hE0; rw [← hpq, hX, h0]; simp
    have h1 : S.finsuppStrictBound (subringIdentity D (a p') - subringIdentity D (a q)) < S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a q)) := by
      refine tStrictBound_4 hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2 : S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a p')) = S.finsuppStrictBound (subringIdentity D (a p) - subringIdentity D (a q)) := by
      have e : subringIdentity D (a p) - subringIdentity D (a p') =
          (subringIdentity D (a p) - subringIdentity D (a q)) - (subringIdentity D (a p') - subringIdentity D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := hinImpl p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (tStrictBound_5 h3 (hc hlt'))
  have hbig : ∀ m k q : Fin 4, (m.val < 2 ↔ k.val < 2) → S.finsuppStrictBound (a k) < S.finsuppStrictBound (a m) →
      smallerPairValuationRatio S.finsuppStrictBound a ^ 2 * S.finsuppStrictBound (a q) ≤ S.finsuppStrictBound (a m) := by
    intro m k q hmkImpl hlt'
    have hmk' : m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn : ∀ n : Fin 4, (n.val < 2 ↔ m.val < 2) → S.finsuppStrictBound (a n) ≤ S.finsuppStrictBound (a m) := by
      intro n hn
      rcases nIdentity_40 hn hmkImpl hmk' with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm : m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m : Fin 4, (m.val < 2 ↔ k.val < 2) → S.finsuppStrictBound (a m) ≤ S.finsuppStrictBound (a k)) ∧
      (∀ m : Fin 4, (m.val < 2 ↔ l.val < 2) → S.finsuppStrictBound (a m) ≤ S.finsuppStrictBound (a l)) := by
    intro k l hk hl existsDenCast
    exact ⟨fun m hm => hgen k m l hm.symm existsDenCast (hbig m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [hDir_38]; exact existsDenCast) (hbig m l k hm)⟩
  have hc2Impl : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m : Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.finsuppStrictBound (a m) = S.finsuppStrictBound (a k) →
        S.finsuppStrictBound (subringIdentity D (a m) - subringIdentity D (a k)) < S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.finsuppStrictBound (a m) = S.finsuppStrictBound (a l) →
        S.finsuppStrictBound (subringIdentity D (a m) - subringIdentity D (a l)) < S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l))) := by
    intro k l hk hl existsDenCast m
    obtain ⟨hk1Impl, hl1Impl⟩ := hc1 k l hk hl existsDenCast
    refine ⟨fun hm hsmImpl => ?_, fun hm hsmImpl => ?_⟩
    · have h := hinImpl m k hm
      rw [hX, hsmImpl, ← existsDenCast, hX] at h
      exact tStrictBound_5 h ((hP l).trans (max_le (hk1Impl 0 (iff_of_true (by decide) hk))
        (hk1Impl 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := hinImpl m l hm
      rw [hX, hsmImpl, ← existsDenCast, hX, mul_comm (S.finsuppStrictBound (a k)) (S.finsuppStrictBound (a l))] at h
      exact tStrictBound_5                 h ((hQ k).trans (max_le (hl1Impl 2 (iff_of_false (by decide) hl'))
        (hl1Impl 3 (iff_of_false (by decide) hl'))))
  have finsuppSingle_53 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.finsuppStrictBound (a k) = S.finsuppStrictBound (a i0) →
      S.finsuppStrictBound (a l) = S.finsuppStrictBound (a j0Impl) →
      S.finsuppStrictBound ((subringIdentity D (a k) - subringIdentity D (a i0)) - (subringIdentity D (a l) - subringIdentity D (a j0Impl))) <
        S.finsuppStrictBound (subringIdentity D (a i0) - subringIdentity D (a j0Impl)) := by
    intro k l hk hl mulIdentity_8 hls
    have h1 := (hc2Impl i0 j0Impl hi0Impl hj0 hEi k).1 (iff_of_true hk hi0Impl) mulIdentity_8
    have h2 := (hc2Impl i0 j0Impl hi0Impl hj0 hEi l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit : ∀ k l : Fin 4, subringIdentity D (a k) - subringIdentity D (a l) = (subringIdentity D (a i0) - subringIdentity D (a j0Impl)) +
      ((subringIdentity D (a k) - subringIdentity D (a i0)) - (subringIdentity D (a l) - subringIdentity D (a j0Impl))) := fun k l => by ring
  have hT0Impl : subringIdentity D (a i0) - subringIdentity D (a j0Impl) ≠ 0 := by
    intro h0; apply hE0; rw [← hEi, hX, h0]; simp
  refine ⟨subringIdentity D (a i0) - subringIdentity D (a j0Impl), hT0Impl, fun d => ?_⟩
  have hback : ∀ x y : F, S.w d x ≤ S.w d y → S.finsuppStrictBound x ≤ S.finsuppStrictBound y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (lcmBound.eqOrNeZeroLtIffLt S d h') h
  have hagreeImpl : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.finsuppStrictBound (a k) = S.finsuppStrictBound (a i0) →
      S.finsuppStrictBound (a l) = S.finsuppStrictBound (a j0Impl) →
      S.finsuppStrictBound (subringIdentity D (a k) - subringIdentity D (a l)) = S.finsuppStrictBound (subringIdentity D (a i0) - subringIdentity D (a j0Impl)) ∧
      S.w d (subringIdentity D (a k) - subringIdentity D (a l)) = S.w d (subringIdentity D (a i0) - subringIdentity D (a j0Impl)) := by
    intro k l hk hl mulIdentity_8 hls
    have h := finsuppSingle_53 k l hk hl mulIdentity_8 hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (lcmBound.eqOrNeZeroLtIffLt S d h)⟩
  obtain ⟨i, hi, hHomogeneousIdentity, hMvPolynomialIdentity_9, hOneBound_48⟩ : ∃ i : Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h : S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, hDir_46, hPowIdentity_270, hDir_45⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h : S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 j0Impl hi0Impl hj0 hEi
  have hsi : S.finsuppStrictBound (a i) = S.finsuppStrictBound (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi hi0Impl)) ?_
    rcases kIdentity_10 hi0Impl with h | h <;> rw [h]
    · exact hback _ _ hMvPolynomialIdentity_9
    · exact hback _ _ hOneBound_48
  have hsj : S.finsuppStrictBound (a j) = S.finsuppStrictBound (a j0Impl) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases kIdentity_8 hj0 with h | h <;> rw [h]
    · exact hback _ _ hPowIdentity_270
    · exact hback _ _ hDir_45
  obtain ⟨hHagree_2, hHagree⟩ := hagreeImpl i j hi hj hsi hsj
  have hDir_4 : X i j = E := by rw [hX, hsi, hsj, hHagree_2, ← hX, hEi]
  have htop : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k) * S.w d (a l) * S.w d (subringIdentity D (a k) - subringIdentity D (a l)) ^ 7 ≤
        S.w d (a i) * S.w d (a j) * S.w d (subringIdentity D (a i) - subringIdentity D (a j)) ^ 7 := by
    intro k l hk hl existsDenCast
    have mulIdentity_8 : S.finsuppStrictBound (a k) = S.finsuppStrictBound (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk hi0Impl)) ((hc1 k l hk hl existsDenCast).1 i0 (iff_of_true hi0Impl hk))
    have hls : S.finsuppStrictBound (a l) = S.finsuppStrictBound (a j0Impl) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl existsDenCast).2 j0Impl (iff_of_false (by omega) (by omega)))
    rw [(hagreeImpl k l hk hl mulIdentity_8 hls).2, hHagree]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases kIdentity_10 hk with h | h <;> rw [h]
      · exact hMvPolynomialIdentity_9
      · exact hOneBound_48
    · rcases kIdentity_8 hl with h | h <;> rw [h]
      · exact hPowIdentity_270
      · exact hDir_45
  refine ⟨i, j, ⟨hHomogeneousIdentity, hDir_46, hMvPolynomialIdentity_9, hOneBound_48, hPowIdentity_270, hDir_45, fun k l => ?_⟩, by rw [evalIdentity_144]; exact hHagree⟩
  rw [map_mul, map_mul, map_pow, evalIdentity_144, map_mul, map_mul, map_pow, evalIdentity_144]
  rcases (hmax k l).lt_or_eq with existsDenCast | existsDenCast
  · have h : S.finsuppStrictBound (a k * a l * (subringIdentity D (a k) - subringIdentity D (a l)) ^ 7) <
        S.finsuppStrictBound (a i * a j * (subringIdentity D (a i) - subringIdentity D (a j)) ^ 7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, hDir_4]
      exact existsDenCast
    have h' := lcmBound.eqOrNeZeroLtIffLt S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk : k.val < 2
    · by_cases hl : l.val < 2
      · exact absurd (lt_of_lt_of_le (existsDenCast ▸ hinImpl k l (iff_of_true hk hl)) hPowEqMulLeOfLeOneLeft_2) (lt_irrefl _)
      · exact htop k l hk (by omega) existsDenCast
    · by_cases hl : l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (subringIdentity D (a k)) (subringIdentity D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [hDir_38]; exact existsDenCast)
      · exact absurd (lt_of_lt_of_le (existsDenCast ▸ hinImpl k l (iff_of_false hk hl)) hPowEqMulLeOfLeOneLeft_2) (lt_irrefl _)

theorem arithmeticLevelSeven_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem arithmeticIdentity_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [dirEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [dirEq] using h

theorem arithmeticStrictBound_20 (hG : placeMax) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (hl : SubmoduleCondition D w δ q u) (σ : Perm (Fin 4)) (hz : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < smallerPairValuationRatio w (u ∘ σ) ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
  have hs := arithmeticLevelSeven_11 aevalElim_16 σ
  have hR : dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := (hG.1.2.1 K F D u aevalElim_16 w δ q hw hap hq).2.1 σ
  have hL : SubmoduleCondition D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ * τ) E hE
  have he := arithmeticIdentity_49 D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1

theorem primrecSuccEqZero_99 : primrecSucc (0 : Γ) = 0 := by
  unfold primrecSucc; rw [dif_pos rfl]

theorem primrecSuccEqZero_117 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) :
    primrecSucc (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact primrecSuccEqZero_99
  rcases eq_or_ne b 0 with rfl | hb0Impl
  · rw [mul_zero]; exact primrecSuccEqZero_99
  rw [primrecSuccIdentity ha0 hb0Impl, ha, hb, add_zero]

theorem primrecSuccEqZero_36 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) :
    primrecSucc (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine primrecSuccEqZero_117 ha ?_
  rcases eq_or_ne b 0 with rfl | hb0Impl
  · rw [inv_zero]; exact primrecSuccEqZero_99
  rw [primrecSuccIdentity_173 hb0Impl, hb, neg_zero]

theorem primrecSuccEqZero_91 {a : Γ} (ha : primrecSucc a = 0) (n : ℕ) : primrecSucc (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact normRightCongrRight
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_117 ih ha

theorem primrecSuccEqZero_67 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) :
    primrecSucc (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_13 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) :
    primrecSucc (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_151 {ι : Type} (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => primrecSucc x = 0) ?_
    (fun a ha b hb => primrecSuccEqZero_67 ha hb) (fun i _ => h i)
  show primrecSucc (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact primrecSuccEqZero_99

theorem primrecSuccEqZero_133 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (hw : ∀ g, primrecSucc (w g) = 0) (δ : F → F)
    (u : Fin 4 → F) : primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ u) = 0 := by
  have hA : ∀ v : Fin 4 → F, primrecSucc (maxCoordinateValuation w v) = 0 := fun v =>
    primrecSuccEqZero_151 _ _ fun i => hw _
  have hp : ∀ (v : Fin 4 → F) i j, primrecSucc (Arithmetic.LevelSeven.pp D w v i j) = 0 := fun v i j =>
    primrecSuccEqZero_36 (hw _) (primrecSuccEqZero_91 (hA v) 2)
  have he : ∀ v : Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D w v) = 0 := fun v =>
    primrecSuccEqZero_151 _ _ fun c => hp v _ _
  have hn : ∀ v : Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.pairedWronskianRatio D w v) = 0 := fun v =>
    primrecSuccEqZero_67 (hp v _ _) (hp v _ _)
  have hs : ∀ v : Fin 4 → F, primrecSucc (smallerPairValuationRatio w v) = 0 := fun v =>
    primrecSuccEqZero_36 (primrecSuccEqZero_13 (primrecSuccEqZero_67 (hw _)
      (hw _)) (primrecSuccEqZero_67 (hw _) (hw _))) (hA v)
  have hk : ∀ v : Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.matrixIdentityEqToP D w δ v) = 0 := fun v =>
    primrecSuccEqZero_36 (hw _) (primrecSuccEqZero_91 (hA v) 4)
  have hj : ∀ v : Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ v) = 0 := by
    intro v
    unfold Arithmetic.LevelSeven.maxNonnegative
    split_ifs
    · exact primrecSuccEqZero_117 (hw _) (primrecSuccEqZero_91 (hA v) 3)
    · exact hk v
    · exact hk _
  have hz : ∀ v : Fin 4 → F, primrecSucc (Arithmetic.LevelSeven.maxNonnegative_2 D w δ v) = 0 := by
    intro v
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    refine primrecSuccEqZero_67 (primrecSuccEqZero_67 ?_ ?_)
      (primrecSuccEqZero_67 ?_ ?_)
    · exact primrecSuccEqZero_91 (primrecSuccEqZero_117 (he v) (hn v)) 7
    · refine primrecSuccEqZero_91 (primrecSuccEqZero_36
        (primrecSuccEqZero_117 ?_ (primrecSuccEqZero_91 (he v) 2))
        (primrecSuccEqZero_91 (hs v) 5)) 7
      exact primrecSuccEqZero_91 (primrecSuccEqZero_36 (hw _) (hA v)) 7
    · exact primrecSuccEqZero_117 (primrecSuccEqZero_91
        (primrecSuccEqZero_117 (hs v) (he v)) 6) (primrecSuccEqZero_91 (hj v) 8)
    · exact primrecSuccEqZero_91 (hj v) 14
  unfold Arithmetic.LevelSeven.dEqAdd
  split_ifs
  · exact hz _
  · exact primrecSuccEqZero_91 (primrecSuccEqZero_67 (he u)
      (primrecSuccEqZero_151 _ _ fun k => hk _)) 14

theorem prodIdentity_167 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem arithmeticLevelSeven_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem levelSevenSmall_2 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (B : Set F) (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (x : C.V)
    (d : (C.S x).Dir) :
    SubmoduleCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.levelSeven x
  have hsmImpl : (C.S x).finsuppStrictBound 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, hq0Impl⟩ := hG.1.1.1 K F D u aevalElim_16 (C.S x).finsuppStrictBound (C.S x).δ0 t hsmImpl (C.S x).subgroupEquivIdentity ht.1
  have hw2Impl : (C.S x).w d 2 < 1 := by
    have := eqOrNeZeroLtIffLt (C.S x) d (show (C.S x).finsuppStrictBound 2 < (C.S x).finsuppStrictBound 1 by rw [Valuation.map_one]; exact hsmImpl)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u aevalElim_16 (C.S x) q0 (C.q x) ⟨t, ht⟩ hq0Impl (C.frob x) d
  have hsy := hG.1.2.1 K F D u aevalElim_16 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hw2Impl ((C.S x).ap d)
    (C.frob x d)
  have hMulEqMulNonneg_33 := hG.1.2.1 K F D u aevalElim_16 (C.S x).finsuppStrictBound (C.S x).δ0 q0 hsmImpl (C.S x).subgroupEquivIdentity hq0Impl
  have hflatImpl : primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have hCardLeR : Arithmetic.LevelSeven.dEqAdd D ((C.S x).w d) ((C.S x).δ d) u =
      Arithmetic.LevelSeven.dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
    aEqB_8 hsy.1 hMulEqMulNonneg_33.1 hcont
      (by rw [hflatImpl, primrecSuccEqZero_133 D (C.S x).finsuppStrictBound (C.S x).hPrimrecSuccEqZero])
  intro σ E hE
  obtain ⟨Y, -, hY, hIndepIdentity⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold normedFieldEqNorm at hY
  rw [dif_pos hex] at hY
  obtain ⟨inlInProof_57, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have hNu := (hG.1.2.2.2.1 K F D (u ∘ τ) (arithmeticLevelSeven_9 aevalElim_16 τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) hw2Impl ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp : (u ∘ τ) ∘ ⇑(τ.symm * σ) = u ∘ σ := by
    ext i; simp
  have hdiff := hNu.2 (τ.symm * σ) E (by rw [Perm.mul_apply, ← inlInProof_57]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u aevalElim_16 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hw2Impl ((C.S x).ap d)
    (C.frob x d)).2.1 τ, hCardLeR] at hdiff
  rw [hCardLeR]
  set R := Arithmetic.LevelSeven.dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u
  have hR0Impl : R ≠ 0 := hMulEqMulNonneg_33.1
  set w := (C.S x).w d
  rw [prodIdentity_167] at hY hdiff ⊢
  rw [inlInProof_57] at hY hdiff
  set A := w ((∏ i, u i) ^ 2 / u (σ 0))
  have hlt2 : w 2 ^ 49 * R < R := by
    have h1 : w 2 ^ 49 < 1 := pow_lt_one₀ zero_le' hw2Impl (by norm_num)
    calc w 2 ^ 49 * R < 1 * R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hR0Impl)
      _ = R := one_mul R
  have hmono : ∀ a b : Γ, a ≤ b → (A * a ^ 7) ^ 7 ≤ (A * b ^ 7) ^ 7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have hE1 : w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A * w E ^ 7) ^ 7 ≤ (A * max (w E') (w (E' - E)) ^ 7) ^ 7 := hmono _ _ hE1
    _ = max ((A * w E' ^ 7) ^ 7) ((A * w (E' - E) ^ 7) ^ 7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt hIndepIdentity) (hdiff.trans_lt hlt2)

theorem arithmeticStrictBound_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DualNumberInProof p K F D) (u : Fin 4 → F) (a b c e : Fin 4)
    (h : pp D S.finsuppStrictBound u a b < pp D S.finsuppStrictBound u c e) (d : S.Dir) :
    pp D (S.w d) u a b < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  have h0 : S.finsuppStrictBound (u a * u b * subringIdentity D (u a / u b) ^ 7) < S.finsuppStrictBound (u c * u e * subringIdentity D (u c / u e) ^ 7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (maxCoordinateValuation S.finsuppStrictBound u ^ 2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := eqOrNeZeroLtIffLt S d h0
  have hN : maxCoordinateValuation (S.w d) u ≠ 0 := by
    intro hz
    have hc : S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0 : u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2 : pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (maxCoordinateValuation (S.w d) u ^ 2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))

theorem arithmeticStrictBound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DualNumberInProof p K F D) (u : Fin 4 → F) (σ : Perm (Fin 4))
    (hz : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at hz ⊢
  rw [dirEq, dirEq] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
  have hc' : Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (arithmeticStrictBound_15 S u _ _ _ _ hz.1 d)
    (arithmeticStrictBound_15 S u _ _ _ _ hz.2 d)

theorem swapIdentity_22 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ a b c : Bool,
    σ = swap 1 i.succ * ((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1)) := by
  decide

theorem subringIdentityInvDivEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h : subringIdentity D (a j / a i) = -subringIdentity D (a i / a j) := by
    rw [← inv_div]
    unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]

theorem arithmeticIdentity_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (a ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w a := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [dirEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [dirEq] using h

theorem swapEqArithmetic {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (smallerPairValuationRatio w (y ∘ swap 0 1) = smallerPairValuationRatio w y ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ swap 0 1) = Arithmetic.LevelSeven.pairedWronskianRatio D w y) ∧
    (smallerPairValuationRatio w (y ∘ swap 2 3) = smallerPairValuationRatio w y ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ swap 2 3) = Arithmetic.LevelSeven.pairedWronskianRatio D w y) ∧
    (smallerPairValuationRatio w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = smallerPairValuationRatio w y ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = Arithmetic.LevelSeven.pairedWronskianRatio D w y) := by
  have a0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have a1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have a2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have a3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have b0Impl : (swap (2 : Fin 4) 3) 0 = 0 := by decide
  have b1Impl : (swap (2 : Fin 4) 3) 1 = 1 := by decide
  have b2Impl : (swap (2 : Fin 4) 3) 2 = 3 := by decide
  have b3Impl : (swap (2 : Fin 4) 3) 3 = 2 := by decide
  have c0 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have c1 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have c2 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have c3Impl : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold smallerPairValuationRatio
    rw [unfoldLeAntisymmEq_19]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [dirEq, dirEq, a0, a1, a2, a3, subringIdentityInvDivEq D w y 1 0]
  · unfold smallerPairValuationRatio
    rw [unfoldLeAntisymmEq_19]
    simp only [Function.comp_apply, b0Impl, b1Impl, b2Impl, b3Impl]
    rw [max_comm (w (y 3))]
  · unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [dirEq, dirEq, b0Impl, b1Impl, b2Impl, b3Impl, subringIdentityInvDivEq D w y 3 2]
  · unfold smallerPairValuationRatio
    rw [unfoldLeAntisymmEq_19]
    simp only [Function.comp_apply, c0, c1, c2, c3Impl]
    rw [min_comm]
  · unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [dirEq, dirEq, c0, c1, c2, c3Impl, max_comm]

theorem swapEqArithmetic_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) (a b c : Bool) :
    smallerPairValuationRatio w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = smallerPairValuationRatio w y ∧
    Arithmetic.LevelSeven.pairedWronskianRatio D w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = Arithmetic.LevelSeven.pairedWronskianRatio D w y := by
  have e : ∀ (g : Perm (Fin 4)) (t : Bool), (∀ z : Fin 4 → F, smallerPairValuationRatio w (z ∘ g) = smallerPairValuationRatio w z ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w (z ∘ g) = Arithmetic.LevelSeven.pairedWronskianRatio D w z) → ∀ z : Fin 4 → F,
      smallerPairValuationRatio w (z ∘ ⇑(if t then g else 1)) = smallerPairValuationRatio w z ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w (z ∘ ⇑(if t then g else 1)) = Arithmetic.LevelSeven.pairedWronskianRatio D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (swapEqArithmetic D w z).1
  have g2 := e _ b fun z => (swapEqArithmetic D w z).2.1
  have continuousLinearMapInProof := e _ c fun z => (swapEqArithmetic D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((continuousLinearMapInProof _).1.trans (g2 _).1).trans (g1 _).1, ((continuousLinearMapInProof _).2.trans (g2 _).2).trans (g1 _).2⟩

theorem arithmeticLevelSeven_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := by rw [← aevalElim_16.eq]; exact Equiv.sum_comp π u
  ne k := aevalElim_16.ne (π k)
  off k l h := aevalElim_16.off (π k) (π l) (π.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨k, l, h⟩ := aevalElim_16.atTopAlgebraMap
    exact ⟨π.symm k, π.symm l, by simpa using h⟩

theorem submoduleCondition_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hl : SubmoduleCondition D w δ q u) (π : Perm (Fin 4)) (hR : dEqAdd D w δ (u ∘ π) = dEqAdd D w δ u) :
    SubmoduleCondition D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π * σ) E hE

theorem powMemUnivImage_2 {F : Type} [Field F] {N : ℕ} {L : List F} {g a : F}
    (hg : g ∈ univImage N L) (ha : a ∈ L) (h0 : a ≠ 0) (n : ℤ) :
    g * a ^ n ∈ univImage (N + n.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := List.get_of_mem ha
  refine ⟨(e + Pi.single t n : Fin L.length → ℤ), fun s => ?_, ?_⟩
  · have h1 := he s
    have h2 : |(Pi.single t n : Fin L.length → ℤ) s| ≤ |n| := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [Pi.add_apply, Nat.cast_add, Int.natCast_natAbs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h3 : ∀ s, L.get s ^ ((e + Pi.single t n : Fin L.length → ℤ) s) =
        L.get s ^ e s * L.get s ^ (Pi.single t n : Fin L.length → ℤ) s := by
      intro s
      by_cases hs : s = t
      · subst hs; rw [Pi.add_apply, zpow_add₀ h0]
      · simp [hs]
    rw [Finset.prod_congr rfl fun s _ => h3 s, Finset.prod_mul_distrib,
      Finset.prod_eq_single (f := fun s => L.get s ^ (Pi.single t n : Fin L.length → ℤ) s) t
        (fun s _ hs => by simp [hs]) (by simp)]
    simp

theorem gMemUnivImage_2 {F : Type} [Field F] {N M : ℕ} {L : List F} (h : N ≤ M)
    {g : F} (hg : g ∈ univImage N L) : g ∈ univImage M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩

theorem primrecSuccIdentity_16 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  rw [div_eq_mul_inv, lcmBound.primrecSuccIdentity ha (inv_ne_zero hb), primrecSuccIdentity_173 hb]; ring

theorem primrecSuccNonneg_30 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (w : Valuation F Γ) (δ q : F → F)
    (i : Fin 3)
    (hz : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u))
    (dirInProof_9 : dEqAdd D w δ (toFunInvFun i u) ≠ 0) (hflatImpl : primrecSucc (dEqAdd D w δ (toFunInvFun i u)) = 0)
    (hNN : ¬ CondSuccCondition D w (toFunInvFun i u) →
      dEqAdd D w δ (toFunInvFun i u) = (smallerPairValuationRatio w (toFunInvFun i u) * Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) ^ 14)
    (argumentInProof_6 : CondSuccCondition D w (toFunInvFun i u) →
      dEqAdd D w δ (toFunInvFun i u) = (smallerPairValuationRatio w (toFunInvFun i u) * Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) ^ 6 *
        Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) ^ 8 ∧
      Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) < smallerPairValuationRatio w (toFunInvFun i u) * Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u))
    (hSubalgebraMemArithmetic : (∃ R : Subalgebra K F, (∀ g ∈ Arithmetic.LevelSeven.algebraMapIdentity u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ primrecSucc (w g)) ∨
      ∀ g ∈ univImageUniv D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ primrecSucc (w g)) :
    0 ≤ primrecSucc (smallerPairValuationRatio w (toFunInvFun i u) / Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) := by
  have hu' : ∀ k, toFunInvFun i u k ≠ 0 := fun k => hu _
  have hw : ∀ k, w (toFunInvFun i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have hValueNeZero_27 : Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have hScNeZero : smallerPairValuationRatio w (toFunInvFun i u) ≠ 0 := valueNeZero_525 w _ hu'
  have hArithmeticNeMulNeZero : smallerPairValuationRatio w (toFunInvFun i u) * Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) ≠ 0 := mul_ne_zero hScNeZero hValueNeZero_27
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (toFunInvFun i u l))
  have hnA : maxCoordinateValuation w (toFunInvFun i u) = w (toFunInvFun i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (toFunInvFun i u 0)) (w (toFunInvFun i u 1)))
      (max (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3))) = w (toFunInvFun i u p) := by
    rcases min_choice (max (w (toFunInvFun i u 0)) (w (toFunInvFun i u 1)))
      (max (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (toFunInvFun i u 0)) (w (toFunInvFun i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have hDir_14 : smallerPairValuationRatio w (toFunInvFun i u) = w (toFunInvFun i u p / toFunInvFun i u k) := by
    rw [smallerPairValuationRatio, hp, hnA, map_div₀]
  have hpleImpl : w (toFunInvFun i u p / toFunInvFun i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (toFunInvFun i u l)) (Finset.mem_univ p)
  obtain ⟨⟨i1Impl, j1Impl⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w (toFunInvFun i u) c.1 c.2)
  have hArithmeticEqMul : Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) = w (toFunInvFun i u i1Impl * toFunInvFun i u j1Impl *
      subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u j1Impl) ^ 7 / toFunInvFun i u k ^ 2) := by
    have e : Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u) = pp D w (toFunInvFun i u) i1Impl j1Impl := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom : subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u j1Impl) ≠ 0 := by
    intro h0; apply hValueNeZero_27; rw [hArithmeticEqMul, h0]; simp
  have hscImpl : 0 ≤ primrecSucc (smallerPairValuationRatio w (toFunInvFun i u)) := by
    rw [hDir_14]
    rcases hSubalgebraMemArithmetic with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (lcmBound.unfoldMemAppendLeftMem D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) hpleImpl
  have constantZeroNumberField : primrecSucc (smallerPairValuationRatio w (toFunInvFun i u) * Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) ≤ 0 := by
    by_cases hN : CondSuccCondition D w (toFunInvFun i u)
    · obtain ⟨hR, hlt⟩ := argumentInProof_6 hN
      have hMaxNonnegativeNeNeZeroPow : Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) ≠ 0 := by
        intro h0; apply dirInProof_9; rw [hR, h0]; simp
      rw [hR, lcmBound.primrecSuccIdentity (pow_ne_zero _ hArithmeticNeMulNeZero) (pow_ne_zero _ hMaxNonnegativeNeNeZeroPow), primrecSuccIdentity_156 hArithmeticNeMulNeZero,
        primrecSuccIdentity_156 hMaxNonnegativeNeNeZeroPow] at hflatImpl
      push_cast at hflatImpl
      have hArithmeticIdentity_43 : Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) =
          w ((∏ l, toFunInvFun i u l) * Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ^ 7 * toFunInvFun i u k ^ 3) := by
        rw [Arithmetic.LevelSeven.maxNonnegative, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have hJImpl : Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ≠ 0 := by
        intro h0; apply hMaxNonnegativeNeNeZeroPow; rw [hArithmeticIdentity_43, h0]; simp
      rcases hSubalgebraMemArithmetic with ⟨R, hb, hc⟩ | hg
      · have hU : ∀ l, toFunInvFun i u l ∈ R ∧ (toFunInvFun i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS : toFunInvFun i u 0 + toFunInvFun i u 1 ∈ R ∧ (toFunInvFun i u 0 + toFunInvFun i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have hdivImpl : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2 : (2 : F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2 : K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1 : toFunInvFun i u 1 / toFunInvFun i u 3 ∈ R := hdivImpl _ _ (hU 1).1 (hU 3).2
        have hCardEqBy_11 : (toFunInvFun i u 1 / toFunInvFun i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact hdivImpl _ _ (hU 3).1 (hU 1).2
        have hh1Impl : (toFunInvFun i u 0 + toFunInvFun i u 1) / toFunInvFun i u 3 ∈ R := hdivImpl _ _ hS.1 (hU 3).2
        have hRingHomIdentity_10 : ((toFunInvFun i u 0 + toFunInvFun i u 1) / toFunInvFun i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact hdivImpl _ _ (hU 3).1 hS.2
        have hRLeJ : Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ R := by
          unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
          refine hdivImpl _ _ (R.mul_mem hS.1 (hdivImpl _ _ (hdivImpl _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ hh1Impl).1) (R.mul_mem (hc _ hh1Impl).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem hCardEqBy_11 hRingHomIdentity_10
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj : 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u)) := by
          rw [hArithmeticIdentity_43]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem hRLeJ _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL : ∀ l, toFunInvFun i u l ∈
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (lcmBound.levelSevenMembership D δ u _)
        have hMulEqLeMulOfOneLeRight_2 : Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold Arithmetic.LevelSeven.rangeEqTop
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have hOL : subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u j1Impl) ∈
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold Arithmetic.LevelSeven.rangeEqTop
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) i1Impl, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) j1Impl, rfl⟩))
        have h1 : (1 : F) ∈ univImage 0
            (Arithmetic.LevelSeven.rangeEqTop D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => Arithmetic.LevelSeven.gamEquiv D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := powMemUnivImage_2 h1 (hL 0) (hu' 0) 1
        have hm1 := powMemUnivImage_2 hm0 (hL 1) (hu' 1) 1
        have hm2Impl := powMemUnivImage_2 hm1 (hL 2) (hu' 2) 1
        have hMBound := powMemUnivImage_2 hm2Impl (hL 3) (hu' 3) 1
        have hltInProof_2 := powMemUnivImage_2 hMBound hMulEqLeMulOfOneLeRight_2 hJImpl 7
        have hDvdIdentity := powMemUnivImage_2 hltInProof_2 (hL k) (hu' k) 6
        have realInProof_44 := powMemUnivImage_2 hDvdIdentity (hL p) (hu' p) (-1)
        have hPowEqPowLtPowLeft := powMemUnivImage_2 realInProof_44 (hL i1Impl) (hu' i1Impl) (-1)
        have hMaxEqPowLePowLeft := powMemUnivImage_2 hPowEqPowLtPowLeft (hL j1Impl) (hu' j1Impl) (-1)
        have hm := powMemUnivImage_2 hMaxEqPowLePowLeft hOL hom (-7)
        have hltInProof_2 := gMemUnivImage_2 (M := 400) (by norm_num) hm
        have heq : (1 : F) * toFunInvFun i u 0 ^ (1 : ℤ) * toFunInvFun i u 1 ^ (1 : ℤ) * toFunInvFun i u 2 ^ (1 : ℤ) *
            toFunInvFun i u 3 ^ (1 : ℤ) * Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ^ (7 : ℤ) *
            toFunInvFun i u k ^ (6 : ℤ) * toFunInvFun i u p ^ (-1 : ℤ) * toFunInvFun i u i1Impl ^ (-1 : ℤ) *
            toFunInvFun i u j1Impl ^ (-1 : ℤ) * subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u j1Impl) ^ (-7 : ℤ) =
            ((∏ l, toFunInvFun i u l) * Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ^ 7 * toFunInvFun i u k ^ 3) /
            (toFunInvFun i u p / toFunInvFun i u k * (toFunInvFun i u i1Impl * toFunInvFun i u j1Impl *
              subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u j1Impl) ^ 7 / toFunInvFun i u k ^ 2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' i1Impl; have := hu' j1Impl
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have hEvalEqZero : w (((∏ l, toFunInvFun i u l) * Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ^ 7 * toFunInvFun i u k ^ 3) /
            (toFunInvFun i u p / toFunInvFun i u k * (toFunInvFun i u i1Impl * toFunInvFun i u j1Impl *
              subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u j1Impl) ^ 7 / toFunInvFun i u k ^ 2))) =
            Arithmetic.LevelSeven.maxNonnegative D w δ (toFunInvFun i u) / (smallerPairValuationRatio w (toFunInvFun i u) * Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i u)) := by
          rw [map_div₀, ← hArithmeticIdentity_43, Valuation.map_mul, ← hDir_14, ← hArithmeticEqMul]
        have hlt1 := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 hArithmeticNeMulNeZero), ← hEvalEqZero] at hlt1
        have hg0 : ((∏ l, toFunInvFun i u l) * Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ (toFunInvFun i u) ^ 7 * toFunInvFun i u k ^ 3) /
            (toFunInvFun i u p / toFunInvFun i u k * (toFunInvFun i u i1Impl * toFunInvFun i u j1Impl *
              subringIdentity D (toFunInvFun i u i1Impl / toFunInvFun i u j1Impl) ^ 7 / toFunInvFun i u k ^ 2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hEvalEqZero; exact div_ne_zero hMaxNonnegativeNeNeZeroPow hArithmeticNeMulNeZero hEvalEqZero.symm
        have subgroupZMod_3 := hg _ (by rw [← heq]; exact hltInProof_2) hg0 hlt1.le
        rw [hEvalEqZero, primrecSuccIdentity_16 hMaxNonnegativeNeNeZeroPow hArithmeticNeMulNeZero] at subgroupZMod_3
        omega
    · have hR := hNN hN
      rw [hR, primrecSuccIdentity_156 hArithmeticNeMulNeZero] at hflatImpl
      push_cast at hflatImpl
      omega
  rw [primrecSuccIdentity_16 hScNeZero hValueNeZero_27]
  rw [lcmBound.primrecSuccIdentity hScNeZero hValueNeZero_27] at constantZeroNumberField
  omega

theorem primrecSuccNonneg_59 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4)) (x : C.V)
    (d : (C.S x).Dir) (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (hlowImpl : SubmoduleCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz : Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) u) :
    0 ≤ primrecSucc (smallerPairValuationRatio ((C.S x).w d) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, liftCondition_216, -, -, -, hSymbol_14⟩ := hG.1
  have hu : ∀ k, u k ≠ 0 := aevalElim_16.ne
  have hw2Impl : (C.S x).w d 2 < 1 := by
    have h := lcmBound.eqOrNeZeroLtIffLt (C.S x) d (g := (2 : F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := swapIdentity_22 σ
  obtain ⟨hDir_47, hDir_50⟩ := swapEqArithmetic_2 D ((C.S x).w d) (toFunInvFun i u) a b c
  have hcomp : u ∘ ⇑σ = toFunInvFun i u ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ : toFunInvFun i u = u ∘ ⇑(swap 1 i.succ : Perm (Fin 4)) := rfl
  have hExtendDet : Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := by
    rw [hτ]; exact arithmeticLevelSeven_32 aevalElim_16 _
  have valuationEp : Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (toFunInvFun i u) = Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) u := by
    rw [hτ]; exact arithmeticIdentity_22 D _ u _
  have hS := liftCondition_216 K F D u aevalElim_16 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hw2Impl ((C.S x).ap d)
    (C.frob x d)
  have hCardLeR : dEqAdd D ((C.S x).w d) ((C.S x).δ d) (toFunInvFun i u) = dEqAdd D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w d) (toFunInvFun i u) <
      Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (toFunInvFun i u) := by
    rw [valuationEp, ← hDir_50, ← hcomp]; exact hz
  have hLowIdentity_3 : SubmoduleCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (toFunInvFun i u) :=
    submoduleCondition_47 hlowImpl (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, argumentInProof_6⟩ := hSymbol_14 K F D (toFunInvFun i u) hExtendDet _ _ _ hw2Impl ((C.S x).ap d) (C.frob x d)
    hLowIdentity_3 hz'
  have hflatImpl : primrecSucc (dEqAdd D ((C.S x).w d) ((C.S x).δ d) (toFunInvFun i u)) = 0 := by
    rw [hCardLeR]; exact (hT.2 x).1 d
  have dirInProof_9 : dEqAdd D ((C.S x).w d) ((C.S x).δ d) (toFunInvFun i u) ≠ 0 := by rw [hCardLeR]; exact hS.1
  have hSubalgebraMemArithmetic : (∃ R : Subalgebra K F, (∀ g ∈ Arithmetic.LevelSeven.algebraMapIdentity u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ primrecSucc ((C.S x).w d g)) ∨
      ∀ g ∈ univImageUniv D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ primrecSucc ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, hvImpl, -, -, -, htermImpl⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := htermImpl g hg
      have hv0Impl : v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [lcmBound.multiplicativeIff hv0Impl one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [hvImpl.1 g, lcmBound.valueEqZero_15] at h; exact absurd h (lt_irrefl _)
      · rwa [lcmBound.normRightCongrRight] at h
  have polynomialPadicAlgCl_2 := primrecSuccNonneg_30 D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    dirInProof_9 hflatImpl (fun h => (hNN h).2) (fun h => ⟨(argumentInProof_6 h).1, (argumentInProof_6 h).2.1⟩) hSubalgebraMemArithmetic
  rw [hcomp, hDir_47, arithmeticIdentity_22]
  exact polynomialPadicAlgCl_2

theorem subringIdentityIdentity_86 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (k l : Fin 4) :
    pp D v a k l = v (a k) * v (a l) * v (subringIdentity D (a k) - subringIdentity D (a l)) ^ 7 / maxCoordinateValuation v a ^ 2 := by
  unfold pp
  rw [subringIdentityIdentity_86 D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]

theorem maxIdentity_249 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)

theorem arithmeticEqSubringIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h1 : v (subringIdentity D (a 2) - subringIdentity D (a 3)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)))
    (h2 : v (subringIdentity D (a 0) - subringIdentity D (a 1)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)))
    (h3 : v (a 0 * a 1 * (subringIdentity D (a 0) - subringIdentity D (a 1)) ^ 7) <
      v (a 1 * a 3 * (subringIdentity D (a 1) - subringIdentity D (a 3)) ^ 7))
    (h4 : v (a 2 * a 3 * (subringIdentity D (a 2) - subringIdentity D (a 3)) ^ 7) <
      v (a 1 * a 3 * (subringIdentity D (a 1) - subringIdentity D (a 3)) ^ 7)) :
    Arithmetic.LevelSeven.maxWronskianRatio D v a = smallerPairValuationRatio v a * v (subringIdentity D (a 1) - subringIdentity D (a 3)) ^ 7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (subringIdentity D (a 1) - subringIdentity D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN : maxCoordinateValuation v a = max P Q := by rw [maxIdentity_249, hP, hQ]
  have hAevalGtElim : Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have hM0Impl : max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hAevalGtElim) (le_max_right _ _))
  have inlInr : maxCoordinateValuation v a ≠ 0 := by rw [hN]; exact hM0Impl
  have hAddCommIdentity : v (subringIdentity D (a 1) - subringIdentity D (a 2)) = m := by
    rw [show subringIdentity D (a 1) - subringIdentity D (a 2) = (subringIdentity D (a 1) - subringIdentity D (a 3)) - (subringIdentity D (a 2) - subringIdentity D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have hLinearCombinationIdentity : v (subringIdentity D (a 0) - subringIdentity D (a 3)) = m := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 3) = (subringIdentity D (a 0) - subringIdentity D (a 1)) + (subringIdentity D (a 1) - subringIdentity D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have hLinearCombinationIdentity_2 : v (subringIdentity D (a 0) - subringIdentity D (a 2)) = m := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 2) = (subringIdentity D (a 0) - subringIdentity D (a 1)) + (subringIdentity D (a 1) - subringIdentity D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [hAddCommIdentity, ← hm]; exact h2), hAddCommIdentity]
  have hValuationBoundEqCardImageLe : v (subringIdentity D (a 2) - subringIdentity D (a 0)) = m := by rw [Valuation.map_sub_swap, hLinearCombinationIdentity_2]
  have hSubEqValuation_3 : v (subringIdentity D (a 3) - subringIdentity D (a 0)) = m := by rw [Valuation.map_sub_swap, hLinearCombinationIdentity]
  have hCardEqCardImageLe_4 : v (subringIdentity D (a 2) - subringIdentity D (a 1)) = m := by rw [Valuation.map_sub_swap, hAddCommIdentity]
  have hSubEqValuation_2 : v (subringIdentity D (a 3) - subringIdentity D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have subringInProof_89 : v (subringIdentity D (a 1) - subringIdentity D (a 0)) = v (subringIdentity D (a 0) - subringIdentity D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have hSubNeSubNeZero_3 : v (subringIdentity D (a 3) - subringIdentity D (a 2)) = v (subringIdentity D (a 2) - subringIdentity D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0 : v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1 : v (a 1) ≤ P := hP ▸ le_max_right _ _
  have q2Impl : v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have q3Impl : v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13 : v (a 1) * v (a 3) * m ^ 7 ≤ P * Q * m ^ 7 := mul_le_mul' (mul_le_mul' p1 q3Impl) le_rfl
  have hX : ∀ k l : Fin 4,
      v (a k) * v (a l) * v (subringIdentity D (a k) - subringIdentity D (a l)) ^ 7 ≤ P * Q * m ^ 7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [subringInProof_89, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [hSubNeSubNeZero_3, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [hLinearCombinationIdentity_2]; exact mul_le_mul' (mul_le_mul' p0 q2Impl) le_rfl)
      | (rw [hLinearCombinationIdentity]; exact mul_le_mul' (mul_le_mul' p0 q3Impl) le_rfl)
      | (rw [hAddCommIdentity]; exact mul_le_mul' (mul_le_mul' p1 q2Impl) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [hValuationBoundEqCardImageLe, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 q2Impl) le_rfl)
      | (rw [hSubEqValuation_3, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 q3Impl) le_rfl)
      | (rw [hCardEqCardImageLe_4, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 q2Impl) le_rfl)
      | (rw [hSubEqValuation_2, mul_comm (v (a 3))]; exact h13)
  have hscImpl : smallerPairValuationRatio v a * m ^ 7 = P * Q * m ^ 7 / maxCoordinateValuation v a ^ 2 := by
    unfold smallerPairValuationRatio
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, hscImpl]
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [subringIdentityIdentity_68 D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 inlInr))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [subringIdentityIdentity_68 D v a ha, hLinearCombinationIdentity_2, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [subringIdentityIdentity_68 D v a ha, hLinearCombinationIdentity, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [subringIdentityIdentity_68 D v a ha, hAddCommIdentity, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [subringIdentityIdentity_68 D v a ha, hm, ← hi, ← hj]

theorem subringIdentityStrictBound_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h01Impl : v (a 0) = v (a 1)) (h0ltImpl : v (a 0) < maxCoordinateValuation v a) (h2 : v (a 2) = maxCoordinateValuation v a)
    (h3 : v (a 3) = maxCoordinateValuation v a)
    (ht : Arithmetic.LevelSeven.pairedWronskianRatio D v a < smallerPairValuationRatio v a ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D v a) :
    v (subringIdentity D (a 2) - subringIdentity D (a 3)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)) ∧
    v (subringIdentity D (a 0) - subringIdentity D (a 1)) < v (subringIdentity D (a 1) - subringIdentity D (a 3)) ∧
    v (a 0 * a 1 * (subringIdentity D (a 0) - subringIdentity D (a 1)) ^ 7) <
      v (a 1 * a 3 * (subringIdentity D (a 1) - subringIdentity D (a 3)) ^ 7) ∧
    v (a 2 * a 3 * (subringIdentity D (a 2) - subringIdentity D (a 3)) ^ 7) <
      v (a 1 * a 3 * (subringIdentity D (a 1) - subringIdentity D (a 3)) ^ 7) := by
  have hpp := subringIdentityIdentity_68 D v a ha
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (subringIdentity D (a 1) - subringIdentity D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨E1Impl, hE1⟩ : ∃ E, v (subringIdentity D (a 0) - subringIdentity D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, hE2Impl⟩ : ∃ E, v (subringIdentity D (a 2) - subringIdentity D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at h0ltImpl h2 h3 hpp
  rw [hs] at h01Impl h0ltImpl
  have inlInr : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0 : s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have hNLeP : 0 < N := zero_lt_iff.2 inlInr
  have hscImpl : smallerPairValuationRatio v a = s / N := by
    unfold smallerPairValuationRatio
    rw [hs, ← h01Impl, h2, h3, max_self, max_self, min_eq_left h0ltImpl.le, hN]
  have hr1 : s / N ≤ 1 := (div_le_one₀ hNLeP).2 h0ltImpl.le
  have invPosCastPosLt : pp D v a 0 1 = (s / N) ^ 2 * E1Impl ^ 7 := by
    rw [hpp, hs, ← h01Impl, hE1]; field_simp
  have hLowerIdentity : pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have hNonnegativeEqLeMaxRight : pp D v a 2 3 = E2 ^ 7 := by
    rw [hpp, h2, h3, hE2Impl]; field_simp
  have hPowEqPowSucc_3 : pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max E1Impl E2) = μ := ⟨_, rfl⟩
  have addBound_13 : B ≤ μ := hμ ▸ le_max_left _ _
  have hSubEqMapSub : E1Impl ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hLeMaxRightIdentity_30 : E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hSubringIdentityEqBy_17 : v (subringIdentity D (a 1) - subringIdentity D (a 2)) ≤ μ := by
    rw [show subringIdentity D (a 1) - subringIdentity D (a 2) = (subringIdentity D (a 1) - subringIdentity D (a 3)) - (subringIdentity D (a 2) - subringIdentity D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ addBound_13) (hE2Impl ▸ hLeMaxRightIdentity_30))
  have hSubringIdentityEqBy_6 : v (subringIdentity D (a 0) - subringIdentity D (a 3)) ≤ μ := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 3) = (subringIdentity D (a 0) - subringIdentity D (a 1)) + (subringIdentity D (a 1) - subringIdentity D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (hE1 ▸ hSubEqMapSub) (hB ▸ addBound_13))
  have hSubringIdentityEqBy_18 : v (subringIdentity D (a 0) - subringIdentity D (a 2)) ≤ μ := by
    rw [show subringIdentity D (a 0) - subringIdentity D (a 2) = (subringIdentity D (a 0) - subringIdentity D (a 1)) + (subringIdentity D (a 1) - subringIdentity D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (hE1 ▸ hSubEqMapSub) hSubringIdentityEqBy_17)
  have hSubringIdentityEqAddBound : v (subringIdentity D (a 1) - subringIdentity D (a 3)) ≤ μ := hB ▸ addBound_13
  have cr : ∀ k l : Fin 4, v (a k) * v (a l) = s * N →
      pp D v a k l = s / N * v (subringIdentity D (a k) - subringIdentity D (a l)) ^ 7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have hMulIdentity_75 : ∀ k l : Fin 4, v (subringIdentity D (a k) - subringIdentity D (a l)) ≤ μ → v (a k) * v (a l) = s * N →
      pp D v a k l ≤ max (Arithmetic.LevelSeven.pairedWronskianRatio D v a) (s / N * μ ^ 7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have hMulIdentity_499 : ∀ k l : Fin 4, v (subringIdentity D (a l) - subringIdentity D (a k)) ≤ μ → v (a l) * v (a k) = s * N →
      pp D v a k l ≤ max (Arithmetic.LevelSeven.pairedWronskianRatio D v a) (s / N * μ ^ 7) := by
    intro k l z e
    exact hMulIdentity_75 k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have hPowEqLinearCombination : v (a 0) * v (a 2) = s * N := by rw [hs, h2]
  have hMulIdentity_32 : v (a 0) * v (a 3) = s * N := by rw [hs, h3]
  have e12Impl : v (a 1) * v (a 2) = s * N := by rw [← h01Impl, h2]
  have hAddEqValuation : v (a 1) * v (a 3) = s * N := by rw [← h01Impl, h3]
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D v a ≤ max (Arithmetic.LevelSeven.pairedWronskianRatio D v a) (s / N * μ ^ 7) := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [hLowerIdentity]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [hPowEqPowSucc_3]; exact le_max_of_le_left (le_max_right _ _))
      | exact hMulIdentity_75 0 2 hSubringIdentityEqBy_18 hPowEqLinearCombination
      | exact hMulIdentity_75 0 3 hSubringIdentityEqBy_6 hMulIdentity_32
      | exact hMulIdentity_75 1 2 hSubringIdentityEqBy_17 e12Impl
      | exact hMulIdentity_75 1 3 hSubringIdentityEqAddBound hAddEqValuation
      | exact hMulIdentity_499 2 0 hSubringIdentityEqBy_18 hPowEqLinearCombination
      | exact hMulIdentity_499 3 0 hSubringIdentityEqBy_6 hMulIdentity_32
      | exact hMulIdentity_499 2 1 hSubringIdentityEqBy_17 e12Impl
      | exact hMulIdentity_499 3 1 hSubringIdentityEqAddBound hAddEqValuation
  have hsq : (s / N) ^ 2 ≤ 1 := pow_le_one₀ zero_le hr1
  have hArithmeticIdentity_36 : Arithmetic.LevelSeven.pairedWronskianRatio D v a < Arithmetic.LevelSeven.maxWronskianRatio D v a :=
    ht.trans_le (by rw [hscImpl]; exact mul_le_of_le_one_left zero_le hsq)
  have hPowEqPowPos_14 : Arithmetic.LevelSeven.maxWronskianRatio D v a ≤ s / N * μ ^ 7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (hArithmeticIdentity_36.trans_le h) (lt_irrefl _)
    · exact h
  have hnn : Arithmetic.LevelSeven.pairedWronskianRatio D v a < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    calc Arithmetic.LevelSeven.pairedWronskianRatio D v a < smallerPairValuationRatio v a ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D v a := ht
      _ ≤ (s / N) ^ 2 * (s / N * μ ^ 7) := by rw [hscImpl]; exact mul_le_mul' le_rfl hPowEqPowPos_14
  have h23 : E2 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← hNonnegativeEqLeMaxRight]; exact (le_max_right _ _).trans_lt hnn
  have hMapDivIdentity : (s / N) ^ 2 * E1Impl ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← invPosCastPosLt]; exact (le_max_left _ _).trans_lt hnn
  have hPowLeMax : E1Impl ^ 7 < s / N * μ ^ 7 := lt_of_mul_lt_mul_left' hMapDivIdentity
  have hPowBound_132 : E2 ^ 7 < s / N * μ ^ 7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have hDir_22 : E1Impl < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (hPowLeMax.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hDir_29 : E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (hPowBound_132.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB : μ = B := by
    rcases le_total B (max E1Impl E2) with h | h
    · have hm : max E1Impl E2 < μ := max_lt hDir_22 hDir_29
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at hDir_22 hDir_29 hPowBound_132
  refine ⟨by rw [hE2Impl, hB]; exact hDir_29, by rw [hE1, hB]; exact hDir_22, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← h01Impl, hE1, h3, hB]
    calc s * s * E1Impl ^ 7 < s * s * B ^ 7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hDir_22 zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s * N * B ^ 7 := mul_le_mul' (mul_le_mul' le_rfl h0ltImpl.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hE2Impl, h2, h3, ← h01Impl, hB]
    calc N * N * E2 ^ 7 < N * N * (s / N * B ^ 7) :=
          mul_lt_mul_of_pos_left hPowBound_132 (zero_lt_iff.2 (mul_ne_zero inlInr inlInr))
      _ = s * N * B ^ 7 := by field_simp

theorem arithmeticEqSubringIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4))
    (ht : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < smallerPairValuationRatio S.finsuppStrictBound (u ∘ σ) ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
    (hx : AlgebraMapCondition_29 K S.finsuppStrictBound u σ) (d : S.Dir) :
    Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) (u ∘ σ) = smallerPairValuationRatio (S.w d) (u ∘ σ) * S.w d (subringIdentity D (u (σ 1) / u (σ 3))) ^ 7 := by
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => aevalElim_16.ne (σ k)
  obtain ⟨h2, h3, -⟩ := addIdentity_702 D u aevalElim_16 S.finsuppStrictBound σ hx
  obtain ⟨h01Impl, h0ltImpl, -⟩ := hx
  have hn : maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := unfoldLeAntisymmEq_19 S.finsuppStrictBound u σ
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := subringIdentityStrictBound_13 D S.finsuppStrictBound (u ∘ σ) ha h01Impl
    (by rw [hn]; exact h0ltImpl) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [subringIdentityIdentity_86 D (aevalElim_16.ne (σ 1)) (aevalElim_16.ne (σ 3))]
  exact arithmeticEqSubringIdentity_3 D (S.w d) (u ∘ σ) ha (eqOrNeZeroLtIffLt S d c1) (eqOrNeZeroLtIffLt S d c2)
    (eqOrNeZeroLtIffLt S d c3Impl) (eqOrNeZeroLtIffLt S d ofNatCond)

end primrecSuccEqZero_81


theorem primrecSuccEqZero_81 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ) :
    ∀ d, primrecSucc ((C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0 := by
  have hu : ∀ k, u k ≠ 0 := aevalElim_16.ne
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => aevalElim_16.ne (σ k)
  have ht : ∀ y : C.V, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound (u ∘ σ) <
      smallerPairValuationRatio (C.S y).finsuppStrictBound (u ∘ σ) ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := hlowImpl y
    exact primrecSuccEqZero_81.arithmeticStrictBound_20 hG u aevalElim_16 (C.S y).finsuppStrictBound (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).subgroupEquivIdentity hq hl σ (hz y)
  choose g hg0 hgcImpl using fun y => primrecSuccEqZero_81.gNeMonicCondition (C.S y) (u ∘ σ) ha (ht y)
  have key : ∀ (w : Valuation F Γ) (i j : Fin 4), primrecSuccEqZero_81.MonicCondition D w (u ∘ σ) i j →
      smallerPairValuationRatio w (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = w ((subringIdentity D ((u ∘ σ) i / (u ∘ σ) j) ^ 7)⁻¹) := by
    intro w i j h
    rw [primrecSuccEqZero_81.arithmeticEqSubringIdentity D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (primrecSuccEqZero_81.valueNeZero_525 w _ ha), one_div]
  let val : (Σ y, (C.S y).Dir) → Γ := fun e =>
    smallerPairValuationRatio ((C.S e.1).w e.2) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S e.1).w e.2) (u ∘ σ)
  have hG0Impl : ∀ y, (g y ^ 7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have hvalImpl : ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y ^ 7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := hgcImpl y d
    show smallerPairValuationRatio ((C.S y).w d) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1 : ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _ : ℝ => True) (logLeNatAbs (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨y, d'⟩) = logLeNatAbs (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨y, d'⟩)) → ∀ d', primrecSucc (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [hvalImpl]; exact (Valuation.ne_zero_iff _).2 (hG0Impl y)
    · rw [hvalImpl, hvalImpl, (C.S y).size, (C.S y).size]
    · rw [hvalImpl]
      exact primrecSuccEqZero_81.valueEqZero_106 (f := fun d'' => primrecSucc ((C.S y).w d'' ((g y ^ 7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [hvalImpl] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      logLeNatAbs (val e') = logLeNatAbs (val e) - l * primrecSucc (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := hgcImpl e.1 e.2
    have hom : subringIdentity D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (subringIdentity D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := primrecSuccEqZero_81.monicCondition_4 u hu C σ he i j hc hom
    have matrixInProof_91 : val e = (C.S e.1).w e.2 ((subringIdentity D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((subringIdentity D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (primrecSuccEqZero_81.subringIdentityMembership_8 D u (σ i) (σ j) _ _)).2.1
    have n1 : (C.S e.1).w e.2 (subringIdentity D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have n2Impl : (C.S e'.1).w e'.2 (subringIdentity D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [matrixInProof_91, ve', map_inv₀, map_inv₀, map_pow, map_pow, primrecSuccEqZero_81.mulBoundInvNeZeroEq (pow_ne_zero _ n1),
      primrecSuccEqZero_81.mulBoundInvNeZeroEq (pow_ne_zero _ n2Impl), primrecSuccEqZero_81.primrecSuccIdentity_173 (pow_ne_zero _ n1),
      primrecSuccEqZero_81.powEqMul_58 n1, primrecSuccEqZero_81.powEqMul_58 n2Impl, primrecSuccEqZero_81.primrecSuccIdentity_156 n1, hlg]
    push_cast; ring
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e) := by
    intro e
    by_cases hE : ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (primrecSuccEqZero_81.primrecSuccNonneg_59 hG K F D u aevalElim_16 hplImpl B hB C hT σ e.1 e.2 hE
        (primrecSuccEqZero_81.levelSevenSmall_2 hG K F D u aevalElim_16 B C hT e.1 e.2)
        (primrecSuccEqZero_81.arithmeticStrictBound (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := primrecSuccEqZero_81.dirInProof_6 C aevalElim_16 hB x
  obtain ⟨Y, hY0Impl, hEdge_8, hY⟩ := primrecSuccEqZero_81.yNePrimrecSucc_2 C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [hvalImpl]; exact (Valuation.ne_zero_iff _).2 (hG0Impl x)) trivial
  intro d
  have hH := primrecSuccEqZero_81.arithmeticEqSubringIdentity_5 (C.S x) u aevalElim_16 σ (ht x) hx d
  have hValuationPolynomial : val ⟨x, d⟩ = ((C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3))) ^ 7)⁻¹ := by
    show smallerPairValuationRatio ((C.S x).w d) (u ∘ σ) / Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (primrecSuccEqZero_81.valueNeZero_525 _ _ ha), one_div]
  have hIndepEqMono := hY ⟨x, d⟩
  rw [hValuationPolynomial] at hIndepEqMono
  have ho : (C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at hIndepEqMono; exact hY0Impl hIndepEqMono.symm
  have subgroupZMod_3 : primrecSucc ((C.S x).w d (subringIdentity D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg primrecSucc hIndepEqMono
    rw [hEdge_8, primrecSuccEqZero_81.primrecSuccIdentity_173 (pow_ne_zero _ ho), primrecSuccEqZero_81.primrecSuccIdentity_156 ho] at this
    omega
  have complexInProof_10 : (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (aevalElim_16.off _ _ (σ.injective.ne (by decide))) (aevalElim_16.ne _))
  have hA := primrecSuccEqZero_107 hG K F D u aevalElim_16 B C hT σ hz hlowImpl x hx d
  rw [Valuation.map_mul, map_pow, map_pow, primrecSuccIdentity (pow_ne_zero _ ho) (pow_ne_zero _ complexInProof_10),
    primrecSuccEqZero_81.primrecSuccIdentity_156 ho, primrecSuccEqZero_81.primrecSuccIdentity_156 complexInProof_10, subgroupZMod_3] at hA
  omega

theorem primrecSuccIdentity_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (σ : Perm (Fin 4))
    (hx : AlgebraMapCondition_29 K S.finsuppStrictBound u σ) (isNonarchimedeanFactorial : K)
    (hka : S.finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1) (d : S.Dir) :
    primrecSucc (S.w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1)) = primrecSucc (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := algebraMapIdentity_476 D u aevalElim_16 S.finsuppStrictBound σ hx isNonarchimedeanFactorial hka
  have hMulEqMulPos_5 : isNonarchimedeanFactorial ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk0Impl : algebraMap K F isNonarchimedeanFactorial ≠ 0 := (_root_.map_ne_zero _).2 hMulEqMulPos_5
  have hu3 : u (σ 3) ≠ 0 := aevalElim_16.ne (σ 3)
  have hu0 : u (σ 0) ≠ 0 := aevalElim_16.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := aevalElim_16.ne (σ 1)
  have h1 : S.finsuppStrictBound (u (σ 1) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e : u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3))) +
        ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) := by
    field_simp; ring
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)))) := by
    refine eqOrNeZeroLtIffLt S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2 : u (σ 1) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) =
      u (σ 1) / u (σ 3) * algebraMap K F isNonarchimedeanFactorial⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1 : S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2 : S.w d (algebraMap K F isNonarchimedeanFactorial⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (inv_ne_zero hMulEqMulPos_5))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    primrecSuccIdentity hn1 hn2, S.const, add_zero]

theorem primrecSuccIdentity_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (σ : Perm (Fin 4))
    (hx : AlgebraMapCondition_29 K S.finsuppStrictBound u σ) (d : S.Dir) :
    primrecSucc (S.w d (u (σ 0) / u (σ 2))) = primrecSucc (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, h01Impl⟩ := addIdentity_702 D u aevalElim_16 S.finsuppStrictBound σ hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := aevalElim_16.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have n2Impl : u (σ 2) ≠ 0 := aevalElim_16.ne _
  have toNNRealSubmodule : u (σ 3) ≠ 0 := aevalElim_16.ne _
  have e : u (σ 2) / u (σ 3) = -1 + -((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have hlt0 : S.finsuppStrictBound (-((u (σ 0) + u (σ 1)) / u (σ 3))) < S.finsuppStrictBound (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, h01Impl, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 toNNRealSubmodule) |>.trans_eq h3)).2 hx.2.1
  have hw : S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (eqOrNeZeroLtIffLt S d hlt0), Valuation.map_neg,
      Valuation.map_one]
  have e2 : u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]

theorem primrecSuccIdentity_122 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (σ : Perm (Fin 4)) (isNonarchimedeanFactorial : K)
    (hka : S.finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1) (d : S.Dir) :
    primrecSucc (S.w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)))) = primrecSucc (S.w d (u (σ 0) / u (σ 3))) := by
  have hMulEqMulPos_5 : isNonarchimedeanFactorial ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk : algebraMap K F isNonarchimedeanFactorial ≠ 0 := (_root_.map_ne_zero _).2 hMulEqMulPos_5
  by_cases h0 : u (σ 0) = 0
  · simp [h0]
  by_cases h3 : u (σ 3) = 0
  · simp [h3]
  have e : u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) * algebraMap K F isNonarchimedeanFactorial := by
    field_simp
  rw [e, Valuation.map_mul, primrecSuccIdentity, S.const d isNonarchimedeanFactorial, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk

theorem primrecSuccIdentity_136 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : primrecSucc (w (a / b)) = primrecSucc (w a) - primrecSucc (w b) := by
  have h := primrecSuccIdentity ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega

theorem addEqZero_21 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
  have h := aevalElim_16.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h

theorem arithmeticLevelSeven_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans aevalElim_16.eq
  ne i := aevalElim_16.ne (σ i)
  off i j h := aevalElim_16.off (σ i) (σ j) (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := aevalElim_16.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem arithmeticBound_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [dirEq] using h

theorem addStrictBound_15 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hz : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
    (h01Impl : S.finsuppStrictBound (u (σ 0)) ≤ S.finsuppStrictBound (u (σ 1)))
    (hs : S.finsuppStrictBound (u (σ 0) + u (σ 1)) = S.finsuppStrictBound (u (σ 1))) :
    S.finsuppStrictBound (u (σ 0) + u (σ 1)) < S.finsuppStrictBound (u (σ 3)) := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hSBound_9 := arithmeticLevelSeven_8 aevalElim_16 σ
  have hR := (hG.1.2.1 K F D u aevalElim_16 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hf).2.1 σ
  have hLogEqLogNonneg_14 : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ * τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) hSBound_9 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hf hLogEqLogNonneg_14
    (lt_of_lt_of_le hz (arithmeticBound_20 D S.finsuppStrictBound u σ))
  have valuationAlgebraMap_5 : ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have hscImpl := (hT.2.1 valuationAlgebraMap_5).1
  unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio at hscImpl
  simp only [Function.comp_apply, unfoldLeAntisymmEq_19] at hscImpl
  have hN : 0 < maxCoordinateValuation S.finsuppStrictBound u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (aevalElim_16.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at hscImpl
  have hsum := addEqZero_21 aevalElim_16 σ
  have e2 : u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) := by linear_combination hsum
  have epsInProof_12 : u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) := by linear_combination hsum
  by_contra hgeImpl
  push_neg at hgeImpl
  have a3 : S.finsuppStrictBound (u (σ 3)) ≤ S.finsuppStrictBound (u (σ 1)) := hs ▸ hgeImpl
  have a2 : S.finsuppStrictBound (u (σ 2)) ≤ S.finsuppStrictBound (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have hallImpl : ∀ j, S.finsuppStrictBound (u (σ j)) ≤ S.finsuppStrictBound (u (σ 1)) := by
    intro j
    fin_cases j
    · exact h01Impl
    · exact le_rfl
    · exact a2
    · exact a3
  have hNle : maxCoordinateValuation S.finsuppStrictBound u ≤ S.finsuppStrictBound (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact hallImpl j
  rw [max_eq_right h01Impl, min_lt_iff] at hscImpl
  rcases hscImpl with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h hNle)
  · have h' : S.finsuppStrictBound (u (σ 2) + u (σ 3)) < S.finsuppStrictBound (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h hNle)
    rw [epsInProof_12, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'

theorem addStrictBound_33 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hz : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
    (h : S.finsuppStrictBound (u (σ 0)) < S.finsuppStrictBound (u (σ 1))) (d : S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0) + u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨eqOrNeZeroLtIffLt S d h, eqOrNeZeroLtIffLt S d (addStrictBound_15 hG K F D u aevalElim_16 S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩

theorem mapDivDivSelf (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hz : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
    (heq : S.finsuppStrictBound (u (σ 0)) = S.finsuppStrictBound (u (σ 1))) (e : S.Dir)
    (he : S.w e (u (σ 0)) < S.w e (u (σ 1))) : AlgebraMapCondition_29 K S.finsuppStrictBound u σ := by
  have h1 := aevalElim_16.ne (σ 1)
  have hg1 : S.finsuppStrictBound (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have hgeImpl : S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc : ∀ c : K, ¬ S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have hAlgebraMapNeValuation_2 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (show S.finsuppStrictBound (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.finsuppStrictBound (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0 : algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at hAlgebraMapNeValuation_2
      exact zero_ne_one hAlgebraMapNeValuation_2
    have qIdentity : S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := eqOrNeZeroLtIffLt S e (show S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < S.finsuppStrictBound 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt : S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ hgeImpl qIdentity
    have honeImpl : S.w e (algebraMap K F c) = 1 :=
      aEqB_8 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, hAlgebraMapNeValuation_2]) (by rw [S.const, normRightCongrRight])
    exact ne_of_lt hlt honeImpl
  have hsum : S.finsuppStrictBound (u (σ 0) + u (σ 1)) = S.finsuppStrictBound (u (σ 1)) := by
    have e1 : u (σ 0) + u (σ 1) = (u (σ 0) / u (σ 1) + 1) * u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.finsuppStrictBound (u (σ 0) / u (σ 1) + 1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := addStrictBound_15 hG K F D u aevalElim_16 S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ _))

theorem addStrictBound_26 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ) (d : (C.S x).Dir)
    (hpos : 0 < primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0) + u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, valuationIdentity_252, hbe⟩ := addIdentity_702 D u aevalElim_16 (C.S x).finsuppStrictBound σ hx
  have distCone := primrecSuccEqZero_81 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl x hx d
  have h3 := aevalElim_16.ne (σ 3)
  have hs0 : u (σ 0) + u (σ 1) ≠ 0 := aevalElim_16.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, eqOrNeZeroLtIffLt (C.S x) d (by rw [hbe, valuationIdentity_252]; exact hx.2.1)⟩
  have hw0 : (C.S x).finsuppStrictBound (u (σ 0) / u (σ 3)) = (C.S x).finsuppStrictBound ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab : (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [primrecSuccIff ((Valuation.ne_zero_iff _).2 (div_ne_zero (aevalElim_16.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [distCone]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1 : (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0) + u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab

theorem edgePushNegLt (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (B : Set F) (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hminImpl : ∀ y, AlgebraMapCondition_29 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (y z : C.V)
    (f : (C.S y).Dir) (e' : (C.S z).Dir) (hE : C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy : C.height z < C.height y) (hyx : C.height y ≤ C.height x)
    (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).finsuppStrictBound (u (σ 0)) < (C.S z).finsuppStrictBound (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (unfoldMemAppendLeftMem D u aevalElim_16.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := aevalElim_16.ne (σ 0)
  have hz1Impl : (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).finsuppStrictBound (u (σ 0))) ((C.S z).finsuppStrictBound (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := hlowImpl z
    have hb := mapDivDivSelf hG K F D u aevalElim_16 (C.S z) σ q0 hf hl (hz z) h e' hz1Impl
    have := hminImpl z hb
    omega
  · exact absurd hz1Impl (not_lt.2 (eqOrNeZeroLtIffLt (C.S z) e' h).le)

theorem primrecSuccDivisibility_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (k : Fin 4 → ℕ) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (y : C.V) (f : (C.S y).Dir) (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2 : (C.S y).w f (u (σ 0) + u (σ 1)) < (C.S y).w f (u (σ 3)))
    (hend : ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0) : ℤ) ∣ primrecSucc ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [primrecSuccIdentity_136 _ (aevalElim_16.ne _) (aevalElim_16.ne _)]
  rcases (C.kinds y f).resolve_left hend with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, primrecSucc ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm : u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := primrecSuccIdentity ((Valuation.ne_zero_iff ((C.S y).w f)).2 (aevalElim_16.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (aevalElim_16.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (aevalElim_16.ne i), Valuation.map_one, normRightCongrRight] at c
      omega
    rw [h0, h0]
    simp
  · have hd := hdivImpl y f hE (σ 0)
    have e1 : (C.S y).w f (u (σ 0) + u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1 : (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2 : (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) by
        linear_combination addEqZero_21 aevalElim_16 σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have hallImpl : ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN : maxCoordinateValuation ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact hallImpl j
    unfold Arithmetic.LevelSeven.valuationIdentity at hd
    rw [hN] at hd
    exact hd

theorem primrecSuccDivisibility (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ)
    (hminImpl : ∀ y, AlgebraMapCondition_29 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (isNonarchimedeanFactorial : K)
    (hka : (C.S x).finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.evalInProof_2 x)
    (hpos : 0 < primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : BelowInProof C x d e)
    (hend : ¬ ∃ e', C.Edge e e') :
    (k (σ 0) : ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key : ∀ e, BelowInProof C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0) + u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨addStrictBound_26 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl : z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have hvImpl := edgePushNegLt hG K F D u aevalElim_16 B C σ hz hlowImpl x hminImpl y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := hlowImpl z
      exact ⟨addStrictBound_33 hG K F D u aevalElim_16 (C.S z) σ q0 hf hl (hz z) hvImpl g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact primrecSuccDivisibility_3 D u aevalElim_16 B hB C k hdivImpl σ y f h1 h2 hend

theorem subringIdentityIdentity_37 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem unfoldInvDivEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    subringIdentityIdentity_37 D _ (div_ne_zero (hu i) (hu j)),
    show u j * u i * (-subringIdentity D (u i / u j)) ^ 7 = -(u i * u j * subringIdentity D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem arithmeticIdentity_21 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ((σ * swap 0 1 : Perm (Fin 4)) : Fin 4 → Fin 4)) =
      Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [dirEq, dirEq, dirEq, dirEq]
  have h0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [unfoldInvDivEq_4 D w u hu (σ 1) (σ 0)]

theorem swapInProof_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hx : AlgebraMapCondition_29 K w u σ) :
    AlgebraMapCondition_29 K w u (σ * swap 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  refine ⟨by rw [e0, e1, h1], by rw [e0, ← h1]; exact h2, fun c hc => ?_⟩
  rw [e0, e1] at hc
  have n1 : u (σ 1) ≠ 0 := fun z => h3 0 (by simp [z])
  have n0 : u (σ 0) ≠ 0 := fun z => h3 0 (by simp [z])
  have hr : w (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hr' : w (u (σ 1) / u (σ 0)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have algebraMapInProof_149 : w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at algebraMapInProof_149; exact zero_ne_one algebraMapInProof_149
  apply h3 c⁻¹
  have key : u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1) * (algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, algebraMapInProof_149]
  simpa using hc

theorem primrecSuccDivisibility_6 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ)
    (hminImpl : ∀ y, AlgebraMapCondition_29 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (isNonarchimedeanFactorial : K)
    (hka : (C.S x).finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.evalInProof_2 x)
    (hpos : 0 < primrecSucc ((C.S x).w d (u (σ 1) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : BelowInProof C x d e)
    (hend : ¬ ∃ e', C.Edge e e') :
    (k (σ 1) : ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu : ∀ i, u i ≠ 0 := aevalElim_16.ne
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have e3Impl : (σ * swap 0 1 : Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h := primrecSuccDivisibility hG K F D u aevalElim_16 hplImpl B hB C hT k hodd hdivImpl (σ * swap 0 1)
    (fun y => by rw [arithmeticIdentity_21 D _ u hu σ]; exact hz y) hlowImpl x
    (swapInProof_6 _ u σ hx)
    (fun y hy => hminImpl y (by
      have := swapInProof_6 _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) isNonarchimedeanFactorial
    (by rw [e0, e1, e3Impl, add_comm]; exact hka) d hd (by rw [e0, e3Impl]; exact hpos) e he hend
  rw [e0, e3Impl] at h
  exact h

theorem primrecSuccIdentity_49 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : primrecSucc (w (a / b)) = primrecSucc (w a) - primrecSucc (w b) := by
  have hab : w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := primrecSuccIdentity hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega

theorem addIdentityOffEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (σ : Perm (Fin 4)) (hx : AlgebraMapCondition_29 K S.finsuppStrictBound u σ) (d : S.Dir)
    (hb : primrecSucc (S.w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0)
    (hneg : primrecSucc (S.w d (u (σ 0) / u (σ 3))) < 0) : S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := addIdentity_702 D u aevalElim_16 S.finsuppStrictBound σ hx
  have h0 := aevalElim_16.ne (σ 0)
  have h3 := aevalElim_16.ne (σ 3)
  have hs := aevalElim_16.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0 : (u (σ 0) + u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg : logLeNatAbs (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), valueEqZero_15]
  have subgroupZMod_3 : 0 < primrecSucc (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    have e : (u (σ 0) + u (σ 1)) / u (σ 0) =
        ((u (σ 0) + u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, primrecSuccIdentity_49 _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / u (σ 0)) < 1 := by
    rw [primrecSuccIff ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, valueEqZero_15, normRightCongrRight]
    exact .inr ⟨hlg, subgroupZMod_3⟩
  have e1 : u (σ 1) / u (σ 0) = -(1 + -((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw : S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm

theorem valuationNeZeroIffEq_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : S.finsuppStrictBound a = S.finsuppStrictBound b) (c : K) (hc : S.finsuppStrictBound (a / b - algebraMap K F c) < 1) (d : S.Dir) :
    S.w d a = S.w d b := by
  have hwb : S.finsuppStrictBound b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : S.finsuppStrictBound (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have algebraMapInProof_149 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
    have hsub : S.finsuppStrictBound (algebraMap K F c - a / b) < S.finsuppStrictBound (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0 : algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at algebraMapInProof_149; exact zero_ne_one algebraMapInProof_149
  have hcd : S.w d (algebraMap K F c) = 1 := by
    refine aEqB_8 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, algebraMapInProof_149]
    · rw [S.const, normRightCongrRight]
  have hlt : S.w d (a / b - algebraMap K F c) < 1 := by
    have := eqOrNeZeroLtIffLt S d (show S.finsuppStrictBound (a / b - algebraMap K F c) < S.finsuppStrictBound 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq : S.w d (a / b) = 1 := by
    have hsub : S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq

theorem arithmeticIdentity_51 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [arithmeticLevelSeven_6.dirEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [arithmeticLevelSeven_6.dirEq] using h

theorem algebraMapLtOne_13 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) (σ : Perm (Fin 4))
    (hz : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (q0 : F → F)
    (hfr : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnb : ¬ AlgebraMapCondition_29 K S.finsuppStrictBound u σ)
    (heq : S.finsuppStrictBound (u (σ 0)) = S.finsuppStrictBound (u (σ 1))) :
    ∃ c : K, S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc : ∀ c : K, ¬ S.finsuppStrictBound (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := aevalElim_16.ne
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have h0 : S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have hkeyImpl : ¬ S.finsuppStrictBound (u (σ 0) + u (σ 1)) < S.finsuppStrictBound (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := aevalElim_16.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA : max (S.finsuppStrictBound (u (σ 2))) (S.finsuppStrictBound (u (σ 3))) < maxCoordinateValuation S.finsuppStrictBound u
  · apply hkeyImpl
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.finsuppStrictBound (u (σ 2))) (S.finsuppStrictBound (u (σ 3))) = maxCoordinateValuation S.finsuppStrictBound u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have hscImpl : smallerPairValuationRatio S.finsuppStrictBound (u ∘ σ) = 1 := by
      unfold smallerPairValuationRatio
      rw [arithmeticLevelSeven_6.unfoldLeAntisymmEq_19]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self inlInr]
    have hArithmeticIdentity_14 : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans aevalElim_16.eq
        ne := fun _ => aevalElim_16.ne _
        off := fun _ _ h => aevalElim_16.off _ _ (σ.injective.ne h)
        atTopAlgebraMap := have ⟨i, j, h⟩ := aevalElim_16.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
    have hCardLeR := (hG.1.2.1 K F D u aevalElim_16 S.finsuppStrictBound S.δ0 q0 hsmImpl S.subgroupEquivIdentity hfr).2.1 σ
    have hSubmoduleConditionEqBy_3 : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [hCardLeR]
      exact hlowImpl (σ * σ') E hE
    have subringInProof_506 : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) := by
      rw [arithmeticIdentity_51]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) hArithmeticIdentity_14 S.finsuppStrictBound S.δ0 q0 hsmImpl S.subgroupEquivIdentity hfr hSubmoduleConditionEqBy_3 subringInProof_506
    by_cases hn : CondSuccCondition D S.finsuppStrictBound (u ∘ σ)
    · exact hkeyImpl hn.2.1
    · have := (hnN hn).1
      rw [hscImpl] at this
      exact lt_irrefl _ this

theorem primrecSuccIdentity_207 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ h) h, ih]; push_cast; ring

namespace primrecSuccDivisibility_5

theorem arithmeticIdentity_18 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B : Set F)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u = Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := eqOrNeZeroLtIffLt (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have memComplSingletonIff : (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, hFinrankIdentity_16, -⟩ := hlowImpl y
  have hn0Impl := (hG.1.2.1 K F D u aevalElim_16 _ _ _ memComplSingletonIff (C.S y).subgroupEquivIdentity hFinrankIdentity_16).1
  have hnd := (hG.1.2.1 K F D u aevalElim_16 _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.levelSeven y
  have hlg := hG.1.2.2.1 K F D u aevalElim_16 (C.S y) q0 (C.q y) ⟨t, ht⟩ hFinrankIdentity_16 (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u aevalElim_16 (C.S y).finsuppStrictBound (C.S y).finsuppStrictBound
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have hflatImpl : primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine aEqB_8 hnd hn0Impl hlg ?_
  rw [hflatImpl, hg, (C.S y).hPrimrecSuccEqZero]

theorem unfoldPowLePowLeftLe_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {E E' : F} (h : w E ≤ w E') : isUnitIffEval w v E ≤ isUnitIffEval w v E' := by
  unfold isUnitIffEval
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl

theorem permEquivEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {π π' : Perm (Fin 4)} (h : π 0 = π' 0) (E : F) : isUnitIffEval w (u ∘ π) E = isUnitIffEval w (u ∘ π') E := by
  have hp : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold isUnitIffEval
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]

theorem valuationMapOne (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B : Set F)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2 : (C.S y).w d 2 < 1 := by
    have h := eqOrNeZeroLtIffLt (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨hAevalDistinct_5, hDir_51, -⟩ := hG.1.2.1 K F D u aevalElim_16 _ _ _ h2 hap hfr
  have hA := arithmeticIdentity_18 hG K F D u aevalElim_16 B C hT hlowImpl y d
  obtain ⟨Y, -, hY, hIndepIdentity⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold normedFieldEqNorm at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have hByIdentity_239 : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans aevalElim_16.eq
      ne := fun _ => aevalElim_16.ne _
      off := fun _ _ h => aevalElim_16.off _ _ (ch.1.injective.ne h)
      atTopAlgebraMap := have ⟨i, j, h⟩ := aevalElim_16.atTopAlgebraMap
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have hNlt := (hG.1.2.2.2.1 K F D (u ∘ ch.1) hByIdentity_239 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := hNlt.2 (ch.1⁻¹ * σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e : (u ∘ ch.1) ∘ (ch.1⁻¹ * σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [hDir_51] at hdiff
  rw [permEquivEq _ u hc.1] at hY hdiff
  have hwE : (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have hR0Impl : (0 : Γ) < Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 hAevalDistinct_5
  have hsmImpl : (C.S y).w d 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u <
      Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left hR0Impl (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at hwE
    exact lt_of_le_of_lt (unfoldPowLePowLeftLe_2 _ _ hwE) (lt_of_le_of_lt hdiff hsmImpl)
  · rw [max_eq_left hm] at hwE
    exact lt_of_le_of_lt (unfoldPowLePowLeftLe_2 _ _ hwE) (lt_of_le_of_lt hY (hA ▸ hIndepIdentity))

theorem arithmeticIffSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : u 0 ≠ 0) (i j k l : Fin 4) :
    Arithmetic.LevelSeven.pp D w u i j < Arithmetic.LevelSeven.pp D w u k l ↔
      w (u i * u j * subringIdentity D (u i / u j) ^ 7) < w (u k * u l * subringIdentity D (u k / u l) ^ 7) := by
  have h0 : 0 < maxCoordinateValuation w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold Arithmetic.LevelSeven.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)

theorem arithmeticStrictBound_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : u 0 ≠ 0) (S : DualNumberInProof 2 K F D) (i j : Fin 4)
    (h : Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    Arithmetic.LevelSeven.pp D (S.w d) u i j < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2
  have h1 : Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j < Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 := by
    rw [← hc]; exact h
  rw [arithmeticIffSubringIdentity D _ u hu] at h1
  have h2 := (arithmeticIffSubringIdentity D (S.w d) u hu i j c.1 c.2).2 (eqOrNeZeroLtIffLt S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem arithmeticStrictBound_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (σ : Perm (Fin 4)) (hz : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  have hu := aevalElim_16.ne 0
  have key : ∀ w : Valuation F Γ, Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) =
      max (Arithmetic.LevelSeven.pp D w u (σ 0) (σ 1)) (Arithmetic.LevelSeven.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio; rw [dirEq, dirEq]
  rw [key] at hz ⊢
  exact max_lt (arithmeticStrictBound_10 D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (arithmeticStrictBound_10 D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)

theorem primrecSuccNonneg_53 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (B : Set F)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (σ : Perm (Fin 4)) (y : C.V) (d : (C.S y).Dir)
    (hE : ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ primrecSucc (smallerPairValuationRatio ((C.S y).w d) (u ∘ σ)) := by
  have hu : ∀ i, u i ≠ 0 := aevalElim_16.ne
  obtain ⟨v, hvImpl, -, -, -, hRangeEqBy_2⟩ := hE
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun i => (C.S y).w d ((u ∘ σ) i))
  have hk : ∃ k, min (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) = (C.S y).w d ((u ∘ σ) k) := by
    rcases min_choice (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) with h | h <;> rw [h]
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  have hscImpl : smallerPairValuationRatio ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold smallerPairValuationRatio maxCoordinateValuation
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := lcmBound.unfoldMemAppendLeftMem D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨subgroupZMod_3, hle⟩ := hRangeEqBy_2 _ hmem
  have hw1 : (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have hNeInProof : v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [lcmBound.multiplicativeIff hNeInProof one_ne_zero, hvImpl.1, lcmBound.valueEqZero_15,
    lcmBound.normRightCongrRight] at hv1
  rw [hscImpl, subgroupZMod_3]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem subringIdentityMembership_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) :
    subringIdentity D (u i / u j) ∈ univImageUniv D δ q u := by
  unfold univImageUniv
  refine mMemUnivImage (by norm_num) (List.mem_append_left _ ?_)
  unfold rangeEqTop
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem addNonneg_12 (sumMemMulCommMem succLeRfl e : ℤ) (hi : sumMemMulCommMem = 0 ∨ 7 ≤ sumMemMulCommMem) (hj : succLeRfl = 0 ∨ 7 ≤ succLeRfl)
    (h0 : sumMemMulCommMem = succLeRfl → 0 ≤ e) (h1 : -1 ≤ e) : 0 ≤ sumMemMulCommMem + succLeRfl + 7 * e := by
  by_cases h : sumMemMulCommMem = succLeRfl
  · have := h0 h
    omega
  · omega

theorem primrecSuccNonneg_60 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (y : C.V) (d : (C.S y).Dir)
    (hE : ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, hderImpl, -, hRangeEqBy_2⟩ := hE
  set w := (C.S y).w d with hw
  have hu := aevalElim_16.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0 : pp D w u i j = 0
  · rw [h0]; simp [primrecSucc]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA : maxCoordinateValuation w u = w (u m) := hm
  have hom : subringIdentity D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have hwmImpl : w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX : u i * u j * subringIdentity D (u i / u j) ^ 7 =
      (u i / u m) * (u j / u m) * subringIdentity D (u i / u j) ^ 7 * u m ^ 2 := by
    field_simp [hu m]
  have hpp : pp D w u i j = w ((u i / u m) * (u j / u m) * subringIdentity D (u i / u j) ^ 7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m ^ 2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ hwmImpl)]
  have hNeInProof : ∀ a b : F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have himImpl := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    primrecSuccIdentity (mul_ne_zero (hNeInProof _ _ himImpl hjm).1 (hNeInProof _ _ himImpl hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    primrecSuccIdentity (hNeInProof _ _ himImpl hjm).1 (hNeInProof _ _ himImpl hjm).2,
    primrecSuccIdentity_207 ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => unfoldMemAppendLeftMem D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(hRangeEqBy_2 _ (hT i m)).1, (hRangeEqBy_2 _ (hT j m)).1,
    (hRangeEqBy_2 _ (subringIdentityMembership_5 D u i j _ _)).1]
  have hvle : ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1 : w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hwmImpl), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (hRangeEqBy_2 _ (hT k m)).2 h1
    have e : u k = u k / u m * u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have algebraMapInProof_153 : maxCoordinateValuation v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => hvle k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have hordImpl : ∀ k, primrecSucc (v (u k / u m)) = valuationIdentity v u k := by
    intro k
    unfold valuationIdentity
    rw [algebraMapInProof_153, primrecSuccIdentity_49 v (hu k) (hu m)]
  rw [hordImpl i, hordImpl j]
  have hg := div_ne_zero (hu i) (hu j)
  have hCastSuccIdentity : D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [subringIdentity, h]
  obtain ⟨hd0Impl, hd1Impl⟩ := hderImpl _ hCastSuccIdentity
  have hPrimrecSuccIdentity_14 : primrecSucc (v (subringIdentity D (u i / u j))) = primrecSucc (v (D (u i / u j))) - primrecSucc (v (u i / u j)) := by
    unfold subringIdentity
    exact primrecSuccIdentity_49 v hCastSuccIdentity hg
  have hgvImpl : primrecSucc (v (u i / u j)) = valuationIdentity v u i - valuationIdentity v u j := by
    rw [← hordImpl i, ← hordImpl j, primrecSuccIdentity_49 v (hu i) (hu j),
      primrecSuccIdentity_49 v (hu i) (hu m), primrecSuccIdentity_49 v (hu j) (hu m)]
    ring
  have key := addNonneg_12 (valuationIdentity v u i) (valuationIdentity v u j) (primrecSucc (v (subringIdentity D (u i / u j))))
    (hplImpl v hP ht i) (hplImpl v hP ht j)
    (fun e => by rw [hPrimrecSuccIdentity_14]; have := hd0Impl (by rw [hgvImpl, e, sub_self]); omega)
    (by rw [hPrimrecSuccIdentity_14]; omega)
  push_cast
  linarith

def dirInProof_8 : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]

theorem equivIdentity_47 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ n : Fin 8,
    ∀ k, Equiv.swap (1 : Fin 4) i.succ k = σ (dirInProof_8 n k) := by
  decide

theorem subringIdentityIdentity_155 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h

theorem arithmeticIdentity_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, subringIdentityIdentity_155 D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide : Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem addIdentity_643 {F : Type} [Field F] (u : Fin 4 → F) (σ π : Perm (Fin 4))
    (n : Fin 8) (hπ : ∀ k, π k = σ (dirInProof_8 n k)) :
    u (π 0) + u (π 1) = u (σ 0) + u (σ 1) ∨ u (π 0) + u (π 1) = u (σ 2) + u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [dirInProof_8, add_comm]

theorem finCasesEq_32 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (dirInProof_8 n k))
    (h01Impl : w (u (σ 0)) = w (u (σ 1))) (h23 : w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [dirInProof_8, h01Impl, h23]

theorem arithmeticIdentity_37 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (dirInProof_8 n k)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ π) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  simp only [arithmeticLevelSeven_6.dirEq, hπ]
  have h10Impl := arithmeticIdentity_17 D w u hu (σ 1) (σ 0)
  have h32 := arithmeticIdentity_17 D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [dirInProof_8, h10Impl, h32, max_comm]

theorem unfoldCompApplyEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (dirInProof_8 n k)) :
    smallerPairValuationRatio w (u ∘ π) = smallerPairValuationRatio w (u ∘ σ) := by
  unfold smallerPairValuationRatio
  rw [arithmeticLevelSeven_6.unfoldLeAntisymmEq_19, arithmeticLevelSeven_6.unfoldLeAntisymmEq_19]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [dirInProof_8, max_comm, min_comm]

theorem primrecSuccIff_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (hvImpl : PlaceImpl K v) {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ primrecSucc (v x) := by
  rw [multiplicativeIff ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, hvImpl.1 x, valueEqZero_15, normRightCongrRight]
  simp

theorem primrecSuccIff_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (hvImpl : PlaceImpl K v) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ primrecSucc (v y) ≤ primrecSucc (v x) := by
  rw [multiplicativeIff ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), hvImpl.1 x, hvImpl.1 y]
  simp

theorem primrecSuccIdentity_161 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : primrecSucc (w (x * y)) = primrecSucc (w x) + primrecSucc (w y) := by
  rw [Valuation.map_mul, primrecSuccIdentity ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]

theorem primrecSuccNonneg_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {v : Valuation F Γ} (hvImpl : PlaceImpl K v) {t : F}
    (ht : primrecSucc (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hX : jjImpl D δ g h ≠ 0) :
    -1 ≤ primrecSucc (v (jjImpl D δ g h)) ∧ (primrecSucc (v g) = 0 → primrecSucc (v h) = 0 → 0 ≤ primrecSucc (v (jjImpl D δ g h))) := by
  have ht0Impl : t ≠ 0 := by rintro rfl; simp [primrecSucc] at ht
  have h2 : (2 : F) ≠ 0 := by intro h2; apply hX; simp [jjImpl, h2]
  have hv2Impl : v (2 : F) = 1 := by
    refine aEqB_8 ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [hvImpl.1, valueEqZero_15]) ?_
    rw [normRightCongrRight, show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm, hvImpl.2]
  have e : jjImpl D δ g h = (δ g / g * (D h / h) - δ h / h * (D g / g)) / 2 := by
    simp only [jjImpl, symbol]; field_simp
  have hA : ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB : ∀ x, x ≠ 0 → v (D x / x * t) ≤ 1 := fun x hx => by
    by_cases hDx : D x = 0
    · simp [hDx]
    rw [primrecSuccIff_27 hvImpl (mul_ne_zero (div_ne_zero hDx hx) ht0Impl),
      primrecSuccIdentity_161 v (div_ne_zero hDx hx) ht0Impl, primrecSuccIdentity_49 v hDx hx, ht]
    have := (hD x hDx).2; omega
  have hB0 : ∀ x, x ≠ 0 → primrecSucc (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases hDx : D x = 0
    · simp [hDx]
    rw [primrecSuccIff_27 hvImpl (div_ne_zero hDx hx), primrecSuccIdentity_49 v hDx hx, h0]
    have := (hD x hDx).1 (le_of_eq h0.symm); omega
  constructor
  · have hle : v (jjImpl D δ g h * t) ≤ 1 := by
      have e' : jjImpl D δ g h * t = (δ g / g * (D h / h * t) - δ h / h * (D g / g * t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, hv2Impl, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [primrecSuccIff_27 hvImpl (mul_ne_zero hX ht0Impl), primrecSuccIdentity_161 v hX ht0Impl,
      ht] at hle
    omega
  · intro hg0 listHeightLog
    have hle : v (jjImpl D δ g h) ≤ 1 := by
      rw [e, map_div₀, hv2Impl, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh listHeightLog)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (primrecSuccIff_27 hvImpl hX).1 hle

theorem addMembership_59 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (a b : Fin 4) :
    u a + u b ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))

theorem unfoldMemAppendRightMem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 3) :
    nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ rangeEqTop D δ u := by
  unfold rangeEqTop
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem primrecSuccNonneg_67 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (S : DualNumberInProof 2 K F D) (q : F → F) (d : S.Dir)
    (hE : ValuationPlaceCondition S q (univImageUniv D (S.δ d) q u) d) (i : Fin 3)
    (hN : CondSuccCondition D (S.w d) (toFunInvFun i u))
    (h01Impl : S.w d (toFunInvFun i u 0) = S.w d (toFunInvFun i u 1))
    (h23 : S.w d (toFunInvFun i u 2) = S.w d (toFunInvFun i u 3))
    (hj : Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) (toFunInvFun i u) ≠ 0) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) (toFunInvFun i u)) := by
  obtain ⟨v, mvPolynomialInProof_37, ⟨t, ht⟩, hD, hQParamIdentity, htermImpl⟩ := hE
  have hu := aevalElim_16.ne
  set π := Equiv.swap (1 : Fin 4) i.succ with hπ
  have hc : toFunInvFun i u = u ∘ π := rfl
  set c := toFunInvFun i u with hCEqAdd
  set w := S.w d with starInProof_8
  set δ := S.δ d with hAddIdentity_8
  have hTotalDegreeLePow : ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => by rw [hTotalDegreeLePow]; exact hu _
  have hmem : ∀ g ∈ rangeEqTop D δ u, g ∈ univImageUniv D δ q u := fun g hg =>
    mMemUnivImage (by norm_num) (List.mem_append_left _ hg)
  have hPrimrecSuccIdentity_55 : ∀ k, primrecSucc (w (c k)) = primrecSucc (v (c k)) := fun k =>
    (htermImpl _ (hmem _ (by rw [hTotalDegreeLePow]; exact levelSevenMembership D δ u _))).1
  have hRangeEqSumNonneg : c 0 + c 1 ≠ 0 := by
    rw [hTotalDegreeLePow, hTotalDegreeLePow]; exact aevalElim_16.off _ _ (π.injective.ne (by decide))
  have hPrimrecSuccIdentity_12 : primrecSucc (w (c 0 + c 1)) = primrecSucc (v (c 0 + c 1)) :=
    (htermImpl _ (hmem _ (by rw [hTotalDegreeLePow, hTotalDegreeLePow]; exact addMembership_59 D δ u _ _))).1
  have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ c = w ((∏ k, c k) * nonnegativeMaxNonnegative D δ c ^ 7) * maxCoordinateValuation w c ^ 3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have inlInr : maxCoordinateValuation w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have hG0Impl : w ((∏ k, c k) * nonnegativeMaxNonnegative D δ c ^ 7) ≠ 0 := left_ne_zero_of_mul hj
  have hJ0Impl : nonnegativeMaxNonnegative D δ c ≠ 0 := fun h => hG0Impl (by simp [h])
  have hAddIdentity_130 : nonnegativeMaxNonnegative D δ c = (c 0 + c 1) * jjImpl D δ (c 1 / c 3) ((c 0 + c 1) / c 3) / (c 1 * c 3) := rfl
  have hClosedBallMembership : jjImpl D δ (c 1 / c 3) ((c 0 + c 1) / c 3) ≠ 0 := fun h => hJ0Impl (by rw [hAddIdentity_130, h]; simp)
  have hPrimrecSuccIdentity_43 : primrecSucc (w (nonnegativeMaxNonnegative D δ c)) = primrecSucc (v (nonnegativeMaxNonnegative D δ c)) :=
    (htermImpl _ (hmem _ (unfoldMemAppendRightMem D δ u i))).1
  obtain ⟨j0Impl, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have hEquivIdentity_9 : maxCoordinateValuation v u = v (u j0Impl) := hj0
  have hM : ∀ k, primrecSucc (v (u j0Impl)) ≤ primrecSucc (v (u k)) := fun k =>
    (primrecSuccIff_74 mvPolynomialInProof_37 (hu k) (hu j0Impl)).1 (by
      rw [← hEquivIdentity_9]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA : ∀ k, primrecSucc (v (c k)) - primrecSucc (v (u j0Impl)) = 0 ∨ 7 ≤ primrecSucc (v (c k)) - primrecSucc (v (u j0Impl)) := by
    intro k
    have := hplImpl v mvPolynomialInProof_37 ⟨t, ht⟩ (π k)
    simp only [Arithmetic.LevelSeven.valuationIdentity, hEquivIdentity_9] at this
    rw [hTotalDegreeLePow]; exact this
  have hminImpl : ∃ k, primrecSucc (v (c k)) = primrecSucc (v (u j0Impl)) :=
    ⟨π j0Impl, by rw [hTotalDegreeLePow, hπ, Equiv.swap_apply_self]⟩
  have hgeImpl : ∀ k, primrecSucc (v (u j0Impl)) ≤ primrecSucc (v (c k)) := fun k => by rw [hTotalDegreeLePow]; exact hM _
  have hPrimrecSuccIdentity_11 : primrecSucc (v (c 0)) = primrecSucc (v (c 1)) := by rw [← hPrimrecSuccIdentity_55, ← hPrimrecSuccIdentity_55, h01Impl]
  have hDivNeZeroIdentity : primrecSucc (v (c 2)) = primrecSucc (v (c 3)) := by rw [← hPrimrecSuccIdentity_55, ← hPrimrecSuccIdentity_55, h23]
  have hveq : ∀ a b : Fin 4, primrecSucc (v (c a)) = primrecSucc (v (c b)) → v (c a) = v (c b) := fun a b h =>
    aEqB_8 ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [mvPolynomialInProof_37.1, mvPolynomialInProof_37.1]) h
  have hsumeq : c 0 + c 1 = -(c 2 + c 3) := by
    have h := aevalElim_16.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [hTotalDegreeLePow, hTotalDegreeLePow, hTotalDegreeLePow, hTotalDegreeLePow]; linear_combination h
  have hs1 : primrecSucc (v (c 0)) ≤ primrecSucc (v (c 0 + c 1)) := by
    refine (primrecSuccIff_74 mvPolynomialInProof_37 hRangeEqSumNonneg (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (hveq 0 1 hPrimrecSuccIdentity_11).ge)
  have hs2Impl : primrecSucc (v (c 2)) ≤ primrecSucc (v (c 0 + c 1)) := by
    refine (primrecSuccIff_74 mvPolynomialInProof_37 hRangeEqSumNonneg (hc0 2)).1 ?_
    rw [hsumeq, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (hveq 2 3 hDivNeZeroIdentity).ge)
  have h13 : c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have coeffInProof_53 : (c 0 + c 1) / c 3 ≠ 0 := div_ne_zero hRangeEqSumNonneg (hc0 3)
  obtain ⟨hX1, hAbsNonnegIdentity_2⟩ := primrecSuccNonneg_17 D δ mvPolynomialInProof_37 ht hD (fun g => (hQParamIdentity g).1) h13 coeffInProof_53 hClosedBallMembership
  rw [primrecSuccIdentity_49 v (hc0 1) (hc0 3), primrecSuccIdentity_49 v hRangeEqSumNonneg (hc0 3)]
    at hAbsNonnegIdentity_2
  have hPrimrecSuccIdentity_41 : primrecSucc (v (nonnegativeMaxNonnegative D δ c)) = primrecSucc (v (c 0 + c 1)) +
      primrecSucc (v (jjImpl D δ (c 1 / c 3) ((c 0 + c 1) / c 3))) - primrecSucc (v (c 1)) - primrecSucc (v (c 3)) := by
    rw [hAddIdentity_130, primrecSuccIdentity_49 v (mul_ne_zero hRangeEqSumNonneg hClosedBallMembership) (mul_ne_zero (hc0 1) (hc0 3)),
      primrecSuccIdentity_161 v hRangeEqSumNonneg hClosedBallMembership, primrecSuccIdentity_161 v (hc0 1) (hc0 3)]
    ring
  obtain ⟨j1Impl, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have hDir_31 : maxCoordinateValuation w c = w (u j1Impl) := by rw [hc, arithmeticLevelSeven_6.unfoldLeAntisymmEq_19]; exact hj1
  have hPrimrecSuccIdentity_6 : primrecSucc (maxCoordinateValuation w c) = primrecSucc (v (u j1Impl)) := by
    rw [hDir_31]; exact (htermImpl _ (hmem _ (levelSevenMembership D δ u j1Impl))).1
  have hP0 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have hprodImpl : ∏ k, c k = c 0 * c 1 * c 2 * c 3 := Fin.prod_univ_four _
  have continuousOnIdentity : primrecSucc (w (∏ k, c k)) = primrecSucc (v (c 0)) + primrecSucc (v (c 1)) + primrecSucc (v (c 2)) + primrecSucc (v (c 3)) := by
    rw [hprodImpl,
      primrecSuccIdentity_161 w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      primrecSuccIdentity_161 w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      primrecSuccIdentity_161 w (hc0 0) (hc0 1), hPrimrecSuccIdentity_55, hPrimrecSuccIdentity_55, hPrimrecSuccIdentity_55, hPrimrecSuccIdentity_55]
  have hGenNeMulNeZero : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [primrecSuccIdentity hG0Impl (pow_ne_zero _ inlInr), primrecSuccIdentity_207 inlInr,
    primrecSuccIdentity_161 w hGenNeMulNeZero (pow_ne_zero _ hJ0Impl), Valuation.map_pow,
    primrecSuccIdentity_207 ((Valuation.ne_zero_iff w).2 hJ0Impl), continuousOnIdentity, hPrimrecSuccIdentity_43, hPrimrecSuccIdentity_41, hPrimrecSuccIdentity_6]
  have hDir_40 := hM j1Impl
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := hminImpl
  have e0 := hgeImpl 0; have e1 := hgeImpl 1; have e2 := hgeImpl 2; have e3Impl := hgeImpl 3
  have a0 := hA 0; have a2 := hA 2
  have hk : primrecSucc (v (c 0)) = primrecSucc (v (u j0Impl)) ∨ primrecSucc (v (c 2)) = primrecSucc (v (u j0Impl)) := by
    fin_cases mvPolynomialInProof
    · exact .inl hk0Impl
    · exact .inl (hPrimrecSuccIdentity_11.trans hk0Impl)
    · exact .inr hk0Impl
    · exact .inr (hDivNeZeroIdentity.trans hk0Impl)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs : primrecSucc (v (c 0 + c 1)) = primrecSucc (v (u j0Impl))
      · have := hAbsNonnegIdentity_2 (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs : primrecSucc (v (c 0 + c 1)) = primrecSucc (v (u j0Impl))
      · have := hAbsNonnegIdentity_2 (by omega) (by omega); omega
      · omega
    · omega

theorem primrecSuccEqZero_150 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn : CondSuccCondition D ((C.S y).w d) (u ∘ σ)) :
    primrecSucc (smallerPairValuationRatio ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := equivIdentity_47 σ
  set π := Equiv.swap (1 : Fin 4) i.succ with mvPolynomialSubalgebraOpens
  have hc : toFunInvFun i u = u ∘ π := rfl
  have hu := aevalElim_16.ne
  have h2 : (C.S y).w d 2 < 1 := by
    have h := eqOrNeZeroLtIffLt (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hArithmeticIdentity_17 : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans aevalElim_16.eq
      ne := fun _ => aevalElim_16.ne _
      off := fun _ _ h => aevalElim_16.off _ _ (π.injective.ne h)
      atTopAlgebraMap := have ⟨i, j, h⟩ := aevalElim_16.atTopAlgebraMap; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨hAevalDistinct_5, hDir_51, -⟩ := hG.1.2.1 K F D u aevalElim_16 _ _ _ h2 hap hfr
  have hDir_6 := valuationMapOne hG K F D u aevalElim_16 B C hT hlowImpl y d
  have hSubmoduleConditionEqBy_2 : SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E hEImpl
    rw [hDir_51]
    exact hDir_6 (π * σ') E hEImpl
  set w := (C.S y).w d with starInProof_8
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := aevalElim_16.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, hlt1, hLtOfLeOfNeIdentity_2⟩ := hn
  have hAddIdentity_403 : w (u (σ 0) + u (σ 1)) < w (u (σ 1)) := hlt1
  have hAddIdentity_296 : w (u (σ 0) + u (σ 1)) < w (u (σ 3)) := hLtOfLeOfNeIdentity_2
  have h23 : w (u (σ 2)) = w (u (σ 3)) := by
    by_contra hNeInProof
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w hNeInProof
    rw [e, Valuation.map_neg, this] at hAddIdentity_296
    exact absurd hAddIdentity_296 (not_lt.2 (le_max_right _ _))
  have hlt : ∀ k, w (u (σ 0) + u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using hAddIdentity_403
    · exact hAddIdentity_403
    · simpa [h23] using hAddIdentity_296
    · exact hAddIdentity_296
  have hSumLeSumIdentity_3 : w (u (π 0) + u (π 1)) = w (u (σ 0) + u (σ 1)) := by
    rcases addIdentity_643 u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have hArithmeticEqBy_11 : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ π) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ π) := by
    rw [arithmeticIdentity_37 D w u hu σ π n hπ, arithmeticIdentity_51,
      ← arithmeticIdentity_51 D w u σ]
    exact hnn
  have hByIdentity_110 : CondSuccCondition D w (u ∘ π) := by
    refine ⟨hArithmeticEqBy_11, ?_, ?_⟩
    · show w (u (π 0) + u (π 1)) < w (u (π 1))
      rw [hSumLeSumIdentity_3, hπ]; exact hlt _
    · show w (u (π 0) + u (π 1)) < w (u (π 3))
      rw [hSumLeSumIdentity_3, hπ]; exact hlt _
  obtain ⟨hPowBound_94, hPowBound_93⟩ := finCasesEq_32 w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) hArithmeticIdentity_17 _ _ _ h2 hap hfr hSubmoduleConditionEqBy_2 hArithmeticEqBy_11
  obtain ⟨hR, -⟩ := hti.2.2 hByIdentity_110
  have hflatImpl : primrecSucc (Arithmetic.LevelSeven.dEqAdd D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have hscImpl : 0 ≤ primrecSucc (smallerPairValuationRatio w (u ∘ σ)) := primrecSuccNonneg_53 D u aevalElim_16 B C σ y d hE
  have hep : 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D w u) := primrecSuccNonneg_60 D u aevalElim_16 hplImpl B C y d hE
  rw [← hDir_51 π, hR, unfoldCompApplyEq w u σ π n hπ, arithmeticIdentity_51]
    at hflatImpl hAevalDistinct_5
  have hMaxNonnegativeNeNeZeroPow : Arithmetic.LevelSeven.maxNonnegative D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => hAevalDistinct_5 (by rw [h]; simp)
  have hjs : 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w ((C.S y).δ d) (u ∘ π)) :=
    primrecSuccNonneg_67 D u aevalElim_16 hplImpl (C.S y) (C.q y d) d hE i hByIdentity_110 hPowBound_94 hPowBound_93 hMaxNonnegativeNeNeZeroPow
  have hsep : smallerPairValuationRatio w (u ∘ σ) * Arithmetic.LevelSeven.maxWronskianRatio D w u ≠ 0 := fun h => hAevalDistinct_5 (by rw [h]; simp)
  rw [primrecSuccIdentity (pow_ne_zero _ hsep) (pow_ne_zero _ hMaxNonnegativeNeNeZeroPow), primrecSuccIdentity_207 hsep,
    primrecSuccIdentity_207 hMaxNonnegativeNeNeZeroPow, primrecSuccIdentity (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at hflatImpl
  push_cast at hflatImpl
  omega

end primrecSuccDivisibility_5

theorem primrecSuccEqZero_159 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    primrecSucc (smallerPairValuationRatio ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := eqOrNeZeroLtIffLt (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hArithmeticIdentity_14 : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans aevalElim_16.eq
      ne := fun _ => aevalElim_16.ne _
      off := fun _ _ h => aevalElim_16.off _ _ (σ.injective.ne h)
      atTopAlgebraMap := have ⟨i, j, h⟩ := aevalElim_16.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨hAevalDistinct_5, hDir_51, -⟩ := hG.1.2.1 K F D u aevalElim_16 _ _ _ h2 hap hfr
  have hDir_6 := primrecSuccDivisibility_5.valuationMapOne hG K F D u aevalElim_16 B C hT hlowImpl y d
  have hSubmoduleConditionEqBy_3 : SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E hEImpl
    rw [hDir_51]
    exact hDir_6 (σ * σ') E hEImpl
  have subringInProof_506 : Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) (u ∘ σ) := by
    rw [arithmeticIdentity_51]
    exact primrecSuccDivisibility_5.arithmeticStrictBound_19 D u aevalElim_16 (C.S y) σ (hz y) d
  by_cases hn : CondSuccCondition D ((C.S y).w d) (u ∘ σ)
  · exact primrecSuccDivisibility_5.primrecSuccEqZero_150 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) hArithmeticIdentity_14 _ _ _ h2 hap hfr hSubmoduleConditionEqBy_3 subringInProof_506
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have hflatImpl : primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have hscImpl := primrecSuccDivisibility_5.primrecSuccNonneg_53 D u aevalElim_16 B C σ y d hE
  have hep := primrecSuccDivisibility_5.primrecSuccNonneg_60 D u aevalElim_16 hplImpl B C y d hE
  rw [← arithmeticIdentity_51 D _ u σ] at hep
  rw [← hDir_51 σ, hR] at hflatImpl hAevalDistinct_5
  have hsep : smallerPairValuationRatio ((C.S y).w d) (u ∘ σ) * Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => hAevalDistinct_5 (by rw [h]; simp)
  rw [primrecSuccIdentity_207 hsep, primrecSuccIdentity (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at hflatImpl
  push_cast at hflatImpl
  omega

theorem valuationIdentityEqZero_32 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : ValuationPlaceCondition (C.S y) (C.q y d) (univImageUniv D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    valuationIdentity ((C.S y).w d) u (σ 0) = 0 := by
  have hscImpl := primrecSuccEqZero_159 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl y d hE hph
  set w := (C.S y).w d with starInProof_8
  have hu := aevalElim_16.ne
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [Arithmetic.LevelSeven.valuationIdentity]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = maxCoordinateValuation w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have hallImpl : ∀ i, w (u (σ i)) < maxCoordinateValuation w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := hallImpl (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN : maxCoordinateValuation w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs : smallerPairValuationRatio w (u ∘ σ) = w (u (σ 0)) / maxCoordinateValuation w u := by
      unfold smallerPairValuationRatio
      rw [arithmeticLevelSeven_6.unfoldLeAntisymmEq_19]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at hscImpl
    have h0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := primrecSuccIdentity (div_ne_zero h0 inlInr) inlInr
    rw [div_mul_cancel₀ _ inlInr] at hm
    omega
  · rw [heq]; simp

theorem primrecSuccDivisibility_5 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ)
    (hminImpl : ∀ y, AlgebraMapCondition_29 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (isNonarchimedeanFactorial : K)
    (hka : (C.S x).finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.evalInProof_2 x)
    (hneg : primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e : Σ y, (C.S y).Dir) (he : BelowInProof C x d e)
    (hend : ¬ ∃ e', C.Edge e e') :
    (k (σ 3) : ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2) : ℤ) ∣ primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := aevalElim_16.ne
  have hph : ∀ f, BelowInProof C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, addIdentityOffEq D u aevalElim_16 (C.S x) σ hx d
        (primrecSuccEqZero_81 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, heImpl, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := unfoldMemAppendLeftMem D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ heImpl
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0 : u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1 : (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, normRightCongrRight] at ho
      rw [h1, normRightCongrRight, valueEqZero_15] at hl
      have hy : (C.S f1).finsuppStrictBound (u (σ 1) / u (σ 0)) = 1 := by
        refine aEqB_8 ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, valueEqZero_15]; simp
        · rw [(C.S f1).hPrimrecSuccEqZero, normRightCongrRight]
      have heq : (C.S f1).finsuppStrictBound (u (σ 0)) = (C.S f1).finsuppStrictBound (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb : ¬ AlgebraMapCondition_29 K (C.S f1).finsuppStrictBound u σ := fun hb => by
        have := hminImpl f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := hlowImpl f1
      obtain ⟨c, hc⟩ :=
        algebraMapLtOne_13 hG K F D u aevalElim_16 (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact valuationNeZeroIffEq_7 (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have hPrimrecSuccIdentity_20 : ∀ i, primrecSucc ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      valuationIdentity ((C.S e.1).w e.2) u (σ 0) - valuationIdentity ((C.S e.1).w e.2) u i := by
    intro i
    rw [primrecSuccIdentity_49 _ (hu _) (hu _)]
    simp only [Arithmetic.LevelSeven.valuationIdentity]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed hend
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, primrecSucc ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, primrecSuccIdentity_49 _ one_ne_zero (hu _), Valuation.map_one,
        normRightCongrRight] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [primrecSuccIdentity_49 _ (hu _) (hu _), h0, h0]; simp
    · rw [primrecSuccIdentity_49 _ (hu _) (hu _), h0, h0]; simp
  · have h0 := valuationIdentityEqZero_32 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [hPrimrecSuccIdentity_20, h0, zero_sub, Int.dvd_neg]; exact hdivImpl e.1 e.2 hE (σ 3)
    · rw [hPrimrecSuccIdentity_20, h0, zero_sub, Int.dvd_neg]; exact hdivImpl e.1 e.2 hE (σ 2)

theorem mDvdPrimrecSucc {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (x : C.V) (d : (C.S x).Dir) (hd : d ∉ C.evalInProof_2 x) (i j : Fin 4) (m : ℤ)
    (hend : ∀ e, BelowInProof C x d e → (¬ ∃ e', C.Edge e e') → m ∣ primrecSucc ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ primrecSucc ((C.S x).w d (u i / u j)) :=
  lLeSubring C _ (unfoldMemAppendLeftMem D u hu i j) m (BelowInProof C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (hend e hP)) x d hd Relation.ReflTransGen.refl

end lcmBound

theorem algebraMapLtOne_23 (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ) :
    ∃ isNonarchimedeanFactorial : K, (C.S x).finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1 := by
  have hNeInProof : (u (σ 0) + u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (aevalElim_16.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (aevalElim_16.ne (σ 3))
  obtain ⟨isNonarchimedeanFactorial, hk⟩ := lcmBound.algebraMapLtOne_9 (C.S x) _ hNeInProof
    (lcmBound.primrecSuccEqZero_81 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl x hx)
  exact ⟨isNonarchimedeanFactorial, by rw [div_mul_eq_div_div_swap]; exact hk⟩

theorem lcmDvdPrimrecSucc (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ)
    (hminImpl : ∀ y, AlgebraMapCondition_29 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (isNonarchimedeanFactorial : K)
    (hka : (C.S x).finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.evalInProof_2 x)
    (hneg : primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)) : ℤ) ∣
      primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)))) := by
  rw [lcmBound.primrecSuccIdentity_122 D u aevalElim_16 (C.S x) σ isNonarchimedeanFactorial hka d] at hneg ⊢
  have h3 : (k (σ 3) : ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    lcmBound.mDvdPrimrecSucc aevalElim_16.ne C x d hd _ _ _ fun e he hend =>
      (lcmBound.primrecSuccDivisibility_5 hG K F D u aevalElim_16 hplImpl B hB C hT k hodd hdivImpl σ hz hlowImpl x hx hminImpl isNonarchimedeanFactorial
        hka d hd hneg e he hend).1
  have h2 : (k (σ 2) : ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    lcmBound.mDvdPrimrecSucc aevalElim_16.ne C x d hd _ _ _ fun e he hend =>
      (lcmBound.primrecSuccDivisibility_5 hG K F D u aevalElim_16 hplImpl B hB C hT k hodd hdivImpl σ hz hlowImpl x hx hminImpl isNonarchimedeanFactorial
        hka d hd hneg e he hend).2
  rw [lcmBound.primrecSuccIdentity_106 D u aevalElim_16 (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))

theorem castLEDvdPrimrecSucc (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u)
    (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ)
    (hminImpl : ∀ y, AlgebraMapCondition_29 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) (isNonarchimedeanFactorial : K)
    (hka : (C.S x).finsuppStrictBound ((u (σ 0) + u (σ 1)) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.evalInProof_2 x) (i : Fin 2)
    (hpos : 0 < primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)) : ℤ) ∣
      primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0) : ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, lcmBound.primrecSuccIdentity_122 D u aevalElim_16 (C.S x) σ isNonarchimedeanFactorial hka d] at hpos ⊢
    exact lcmBound.mDvdPrimrecSucc aevalElim_16.ne C x d hd _ _ _ fun e he hend =>
      lcmBound.primrecSuccDivisibility hG K F D u aevalElim_16 hplImpl B hB C hT k hodd hdivImpl σ hz hlowImpl x hx hminImpl isNonarchimedeanFactorial
        hka d hd hpos e he hend
  · change 0 < primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1) : ℤ) ∣ primrecSucc ((C.S x).w d (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, lcmBound.primrecSuccIdentity_28 D u aevalElim_16 (C.S x) σ hx isNonarchimedeanFactorial hka d] at hpos ⊢
    exact lcmBound.mDvdPrimrecSucc aevalElim_16.ne C x d hd _ _ _ fun e he hend =>
      lcmBound.primrecSuccDivisibility_6 hG K F D u aevalElim_16 hplImpl B hB C hT k hodd hdivImpl σ hz hlowImpl x hx hminImpl isNonarchimedeanFactorial
        hka d hd hpos e he hend

theorem lcmBound (hM : SubmonoidEndDualNumberCondition) (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u)
    (hlowImpl : ∀ x, ∃ q0, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧ SubmoduleCondition D (C.S x).finsuppStrictBound (C.S x).δ0 q0 u) (x : C.V) (hx : AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ)
    (hminImpl : ∀ y, AlgebraMapCondition_29 K (C.S y).finsuppStrictBound u σ → C.height x ≤ C.height y) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨isNonarchimedeanFactorial, hka⟩ := algebraMapLtOne_23 hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl x hx
  obtain ⟨hg1, hgcImpl⟩ := algebraMapIdentity_476 D u aevalElim_16 (C.S x).finsuppStrictBound σ hx isNonarchimedeanFactorial hka
  have hl : Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc : ∀ i : Fin 2, (C.S x).finsuppStrictBound (algebraMap K F (![(0 : K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).finsuppStrictBound (algebraMap K F (![(0 : K), 1] i - ![(0 : K), 1] j)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simp
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · simp
      · exact absurd rfl hj
  have hk : ∀ i, Odd (![k (σ 0), k (σ 1)] i) := by
    intro i; fin_cases i <;> simp [hodd]
  have key := hM K F D u aevalElim_16 (C.S x) (C.evalInProof_2 x) (u (σ 0) / (algebraMap K F isNonarchimedeanFactorial * u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.levelSeven x) hg1 hgcImpl hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => lcmDvdPrimrecSucc hG K F D u aevalElim_16 hplImpl B hB C hT k
      hodd hdivImpl σ hz hlowImpl x hx hminImpl isNonarchimedeanFactorial hka d hd hneg, fun i hpos => by
        have := castLEDvdPrimrecSucc hG K F D u aevalElim_16 hplImpl B hB C hT k hodd hdivImpl σ hz hlowImpl x hx hminImpl
          isNonarchimedeanFactorial hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith

theorem resultantIffRoots (hM : SubmonoidEndDualNumberCondition) (hG : placeMax) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hplImpl : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (hT : CoeffFinsuppCondition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hdivImpl : IsPrimeTrdegCondition u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have hlowImpl := levelSevenSmall hG K F D u aevalElim_16 hplImpl B hB C hT
  obtain ⟨x0, hx0⟩ := existsArithmeticLevelSeven hG K F D u aevalElim_16 hplImpl B hB C hT σ hz hlowImpl
  have hex : ∃ n, ∃ x, AlgebraMapCondition_29 K (C.S x).finsuppStrictBound u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact lcmBound hM hG K F D u aevalElim_16 hplImpl B hB C hT k hodd hdivImpl σ hz hlowImpl x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)

end arithmeticLevelSeven_6

open arithmeticLevelSeven_6 in
theorem arithmeticLevelSeven_6 : PlaceMaxCondition_7 := by
  intro hG hM K F _ _ _ _ _ D u aevalElim_16 hplImpl B hB C hT hZImpl k hk hdivImpl
  obtain ⟨i, hi⟩ := arithmeticStrictBound_12 K F D u aevalElim_16 B C
    (fun w i j => iEqJ_28 K F D u aevalElim_16 w i j) hZImpl
  have hz1Impl : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ (swap 1 i.succ : Perm (Fin 4))) <
      Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u := hi
  have hz2 : ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound
      (u ∘ (((swap 1 i.succ : Perm (Fin 4)) * permInProof_7 : Perm (Fin 4)) : Fin 4 → Fin 4)) <
      Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u :=
    fun x => by rw [arithmeticIdentity_31]; exact hz1Impl x
  have h1 := resultantIffRoots hM hG K F D u aevalElim_16 hplImpl B hB C hT k hk.1 hdivImpl _ hz1Impl
  have h2 := resultantIffRoots hM hG K F D u aevalElim_16 hplImpl B hB C hT k hk.1 hdivImpl _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, permIdentity_4, permIdentity_8, permEqZero, permEqOne] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith

end Arithmetic.LevelSeven
