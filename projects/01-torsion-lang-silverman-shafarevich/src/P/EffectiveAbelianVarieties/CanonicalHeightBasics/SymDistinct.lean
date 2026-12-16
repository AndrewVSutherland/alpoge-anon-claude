import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
set_option autoImplicit false

noncomputable section
open Matrix

namespace CanonicalHeights.P.AppendEquivProdUnivAddTheory

theorem mulLeFactorial_3 (t : ℕ) (h : 10 ≤ t) : 10 * t ≤ (t ^ t ^ t ^ t ^ t).factorial := by
  have h0 : 0 < t := by omega
  have h1 : 2 ≤ t ^ t ^ t ^ t := le_trans (by omega) (Nat.le_self_pow (pow_pos h0 _).ne' t)
  calc 10 * t ≤ t * t := Nat.mul_le_mul_right t h
    _ = t ^ 2 := (pow_two t).symm
    _ ≤ t ^ t ^ t ^ t ^ t := Nat.pow_le_pow_right h0 h1
    _ ≤ _ := Nat.self_le_factorial _

variable {ι κ : Type}

theorem evalIffSupport {x : ι → Q} (h : x ≠ 0) (e : ℕ) : optionEquivLeftEqZero e x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro h0
  have h1 : ∏ _s : Fin e, x i = 0 := congrFun h0 fun _ => i
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) h1

theorem valueNeZero_95 {x : ι → Q} {y : κ → Q} (hx : x ≠ 0) (hy : y ≠ 0) : evalEqSum x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h0
  have h1 : x i * y j = 0 := congrFun h0 (i, j)
  exact mul_ne_zero hi hj h1

theorem parNeZero {x y : ι → Q} (h : IdealIndRenameBindData x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  exact smul_ne_zero hc hy

theorem degreeIdentity_2 (e : ℕ) (c : Q) (x : ι → Q) : optionEquivLeftEqZero e (c • x) = c ^ e • optionEquivLeftEqZero e x := by
  funext w
  simp [optionEquivLeftEqZero, Finset.prod_mul_distrib]

def symDistinct (L : matrixInProof_18 ι) : Matrix (ι × ι) (Fin 4 → ι) Q :=
  Matrix.of fun p w => L p ((Fin.appendEquiv (α := ι) 2 2).symm w)

theorem appendEquivInProof_2 (y : ι → Q) (u : (Fin 2 → ι) × (Fin 2 → ι)) :
    optionEquivLeftEqZero 4 y (Fin.appendEquiv (α := ι) 2 2 u) = evalEqSum (optionEquivLeftEqZero 2 y) (optionEquivLeftEqZero 2 y) u := by
  have h := Fin.prod_univ_add (a := 2) (b := 2) fun s => y (Fin.append u.1 u.2 s)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem mulIffEval [Fintype ι] (L : matrixInProof_18 ι) (y : ι → Q) : symDistinct L *ᵥ optionEquivLeftEqZero 4 y = castGtNeSec L y y := by
  funext p
  show ∑ w : Fin (2 + 2) → ι, L p ((Fin.appendEquiv (α := ι) 2 2).symm w) * optionEquivLeftEqZero 4 y w =
    ∑ u, L p u * evalEqSum (optionEquivLeftEqZero 2 y) (optionEquivLeftEqZero 2 y) u
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv (α := ι) 2 2) _ _ fun u => ?_
  rw [Equiv.symm_apply_apply, appendEquivInProof_2]

theorem sMemEval (canonicalHeights_6 : FactorialAckCondition) (hk : YPairCondition) (logLeNatAbs : LogCondition_5) (spanBound : ValuationSubringVolumeCondition) (fderivGt : SubringMonomialIsOfFinAdCondition) {T : Type} [Fintype ι] [AddCommGroup T]
    {R β : ℕ} (x : T → ι → Q) (L : matrixInProof_18 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q)
    (hR : Fintype.card ι + β + 5 ≤ R) (isUnitComap : MatrixAckData x L) (cut : ∀ y ≠ 0, G *ᵥ optionEquivLeftEqZero β y = 0 ↔ ∃ a, IdealIndRenameBindData y (x a)) :
    arithmeticAbelianHeights_3 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ subringMonomial (ht ∘ x) a + mapDomainEqDegree 3 R * (ht (co L G) + 1) := by
  have hFinsuppDistinct_2 : ∀ a b, castGtNeSec L (x a) (x b) ≠ 0 := fun a b => parNeZero (isUnitComap.add a b) (valueNeZero_95 (isUnitComap.ne _) (isUnitComap.ne _))
  have hPowEqMatrix : ∀ a b, ht (castGtNeSec L (x a) (x b)) = ht (x (a + b)) + ht (x (a - b)) := fun a b =>
    ((hk (ι × ι) ι (castGtNeSec L (x a) (x b)) (x a)).2.1 _ (isUnitComap.add a b)).trans
      ((hk ι ι (x (a + b)) (x (a - b))).2.2.2.1 (isUnitComap.ne _) (isUnitComap.ne _))
  have hH : 0 ≤ ht (co L G) := (hk _ ι (co L G) 0).1
  have hL : ht (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2) ≤ ht (co L G) :=
    (hk _ _ (co L G) (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2)).2.2.2.2.2.1 fun p =>
      Or.inr ⟨some (Sum.inl p), 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hF : ht (co (symDistinct L) G) ≤ ht (co L G) :=
    (hk _ _ (co L G) (co (symDistinct L) G)).2.2.2.2.2.1 fun p => Or.inr (by
      rcases p with _ | p | p
      · exact ⟨none, 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inl (p.1, (Fin.appendEquiv (α := ι) 2 2).symm p.2)), 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inr p), 1, IsOfFinOrder.one, (one_mul _).symm⟩)
  have ht2Impl : R + 65536 ≤ mapDomainEqDegree 2 R := canonicalHeights_6.2.1 2 R
  have addBound_7 : 10 * mapDomainEqDegree 2 R ≤ mapDomainEqDegree 3 R :=
    (mulLeFactorial_3 (mapDomainEqDegree 2 R) (le_trans (by omega) ht2Impl)).trans (canonicalHeights_6.2.2.1 2 R (mapDomainEqDegree 2 R) le_rfl)
  obtain ⟨Δ, hΔ, -, hvImpl⟩ := spanBound ι (ι × ι) (Fin β → ι) R 4 β (symDistinct L) G (by omega) (by
    intro y h1 h2
    by_contra hy
    obtain ⟨a, c, hc, rfl⟩ := (cut y hy).1 h1
    rw [degreeIdentity_2, Matrix.mulVec_smul, mulIffEval] at h2
    exact smul_ne_zero (pow_ne_zero 4 hc) (hFinsuppDistinct_2 a a) h2)
  have hcoImpl : co (symDistinct L) G ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have hlowImpl : ∀ a, (4 : ℕ) * ht (x a) ≤ Real.log (mapDomainEqDegree 2 R : ℕ) + (mapDomainEqDegree 2 R : ℕ) * ht (co (symDistinct L) G) +
      ht (symDistinct L *ᵥ optionEquivLeftEqZero 4 (x a)) := fun a =>
    logLeNatAbs _ _ _ (x a) (co (symDistinct L) G) (symDistinct L *ᵥ optionEquivLeftEqZero 4 (x a)) Δ 4 (mapDomainEqDegree 2 R) (mapDomainEqDegree 2 R) hΔ hcoImpl
      (by rw [mulIffEval]; exact hFinsuppDistinct_2 a a) (lt_of_lt_of_le (by omega) ht2Impl) fun v =>
        (hvImpl v).2 (x a) (isUnitComap.ne a) ((cut (x a) (isUnitComap.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have hupImpl : ∀ a b, ht (castGtNeSec L (x a) (x b)) ≤ ht (co L G) + (2 * ht (x a) + 2 * ht (x b)) + 4 * (R : ℝ) := by
    intro a b
    have h1 := (hk _ (ι × ι) (evalEqSum (optionEquivLeftEqZero 2 (x a)) (optionEquivLeftEqZero 2 (x b))) 0).2.2.2.2.2.2.2 L
    have h2 := (hk _ _ (optionEquivLeftEqZero 2 (x a)) (optionEquivLeftEqZero 2 (x b))).2.2.2.1 (evalIffSupport (isUnitComap.ne a) 2) (evalIffSupport (isUnitComap.ne b) 2)
    have h3 := (hk ι ι (x a) 0).2.2.2.2.1 2
    have h4 := (hk ι ι (x b) 0).2.2.2.2.1 2
    have h5 : Real.log (Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) : ℕ) ≤ 4 * (R : ℝ) := by
      have h6Impl : Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) = Fintype.card ι ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h7 : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast (by omega : Fintype.card ι ≤ R)
      have h8Impl := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      rw [h6Impl, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    rw [h2, h3, h4] at h1
    push_cast at h1
    have h9Impl : ht (castGtNeSec L (x a) (x b)) = ht (L *ᵥ evalEqSum (optionEquivLeftEqZero 2 (x a)) (optionEquivLeftEqZero 2 (x b))) := rfl
    linarith
  generalize mapDomainEqDegree 3 R = t3Impl at addBound_7 ⊢
  generalize mapDomainEqDegree 2 R = t at ht2Impl addBound_7 hlowImpl
  have hInfinitePlace_4 : (R : ℝ) + 65536 ≤ t := by exact_mod_cast ht2Impl
  have hHmonoIdentity_9 : 10 * (t : ℝ) ≤ t3Impl := by exact_mod_cast addBound_7
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have differentiableOnEqExp := Real.log_le_self (Nat.cast_nonneg (α := ℝ) t)
  have htF : (t : ℝ) * ht (co (symDistinct L) G) ≤ t * ht (co L G) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg t)
  have hBB : ht (co L G) ≤ (t : ℝ) * ht (co L G) := le_mul_of_one_le_left hH (by linarith)
  have hAddIdentity_333 : 10 * (t : ℝ) * (ht (co L G) + 1) ≤ t3Impl * (ht (co L G) + 1) :=
    mul_le_mul_of_nonneg_right hHmonoIdentity_9 (by linarith)
  generalize ht (co L G) = H at hH hupImpl htF hBB hAddIdentity_333 ⊢
  have hA : ∀ a b, ht (x (a + b)) + ht (x (a - b)) ≤ 2 * ht (x a) + 2 * ht (x b) + 4 * (t * H + t) := by
    intro a b
    have h1 := hupImpl a b
    rw [hPowEqMatrix] at h1
    linarith
  have hB0 : ∀ a, 4 * ht (x a) ≤ (t * H + t) + ht (x (a + a)) + ht (x 0) := by
    intro a
    have h1 := hlowImpl a
    rw [mulIffEval, hPowEqMatrix, sub_self] at h1
    push_cast at h1
    linarith
  have h00Impl : 2 * ht (x 0) ≤ t * H + t := by
    have h1 := hB0 0
    rw [add_zero] at h1
    linarith
  have hB : ∀ a b, 2 * ht (x a) + 2 * ht (x b) ≤ ht (x (a + b)) + ht (x (a - b)) + 4 * (t * H + t) := by
    intro a b
    have h1 := hA (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := hB0 a
    have h3 := hB0 b
    linarith
  have hneg : ∀ a b : T, a + -b = a - b ∧ a - -b = a + b := fun a b => ⟨by abel, by abel⟩
  obtain ⟨q1Impl, q2Impl⟩ := fderivGt T (ht ∘ x) (4 * (t * H + t)) (fun a => (hk ι ι (x a) 0).1) (by
    intro a b
    have h1 := hA a b
    have h2 := hB a b
    have h3 := hA a (-b)
    have h4 := hB a (-b)
    rw [(hneg a b).1, (hneg a b).2] at h3 h4
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith)
  refine ⟨q1Impl, fun a => ?_⟩
  have h1 := (abs_le.1 (q2Impl a)).2
  simp only [Function.comp_apply] at h1
  have h2 := hB 0 a
  have h3 := hA 0 (-a)
  rw [(hneg 0 a).1, (hneg 0 a).2] at h3
  linarith

end CanonicalHeights.P.AppendEquivProdUnivAddTheory

theorem CanonicalHeights.P.canonicalHeights_12 (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (logLeNatAbs : CanonicalHeights.LogCondition_5) (spanBound : CanonicalHeights.ValuationSubringVolumeCondition) (fderivGt : CanonicalHeights.SubringMonomialIsOfFinAdCondition) : CanonicalHeights.SubringMonomialFinrankCondition := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  exact CanonicalHeights.P.AppendEquivProdUnivAddTheory.sMemEval canonicalHeights_6 hk logLeNatAbs spanBound fderivGt x L G m.le.1 e.expIdentity e.cut
