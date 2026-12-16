import P.EffectiveHeightBounds.FormHeights.Kappa40
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem logBound_423 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have differentiableOnEqExp : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have hdivImpl : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hdivImpl, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp hn]

omit [NumberField K] in
private theorem linearIndependentGt_10 (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => succInProof (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, hEBound_2, hMvPolynomialEqZero⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • succInProof (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hEBound_2, zero_smul, zero_add]
    simpa only [hMvPolynomialEqZero] using hg
  have hcoord : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, succInProof, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hEBound_2
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hcoord s
      rw [hEBound_2, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hcoord j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← hMvPolynomialEqZero i]
  exact hG _

omit [NumberField K] in
private theorem succIdentity_10 {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    succInProof n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, succInProof]
    linear_combination hx
  · simp [dotProduct, succInProof, Fin.succ_ne_zero, Fin.succ_inj]

theorem singletonNonemptyCard : NumberFieldUnivConditionCondition := by
  classical
  intro K _ _ n hn x hsum hValuationLeOne
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := hValuationLeOne {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have hElim := succIdentity_10 x hsum
  have polynomialInProof_118 : ∀ (w : InfinitePlace K) r,
      w (succInProof n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [hElim r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hVolumeIdentity : ∀ (v : FinitePlace K) r,
      v (succInProof n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [hElim r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hSuccIdentity_3 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hIccEqMemIcc : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm w x := fun w => exists_eq_ciSup_of_finite
  have hInstFintypeNeZero : ∀ v : FinitePlace K, ∃ k, v (x k) = finiteNorm v x := fun v => exists_eq_ciSup_of_finite
  choose matrixInProof_172 hIccEqMemIcc using hIccEqMemIcc
  choose instFintypeInProof hInstFintypeNeZero using hInstFintypeNeZero
  have hInfiniteNormIdentity_3 : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => by
    rw [← hIccEqMemIcc w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have hFiniteNormIdentity_4 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => by
    rw [← hInstFintypeNeZero v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have haveILimUnder : ∀ w : InfinitePlace K, infiniteNorm w x ≤ n * infiniteNorm w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infiniteNorm w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infiniteNorm w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · change w (x 0) ≤ _
      rw [hSuccIdentity_3, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have onePointData : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 * finiteNorm v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finiteNorm v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finiteNorm v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    change v (x 0) ≤ _
    rw [hSuccIdentity_3, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finiteNorm v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have hsubr : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace
      K)) :=
    fun r v hvImpl => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, hvImpl⟩))
  have hFinsumMemEqFiniteToFinsetSum : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v hvImpl r
    by_contra h
    exact hvImpl (Finset.mem_coe.mp (hsubr r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with hPdef
  have hnPImpl : ∀ v, ¬ P v → ∀ r, finiteNorm v x = v (x r) := by
    intro v hvImpl r
    simp only [hPdef, not_exists, not_not] at hvImpl
    unfold finiteNorm
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => hvImpl i r]
    exact ciSup_const
  have hPU : ∀ v, P v → v ∈ U := by
    intro v hvImpl
    by_contra h
    obtain ⟨i, j, hij⟩ := hvImpl
    exact hij (by rw [hFinsumMemEqFiniteToFinsetSum v h i, hFinsumMemEqFiniteToFinsetSum v h j])
  set T := U.filter P with hTdef
  refine ⟨T, fun w => (matrixInProof_172 w).succAbove, fun v => (instFintypeInProof v).succAbove,
    And.intro (fun w => linearIndependentGt_10 n _)
      (fun v _ => linearIndependentGt_10 n _), ?_, ?_⟩
  ·
    unfold idealAbsNorm logRadical
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), hTdef, Finset.sum_filter]
    intro v hvImpl
    rw [Function.mem_support] at hvImpl
    refine Finset.mem_coe.mpr (hPU v ?_)
    by_contra h
    exact hvImpl (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have hd0Impl : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have hMulSupportEqBy : Function.mulSupport (fun v : FinitePlace K => finiteNorm v x) ⊆ (U : Set (FinitePlace
        K)) := by
      intro v hvImpl
      by_contra h
      apply Function.mem_mulSupport.mp hvImpl
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (hPU v hp))
      rw [hnPImpl v hP 0, hFinsumMemEqFiniteToFinsetSum v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have hLogEqInfinitePlace_2 : Real.log (relativeLogHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        ∑ v ∈ U, Real.log (finiteNorm v x) := by
      unfold relativeLogHeight
      rw [finprod_eq_prod_of_mulSupport_subset _ hMulSupportEqBy]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hInfiniteNormIdentity_3 w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (hFiniteNormIdentity_4 v).ne'),
        Real.log_prod fun w _ => (pow_pos (hInfiniteNormIdentity_3 w) _).ne', Real.log_prod fun v _ => (hFiniteNormIdentity_4
            v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (hsubr r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finiteNorm v x) with he
    have hLogIdentity_106 : ∑ v ∈ U, Real.log (finiteNorm v x) = ∑ v ∈ T, Real.log (finiteNorm v x) + e := by
      rw [he, hTdef, Finset.sum_filter_add_sum_filter_not]
    have hLogIdentity_212 : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← hTdef]
      congr 1
      exact Finset.sum_congr rfl fun v hvImpl => by rw [hnPImpl v (Finset.mem_filter.mp hvImpl).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infiniteNorm w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
          w (succInProof n ((matrixInProof_172 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [polynomialInProof_118]
      rw [← hIccEqMemIcc w]
      exact logBound_423 (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (matrixInProof_172 w) hn0Impl (by show w (x (matrixInProof_172 w)) ≤ _; rw [hIccEqMemIcc w]; exact haveILimUnder w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finiteNorm v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (succInProof n ((instFintypeInProof v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [hVolumeIdentity]
      rw [← hInstFintypeNeZero v]
      have := logBound_423 (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (instFintypeInProof v) one_pos (by show v (x (instFintypeInProof v)) ≤ _; rw [hInstFintypeNeZero v]; exact onePointData v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have hPolynomialIdentity_7 : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
            w (succInProof n ((matrixInProof_172 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by
          rw [Finset.mul_sum]))
      rw [← hmult, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have hBEqDep : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finiteNorm v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (succInProof n ((instFintypeInProof v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have hInfinitePlaceMult_3 : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, hLogIdentity_212 r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold infinitePlaceMult_4 affineHeight
    beta_reduce
    rw [← hd, le_div_iff₀ hd0Impl]
    have hgoal : (((n : ℝ) + 1) * (Real.log (relativeLogHeight x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (relativeLogHeight x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, hLogEqInfinitePlace_2, hLogIdentity_106]
    linarith [hPolynomialIdentity_7, hBEqDep, hInfinitePlaceMult_3]

end ExplicitBounds.SubspaceTheorem
