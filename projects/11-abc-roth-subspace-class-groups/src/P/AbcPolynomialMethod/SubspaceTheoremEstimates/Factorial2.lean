import P.AbcPolynomialMethod.SubspaceTheoremEstimates.InfinitePlaceLeFinrank
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ISupNonnegUnfold
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

def factorialInProof_108 (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem logLeFactorial_2 {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (factorialInProof_108 n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have hnqr : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have hQ1Impl : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ hq1Impl
  have hfac1 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with hArgIdentity
  set Q : ℝ := (q : ℝ) ^ n with hQEqAdd
  have hC : (factorialInProof_108 n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [factorialInProof_108, hArgIdentity, hQEqAdd]
    push_cast
    ring
  have hAddBound_16 : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have hFinitePlace : (n : ℝ) ≤ F := by linarith
  have hFMemIntermediateField : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have hFactorialIdentity_12 : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have hl1Impl : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have hLogEqLogNonneg_7 : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hn1 hfac1)
  have hl2Impl : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogEqLogNonneg : 0 ≤ Real.log n.factorial := Real.log_nonneg hfac1
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmqImpl : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have hqqImpl : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have coeffInProof_59 : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have coefficientNormInProof : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^
      2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
        rw [hm]; nlinarith
    have hAddIdentity_160 : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha coeffInProof_59
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right hAddIdentity_160 (mul_nonneg (sq_nonneg _)
          hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have hT2Impl : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul hmqImpl hl1Impl hLogEqLogNonneg_7 (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have coefficientNormMvPolynomial : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have hinImpl : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add hl2Impl (mul_le_mul_of_nonneg_right hFinitePlace coeffInProof_59)
    have hLogEqAddNonneg : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg hLogEqLogNonneg (mul_nonneg (by
        linarith) coeffInProof_59)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul hmqImpl (mul_le_mul_of_nonneg_left hinImpl (by linarith)) (mul_nonneg (by linarith)
              hLogEqAddNonneg) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hqqImpl (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem factorialInProof_102 : NumberFieldFinitePlaceCondition_9 factorialInProof_108 := by
  classical
  intro K _ _ n q L hn hnq hgen x hx hOneLeLog
  have hd0Impl : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hLeOfLtIdentity_2 : n ≤ q := le_of_lt hnq
  have hL0Impl : ∀ j, L j ≠ 0 := fun j h => hOneLeLog j (by rw [h, zero_dotProduct])
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hdetImpl : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i)
      j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have pullInProof_23 : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := pullInProof_23.toFinset with hU
  have hMulEqE : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz hz0Impl v hvImpl
    by_contra h
    exact hvImpl (pullInProof_23.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, hz0Impl⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    hMulEqE _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have presheafInProof_2 : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    hMulEqE _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have hToRingHomEqBy : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    hMulEqE _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (hOneLeLog j)
  have hUdImpl : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    hMulEqE _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have hInjectiveIdentity_15 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < infiniteNorm w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y
        i))) i)
  have hFiniteNormEqBy : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < finiteNorm v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y
        i))) i)
  have hxU : ∀ v, v ∉ U → finiteNorm v x = 1 := fun v hvImpl =>
    finiteNormEqOne hx v fun i h => hUx i h v hvImpl
  have hLU : ∀ v, v ∉ U → ∀ j, finiteNorm v (L j) = 1 := fun v hvImpl j =>
    finiteNormEqOne (hL0Impl j) v fun i h => presheafInProof_2 j i h v hvImpl
  have hb0Impl : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
          v.maximalIdeal.ne_bot)))
  have hVNotMem_2 : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v hvImpl
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v hvImpl, hLU v hvImpl j, hToRingHomEqBy j v hvImpl]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) with hT
  have hLogBound_39 : finitePlaceMin L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) := by
    unfold finitePlaceMin
    rw [div_mul_cancel₀ _ hd0Impl.ne']
    refine finsum_eq_sum_of_support_subset _ fun v hvImpl => ?_
    by_contra h
    apply hvImpl
    show min _ _ = 0
    rw [hVNotMem_2 v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (hb0Impl v)]
  have hLogBound_37 : Real.log (idealAbsNorm T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal :
      ℝ) := by
    unfold idealAbsNorm
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)
  have hNormEqLog_2 : ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) +
        (finitePlaceMin L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (idealAbsNorm T)) := by
    rw [hLogBound_39, hLogBound_37, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v hvImpl => by
        rw [hT] at hvImpl
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp hvImpl).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v hvImpl => min_eq_right (not_lt.mp (Finset.mem_filter.mp hvImpl).2)
    linarith
  have hInfinitePlaceInjective : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    existsInjectiveRange hLeOfLtIdentity_2 (fun j => w (L j ⬝ᵥ x))
  have hFinitePlaceInjective : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    existsInjectiveRange hLeOfLtIdentity_2 (fun j => v (L j ⬝ᵥ x))
  choose infinitePlaceInProof_42 posLogInProof_5 posLogInProof_6 using hInfinitePlaceInjective
  choose submoduleZMod_2 submoduleZMod_149 submoduleZMod_146 using hFinitePlaceInjective
  refine ⟨T, infinitePlaceInProof_42, submoduleZMod_2, ⟨fun w => hgen _ (posLogInProof_5 w), fun v _ => hgen _ (submoduleZMod_149 v)⟩, ?_⟩
  have hInfinitePlace_17 : ∀ w : InfinitePlace K,
      ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det)) := fun w =>
    logBound_150 w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => sumLeCard_7 w t f B hB h) hn L x hx hOneLeLog (infinitePlaceInProof_42 w) (posLogInProof_5 w) (posLogInProof_6 w)
      (InfinitePlace.pos_iff.mpr (hdetImpl _ (posLogInProof_5 w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have hFinitePlace_16 : ∀ v : FinitePlace K,
      ∑ j, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det)) := fun v =>
    logBound_150 v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => sumLeM v t f B hB h) hn L x hx hOneLeLog (submoduleZMod_2 v) (submoduleZMod_149 v) (submoduleZMod_146 v)
      (FinitePlace.pos_iff.mpr (hdetImpl _ (submoduleZMod_149 v))) (mul_pos one_pos one_pos)
  have hLogEqInfinitePlace : Real.log (relativeLogHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
      ∑ v ∈ U, Real.log (finiteNorm v x) := logEqInfinitePlace_2 x U (hInjectiveIdentity_15 x hx) (hFiniteNormEqBy x hx) hxU
  have hG : ∀ j, Real.log (relativeLogHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := infinitePlaceEqZero_5 (hOneLeLog j) U (hToRingHomEqBy j)
    have hnn := infinitePlaceNonneg_2 (hL0Impl j) U (fun i h v hvImpl => presheafInProof_2 j i h v hvImpl)
    have equivRefl : ∀ w : InfinitePlace K, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (infiniteNorm w x) + Real.log (infiniteNorm w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (hInjectiveIdentity_15 x hx w) (hInjectiveIdentity_15 (L j) (hL0Impl j) w)).ne'
        (InfinitePlace.pos_iff.mpr (hOneLeLog j)).ne', Real.log_mul (hInjectiveIdentity_15 x hx w).ne' (hInjectiveIdentity_15 (L j) (hL0Impl
            j) w).ne']
    have iooCarrier : ∀ v : FinitePlace K, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (finiteNorm v x) + Real.log (finiteNorm v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (hFiniteNormEqBy x hx v) (hFiniteNormEqBy (L j) (hL0Impl j) v)).ne'
        (FinitePlace.pos_iff.mpr (hOneLeLog j)).ne', Real.log_mul (hFiniteNormEqBy x hx v).ne' (hFiniteNormEqBy (L j) (hL0Impl
            j) v).ne']
    rw [hLogEqInfinitePlace]
    simp only [equivRefl, iooCarrier, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (relativeLogHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (relativeLogHeight x) = ∑ _j : Fin q, Real.log (relativeLogHeight x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x * infiniteNorm w (L j) /
          w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _
              => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j
      ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [hInfinitePlace_17 w])
              (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have hMap_2 : ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L
            j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (submoduleZMod_2 v
              i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [hFinitePlace_16 v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have hMvPolynomialNonneg : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have valuationSubringInProof_116 : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (infinitePlaceInProof_42 w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (submoduleZMod_2 v))
    linarith
  have hInfinitePlaceMult_4 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (valuationSubringInProof_116 w) hMvPolynomialNonneg]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L
                  j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆
                  j, infiniteNorm w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i)
                      j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hmult]
          ring
  have hSumMemLog : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j,
      finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (submoduleZMod_2 v
              i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L
          j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L
            (s i) j).det)⁻¹ := by
    have hLogIdentity_211 : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm
           v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [hLogIdentity_211]; linarith [mul_le_mul_of_nonneg_left (hDF v) hMvPolynomialNonneg]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v
          (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg hMvPolynomialNonneg (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := infinitePlaceLeFinrank_4 hn L U presheafInProof_2
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))))) := by
    have hMulMemAdjoin : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [hMulMemAdjoin]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))))) :=
          Finset.sum_le_sum fun s _ => infinitePlaceLeFinrank_3 L s U (hUdImpl s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨hPosLog_15, hD0, -, -⟩ := iSupNonnegUnfold K n q L ∅
  have hErrBound := logLeFactorial_2 hn hLeOfLtIdentity_2 hPosLog_15
  have permInProof_12 : 1 + listHeight L ≤ listHeightLog L := by unfold listHeightLog; linarith
  have hC0Impl : (0 : ℝ) ≤ factorialInProof_108 n q := Nat.cast_nonneg _
  set matrixInProof_34 := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) with hSI
  set SmoothHypersurfacesImpl := ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))) with modMonomialInProof
  have hMatrixEqBy_20 : 0 ≤ matrixInProof_34 + SmoothHypersurfacesImpl := by
    rw [hSI, modMonomialInProof]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hAevalGtElim : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (matrixInProof_34 + SmoothHypersurfacesImpl) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * listHeight L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (matrixInProof_34 + SmoothHypersurfacesImpl))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * listHeight L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hSM hn0Impl)) hAevalGtElim) hMvPolynomialNonneg
  have h2 := mul_le_mul_of_nonneg_left hP hMvPolynomialNonneg
  have h4 := mul_le_mul_of_nonneg_left (hErrBound.trans (mul_le_mul_of_nonneg_left permInProof_12 hC0Impl)) hd0Impl.le
  have hkeyImpl : (q : ℝ) * Real.log (relativeLogHeight x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x))) +
      finitePlaceMin L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (idealAbsNorm T) +
      (factorialInProof_108 n q : ℝ) * listHeightLog L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, hNormEqLog_2, hI2, hMap_2, hInfinitePlaceMult_4, hSumMemLog, h1, h2, h3, h4]
  have hdd : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd0Impl.ne'
  show (q : ℝ) * (Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      finitePlaceMin L x - (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) +
      (factorialInProof_108 n q : ℝ) * listHeightLog L
  calc (q : ℝ) * (Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (relativeLogHeight x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x))) +
      finitePlaceMin L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (idealAbsNorm T) +
      (factorialInProof_108 n q : ℝ) * listHeightLog L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hkeyImpl (inv_nonneg.mpr hd0Impl.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K :
            ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ
                  K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by
                  ring, hdd]
        ring

end ExplicitBounds.SubspaceTheorem
