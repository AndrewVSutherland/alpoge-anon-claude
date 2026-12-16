module
public import P.DiophantineApplications.CurveDerivativeSizes.LiftConditionCondition
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open NumberField Height Real Module MvPolynomial Arithmetic.V.EffectiveForm AdmissibleAbsValues AbcStatement

variable {K : Type} [Field K]

private lemma natAbsIsNonarchimedean_2 (v : AbsoluteValue K ℝ) (k : ℤ) : v (k : K) ≤ k.natAbs := by
  have hnatImpl : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using hnatImpl m
  · simpa [map_neg_eq_map] using hnatImpl m

private lemma powLeMax_9 {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b) {s : κ →₀ ℕ} (hs : s ∈ Q.support)
    (z : κ → K) : v (∏ i ∈ s.support, z i ^ s i) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  classical
  have hdegImpl : ∀ i, s i ≤ b := by
    intro i
    refine le_trans ?_ ((le_totalDegree hs).trans hQ)
    by_cases hi : i ∈ s.support
    · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  rw [map_prod]
  calc ∏ i ∈ s.support, v (z i ^ s i) ≤ ∏ i ∈ s.support, max (v (z i)) 1 ^ b := by
        refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => ?_
        rw [map_pow]
        calc v (z i) ^ s i ≤ max (v (z i)) 1 ^ s i :=
              pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
          _ ≤ max (v (z i)) 1 ^ b := pow_le_pow_right₀ (le_max_right _ _) (hdegImpl i)
    _ ≤ ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.prod_sdiff (Finset.subset_univ s.support)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _))

private lemma mvPolynomialLeSupport_2 {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Bounded b Q) (z : κ → K) :
    v (aeval z Q) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  calc v (∑ s ∈ Q.support, algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i)
      ≤ ∑ s ∈ Q.support, v (algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i) :=
        v.sum_le _ _
    _ ≤ ∑ s ∈ Q.support, ((Q.coeff s).natAbs : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [map_mul, eq_intCast]
        exact mul_le_mul (natAbsIsNonarchimedean_2 v _) (powLeMax_9 v hQ.1 hs z) (v.nonneg _)
          (by positivity)
    _ = ((∑ s ∈ Q.support, (Q.coeff s).natAbs : ℕ) : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
        gcongr
        exact_mod_cast hQ.2

private lemma mvPolynomialLeMax {κ : Type} [Fintype κ] {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) {b : ℕ} {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b)
    (z : κ → K) : v (aeval z Q) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  rcases Q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    positivity
  refine (hvImpl.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun s hs => ?_)
  rw [map_mul, eq_intCast]
  calc v (Q.coeff s : K) * v (∏ i ∈ s.support, z i ^ s i)
      ≤ 1 * ∏ c, max (v (z c)) 1 ^ b :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (f := ⇑v) (by simp) (map_one v)
          (fun a => map_neg_eq_map v a) hvImpl) (powLeMax_9 v hQ hs z) (v.nonneg _) zero_le_one
    _ = ∏ c, max (v (z c)) 1 ^ b := one_mul _

variable [AdmissibleAbsValues K]

private lemma nonarchAbsValInProof_2 (x : K) (D : ℕ) :
    (fun v : nonarchAbsVal (K := K) => max (v.val x) 1 ^ D).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v hvImpl => ?_
  rw [Function.mem_mulSupport] at hvImpl ⊢
  intro h
  apply hvImpl
  simp [h]

private lemma hasFiniteMulSupportAdmissibleAbs {ι : Type} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (fun v : nonarchAbsVal (K := K) => ⨆ j, v.val (y j)).HasFiniteMulSupport := by
  obtain ⟨j₀, hMulLeAdd⟩ := Function.ne_iff.mp hy
  have hfin : (⋃ j : {j // y j ≠ 0},
      Function.mulSupport fun v : nonarchAbsVal (K := K) => v.val (y j)).Finite :=
    Set.finite_iUnion fun j => AdmissibleAbsValues.hasFiniteMulSupport j.prop
  refine hfin.subset fun v hvImpl => ?_
  by_contra hnot
  have h1 : ∀ j, y j ≠ 0 → v.val (y j) = 1 := fun j hj => by
    by_contra h
    exact hnot (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, Function.mem_mulSupport.mpr h⟩)
  apply Function.mem_mulSupport.mp hvImpl
  have : Nonempty ι := ⟨j₀⟩
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · rcases eq_or_ne (y j) 0 with h | h
    · simp [h]
    · exact (h1 j h).le
  · exact le_ciSup_of_le (Finite.bddAbove_range _) j₀ (h1 j₀ hMulLeAdd).ge

private lemma mulHeightLeTotalWeight_7 {ι κ : Type} [Finite ι] [Fintype κ] (y : ι → K)
    (z : κ → K) {C : ℝ} (hC : 1 ≤ C) (D : ℕ)
    (hExpBound_8 : ∀ v : AbsoluteValue K ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D)
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D) :
    mulHeight y ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
  have hR : 1 ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Finset.one_le_prod₀ fun c _ => one_le_pow₀ (one_le_mulHeight₁ _))
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hR
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  have hFinrankEqSubmodule : ∀ c, (fun v : nonarchAbsVal (K := K) => max (v.val (z c)) 1).HasFiniteMulSupport :=
    fun c => by simpa using nonarchAbsValInProof_2 (z c) 1
  have hOfInjectiveIdentity : (fun v : nonarchAbsVal (K := K) =>
      ∏ c, max (v.val (z c)) 1 ^ D).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod (fun c => nonarchAbsValInProof_2 (z c) D) _
  have e1 : (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod =
      C ^ totalWeight K * ∏ c, (archAbsVal.map fun v => max (v (z c)) 1).prod ^ D := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [Multiset.prod_map_pow, totalWeight]
  have e2 : ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D =
      ∏ c, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (z c)) 1) ^ D := by
    rw [finprod_prod_comm _ _ fun c _ => nonarchAbsValInProof_2 (z c) D]
    exact Finset.prod_congr rfl fun c _ => (finprod_pow (hFinrankEqSubmodule c) D).symm
  rw [mulHeight_eq hy]
  calc (archAbsVal.map fun v => ⨆ j, v (y j)).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (y j)
      ≤ (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
            fun v _ => ciSup_le (hExpBound_8 v)
        · exact finprod_le_finprod₀ (hasFiniteMulSupportAdmissibleAbs hy)
            (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) hOfInjectiveIdentity
            fun v => ciSup_le (hnon v.val (isNonarchimedean _ v.prop))
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
        · exact Multiset.prod_map_nonneg fun v _ => by positivity
    _ = C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
        rw [e1, e2]
        simp only [Height.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring

theorem aevalHydef : NumberFieldMvPolynomialCondition_98 := by
  intro F σ _ _ _ g a x ha
  set y : F := aeval x a with hydef
  have hMb : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ c, max (v (x c)) 1 ^ g :=
    fun v => Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _)
  have hC : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  have hExpBound_8 : ∀ v : AbsoluteValue F ℝ, ∀ j,
      v (![y, 1] j) ≤ 2 ^ g * ∏ c, max (v (x c)) 1 ^ g := by
    intro v j
    fin_cases j
    · exact mvPolynomialLeSupport_2 v ha x
    · simpa using one_le_mul_of_one_le_of_one_le hC (hMb v)
  have hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → ∀ j,
      v (![y, 1] j) ≤ ∏ c, max (v (x c)) 1 ^ g := by
    intro v hvImpl j
    fin_cases j
    · exact mvPolynomialLeMax hvImpl ha.1 x
    · simpa using hMb v
  have hSMemPadicAlgCl := mulHeightLeTotalWeight_7 ![y, 1] x hC g hExpBound_8 hnon
  rw [← mulHeight₁_eq_mulHeight] at hSMemPadicAlgCl
  have hLogEqBy_9 : logHeight₁ y ≤ totalWeight F * (g * log 2) + g * ∑ c, logHeight₁ (x c) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    calc log (mulHeight₁ y)
        ≤ log (((2 : ℝ) ^ g) ^ totalWeight F * ∏ c, mulHeight₁ (x c) ^ g) :=
          log_le_log (mulHeight₁_pos y) hSMemPadicAlgCl
      _ = totalWeight F * (g * log 2) + g * ∑ c, logHeight₁ (x c) := by
          rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
            log_prod (fun c _ => by positivity)]
          simp [log_pow, logHeight₁_eq_log_mulHeight₁, Finset.mul_sum]
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by
    rw [NumberField.totalWeight_eq_finrank]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLogIdentity_3 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hS0 : 0 ≤ (∑ c, logHeight₁ (x c)) / finrank ℚ F := by
    have : 0 ≤ ∑ c, logHeight₁ (x c) := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _
    positivity
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  unfold ht
  rw [← Finset.sum_div]
  calc logHeight₁ y / finrank ℚ F
      ≤ (finrank ℚ F * (g * log 2) + g * ∑ c, logHeight₁ (x c)) / finrank ℚ F := by
        rw [hw] at hLogEqBy_9
        exact div_le_div_of_nonneg_right hLogEqBy_9 hd.le
    _ = g * log 2 + g * ((∑ c, logHeight₁ (x c)) / finrank ℚ F) := by
        field_simp
    _ ≤ g * (1 + (∑ c, logHeight₁ (x c)) / finrank ℚ F) := by
        rw [mul_add]
        nlinarith [mul_le_mul_of_nonneg_left hLogIdentity_3 hg]

end Corollaries.Curves
