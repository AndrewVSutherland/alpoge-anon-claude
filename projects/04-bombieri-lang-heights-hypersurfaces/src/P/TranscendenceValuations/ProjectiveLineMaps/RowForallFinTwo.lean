import P.TranscendenceValuations.ProjectiveLineMaps.HcoordEach

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.M
open Polynomial Height Module

section Field
variable {K : Type} [Field K]

def logHeightLeFinrank (n : ℕ) (A : K[X]) (v : Fin 2 → K) : K :=
  ∑ t ∈ Finset.range (n + 1), A.coeff t * (v 0 ^ t * v 1 ^ (n - t))

theorem evalIdentity_465 (n : ℕ) (A : K[X]) (hA : A.natDegree ≤ n) (v : Fin 2 → K) (h1 : v 1 ≠ 0) :
    logHeightLeFinrank n A v = v 1 ^ n * A.eval (v 0 / v 1) := by
  rw [logHeightLeFinrank, eval_eq_sum_range' (by omega : A.natDegree < n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ n := by simp at ht; omega
  have hp : v 1 ^ n = v 1 ^ (n - t) * v 1 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht']
  rw [hp, div_pow]
  field_simp

theorem coeffIdentity_271 (n : ℕ) (A : K[X]) (v : Fin 2 → K) (h1 : v 1 = 0) :
    logHeightLeFinrank n A v = A.coeff n * v 0 ^ n := by
  rw [logHeightLeFinrank, Finset.sum_eq_single n]
  · simp
  · intro t ht subIff_4
    have : 0 < n - t := by simp at ht; omega
    simp [h1, zero_pow this.ne']
  · intro h; simp at h

theorem addEqMul_59 (n m : ℕ) (A B : K[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ m)
    (v : Fin 2 → K) : logHeightLeFinrank (n + m) (A * B) v = logHeightLeFinrank n A v * logHeightLeFinrank m B v := by
  by_cases h1 : v 1 = 0
  · rw [coeffIdentity_271 _ _ _ h1, coeffIdentity_271 _ _ _ h1, coeffIdentity_271 _ _ _ h1,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [evalIdentity_465 _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ h1, evalIdentity_465 _ _ hA _ h1,
      evalIdentity_465 _ _ hB _ h1, eval_mul, pow_add]
    ring

theorem addIdentity_636 (n : ℕ) (A B : K[X]) (v : Fin 2 → K) : logHeightLeFinrank n (A + B) v = logHeightLeFinrank n A v + logHeightLeFinrank n B v := by
  simp [logHeightLeFinrank, add_mul, Finset.sum_add_distrib]

theorem mulIdentity_1277 (n : ℕ) (a : K) (A : K[X]) (v : Fin 2 → K) : logHeightLeFinrank n (C a * A) v = a * logHeightLeFinrank n A v := by
  simp [logHeightLeFinrank, Finset.mul_sum, mul_assoc]

theorem powIdentity_583 (n : ℕ) (v : Fin 2 → K) : logHeightLeFinrank n (X ^ n) v = v 0 ^ n := by
  rw [logHeightLeFinrank, Finset.sum_eq_single n]
  · simp
  · intro t _ subIff_4; simp [coeff_X_pow, subIff_4]
  · intro h; simp at h

theorem powIdentity_812 (n : ℕ) (v : Fin 2 → K) : logHeightLeFinrank n (1 : K[X]) v = v 1 ^ n := by
  rw [logHeightLeFinrank, Finset.sum_eq_single 0]
  · simp
  · intro t _ ht0Impl; simp [coeff_one, ht0Impl]
  · intro h; simp at h

def rowInProof_5 (n : ℕ) (v : Fin 2 → K) (t : Fin (n + 1)) : K := v 0 ^ (t : ℕ) * v 1 ^ (n - t)

theorem valueNeZero_661 (n : ℕ) {v : Fin 2 → K} (hvImpl : v ≠ 0) : rowInProof_5 n v ≠ 0 := by
  intro h
  apply hvImpl
  have h1 : v 0 ^ n * v 1 ^ (n - n) = 0 := congrFun h (Fin.last n)
  have h2 : v 0 ^ 0 * v 1 ^ (n - 0) = 0 := congrFun h ⟨0, n.succ_pos⟩
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [pow_zero, one_mul, Nat.sub_zero] at h2
  exact funext (Fin.forall_fin_two.mpr ⟨by_contra fun h => pow_ne_zero n h h1, by_contra fun h => pow_ne_zero n h h2⟩)


abbrev rowInProof_9 (n : ℕ) := Option (Fin 2 × Fin 2 × Fin (n + 1))

abbrev rowInProof (n : ℕ) := Fin 2 × Fin (n + (n + 1) + 1)

def yMemTarget (n : ℕ) (k : Fin 2) : ℕ := if k = 0 then n + (n + 1) else 0

def row (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (i : rowInProof n) : rowInProof_9 n → K
  | none => if (i.2 : ℕ) = yMemTarget n i.1 then c₀ else 0
  | some p => if p.1 = i.1 ∧ (p.2.2 : ℕ) ≤ i.2 then (P p.2.1).coeff (i.2 - p.2.2) else 0

def expAevalIdentity (n : ℕ) (c : rowInProof_9 n → K) (k j : Fin 2) : K[X] :=
  ∑ t : Fin (n + 1), C (c (some (k, j, t))) * X ^ (t : ℕ)

theorem coeffIdentity_227 (n : ℕ) (c : rowInProof_9 n → K) (k j : Fin 2) (t : Fin (n + 1)) :
    (expAevalIdentity n c k j).coeff t = c (some (k, j, t)) := by
  simp [expAevalIdentity, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem natDegreeLeN_13 (n : ℕ) (c : rowInProof_9 n → K) (k j : Fin 2) : (expAevalIdentity n c k j).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem rowEqCoeff (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (c : rowInProof_9 n → K) (k : Fin 2)
    (e : Fin (n + (n + 1) + 1)) :
    row n P c₀ (k, e) ⬝ᵥ c =
      (∑ j, expAevalIdentity n c k j * P j).coeff e + (if (e : ℕ) = yMemTarget n k then c₀ else 0) * c none := by
  rw [dotProduct, Fintype.sum_option, add_comm]
  congr 1
  simp only [row, expAevalIdentity, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  · intro k' _ hk'; simp [hk']
  · simp

theorem sumEqZero_55 (n : ℕ) (P : Fin 2 → K[X]) (hdegImpl : ∀ j, (P j).natDegree ≤ n + 1) (c₀ : K)
    (c : rowInProof_9 n → K) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) (k : Fin 2) :
    ∑ j, expAevalIdentity n c k j * P j + C (c₀ * c none) * X ^ yMemTarget n k = 0 := by
  ext e
  rw [coeff_add, coeff_C_mul_X_pow, coeff_zero]
  by_cases he : e < n + (n + 1) + 1
  · have := hc (k, ⟨e, he⟩)
    rw [rowEqCoeff] at this
    simpa [ite_mul] using this
  · have hd : (∑ j, expAevalIdentity n c k j * P j).natDegree ≤ n + (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_mul_le.trans (add_le_add (natDegreeLeN_13 n c k j) (hdegImpl j))
    have h1 : (∑ j, expAevalIdentity n c k j * P j).coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : e ≠ yMemTarget n k := by unfold yMemTarget; split_ifs <;> omega
    rw [h1, if_neg h2, add_zero]

theorem valueNeZero_308 (n : ℕ) (P : Fin 2 → K[X]) (hdegImpl : ∀ j, (P j).natDegree ≤ n + 1)
    (hcop : IsCoprime (P 0) (P 1)) (htop : (P 0).coeff (n + 1) ≠ 0 ∨ (P 1).coeff (n + 1) ≠ 0)
    (c₀ : K) (c : rowInProof_9 n → K) (hc0 : c ≠ 0) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) : c none ≠ 0 := by
  intro h0
  have hA : ∀ k j, expAevalIdentity n c k j = 0 := by
    intro k
    have e := sumEqZero_55 n P hdegImpl c₀ c hc k
    rw [h0, mul_zero, map_zero, zero_mul, add_zero, Fin.sum_univ_two] at e
    have hd : ∀ j, (expAevalIdentity n c k j).natDegree < n + 1 := fun j => Nat.lt_succ_of_le (natDegreeLeN_13 n c k j)
    rcases htop with h | h
    · have hNatDegreeLeN : (P 0).natDegree = n + 1 := le_antisymm (hdegImpl 0) (le_natDegree_of_ne_zero h)
      have hP0 : P 0 ≠ 0 := fun h' => h (by simp [h'])
      have h1 : expAevalIdentity n c k 1 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [hNatDegreeLeN]; exact hd 1)
        exact hcop.dvd_of_dvd_mul_right ⟨-(expAevalIdentity n c k 0), by linear_combination e⟩
      have h0Impl : expAevalIdentity n c k 0 = 0 := by
        rw [h1, zero_mul, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hP0
      exact Fin.forall_fin_two.mpr ⟨h0Impl, h1⟩
    · have hNatDegreeLeN : (P 1).natDegree = n + 1 := le_antisymm (hdegImpl 1) (le_natDegree_of_ne_zero h)
      have hP1 : P 1 ≠ 0 := fun h' => h (by simp [h'])
      have h0Impl : expAevalIdentity n c k 0 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [hNatDegreeLeN]; exact hd 0)
        exact hcop.symm.dvd_of_dvd_mul_right ⟨-(expAevalIdentity n c k 1), by linear_combination e⟩
      have h1 : expAevalIdentity n c k 1 = 0 := by
        rw [h0Impl, zero_mul, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hP1
      exact Fin.forall_fin_two.mpr ⟨h0Impl, h1⟩
  apply hc0
  funext o
  rcases o with _ | ⟨k, j, t⟩
  · exact h0
  · have := congrArg (fun p => p.coeff t) (hA k j)
    simpa [coeffIdentity_227] using this

theorem normalMemCoreCondition {ι κ : Type} [Fintype ι] [Fintype κ] (row : ι → κ → K)
    (h : Fintype.card ι < Fintype.card κ) : ∃ c : κ → K, c ≠ 0 ∧ ∀ i, row i ⬝ᵥ c = 0 := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of row)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this

end Field

section Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem localResolutionDataMatrix (n : ℕ) {v : Fin 2 → K} (hvImpl : v ≠ 0) :
    logHeight (rowInProof_5 n v) ≤ n * logHeight v := by
  have finiteIndexInProof_17 := logHeight_fun_prod_eq (K := K) (α := Fin n) (ι := fun _ => Fin 2) (x := fun _ => v)
    (fun _ => hvImpl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at finiteIndexInProof_17
  rw [← finiteIndexInProof_17]
  have : rowInProof_5 n v = (fun I : Fin n → Fin 2 => ∏ a, v (I a)) ∘
      (fun t : Fin (n + 1) => fun a : Fin n => if (a : ℕ) < t then 0 else 1) := by
    funext t
    have ht := t.isLt
    simp only [Function.comp, rowInProof_5]
    rw [Fin.prod_univ_eq_prod_range (fun a => v (if a < (t : ℕ) then 0 else 1)) n,
      Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [show (Finset.range n).filter (fun a => a < (t : ℕ)) = Finset.range t from by
        ext a; simp; omega]
      simp
    · rw [show (Finset.range n).filter (fun a => ¬ a < (t : ℕ)) = Finset.Ico (t : ℕ) n from by
        ext a; simp; omega]
      simp
  rw [this]
  exact logHeight_comp_le _ _

theorem logHeightBound_32 {α β : Type} [Finite α] [Finite β] (x : β → K) (y : α → K)
    (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b) : logHeight y ≤ logHeight x := by
  have : ∀ a, ∃ s : β ⊕ Unit, y a = Sum.elim x (0 : Unit → K) s := by
    intro a
    rcases h a with h | ⟨b, hb⟩
    · exact ⟨Sum.inr (), by simp [h]⟩
    · exact ⟨Sum.inl b, hb⟩
  choose g hg using this
  have hy : y = Sum.elim x (0 : Unit → K) ∘ g := funext hg
  rw [hy]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq x).le


end Height

section Main
variable {K : Type} [Field K] [NumberField K]

theorem finitePlaceLeInfinitePlace (h4 : mvPolynomialInProof_2.logHeightDistinct) (h0 : mvPolynomialInProof_2.modelInProof_2) (n : ℕ) (f : ProjectiveLineEndomorphism K (n + 1)) (v : Fin 2 → K)
    (hvImpl : v ≠ 0) :
    ((n : ℝ) + 1) * logHeight v ≤ finrank ℚ K * Real.log (((n : ℝ) + 1) * 2) +
      ((4 * n + 5) * formsHeight (n + 1) ![f.F, f.G] + finrank ℚ K * (4 * n + 5) ^ 2) +
      logHeight (f.arithmeticActionImpl v) := by
  obtain ⟨hP, hQ, hcop, htop, hcoefImpl, hact, -, hnz, -⟩ := h0 K (n + 1) f
  set cVImpl := formCoeffs (n + 1) ![f.F, f.G] with hcVImpl
  set J := formsHeight (n + 1) ![f.F, f.G] with hJImpl
  have hJ0Impl : 0 ≤ J := logHeight_nonneg _
  set PP : Fin 2 → K[X] := ![mvPolynomialInProof_2.existsDifferentiableOnMetric f.F, mvPolynomialInProof_2.existsDifferentiableOnMetric f.G] with logHeightInProof_11
  have hdegImpl : ∀ j, (PP j).natDegree ≤ n + 1 := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hcoe : ∀ j (k : Fin (n + 1 + 1)), (PP j).coeff k = cVImpl (j, k) :=
    Fin.forall_fin_two.mpr ⟨fun k => (hcoefImpl k).1.symm, fun k => (hcoefImpl k).2.symm⟩
  have hPolynomialIdentity_11 : ∀ j, logHeightLeFinrank (n + 1) (PP j) v = f.arithmeticActionImpl v j := by
    intro j
    rw [hact, logHeightLeFinrank, Finset.sum_range]
    simp only [hcoe]
  obtain ⟨p, hp⟩ : ∃ p, cVImpl p ≠ 0 := by
    rcases htop with h | h
    · exact ⟨(0, Fin.last _), by rw [← hcoe]; exact h⟩
    · exact ⟨(1, Fin.last _), by rw [← hcoe]; exact h⟩
  set c₀ := cVImpl p
  have hrows : ∀ i, logHeight (row n PP c₀ i) ≤ J := by
    intro i
    refine logHeightBound_32 cVImpl _ fun o => ?_
    rcases o with _ | ⟨k', j, t⟩
    · simp only [row]
      split_ifs
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl rfl
    · simp only [row]
      split_ifs with h
      · by_cases hm : (i.2 : ℕ) - t ≤ n + 1
        · exact Or.inr ⟨(j, ⟨(i.2 : ℕ) - t, by omega⟩), hcoe j ⟨_, _⟩⟩
        · exact Or.inl (coeff_eq_zero_of_natDegree_lt ((hdegImpl j).trans_lt (by omega)))
      · exact Or.inl rfl
  have hcard : Fintype.card (rowInProof n) < Fintype.card (rowInProof_9 n) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨c, hc0, hc⟩ := normalMemCoreCondition (row n PP c₀) hcard
  obtain ⟨c', hValueNonneg_36, hc', hHcRow⟩ := h4 K (rowInProof n) (rowInProof_9 n) (row n PP c₀) J c hJ0Impl hrows hc0 hc
  have hR : c' none ≠ 0 := valueNeZero_308 n PP hdegImpl hcop htop c₀ c' hValueNonneg_36 hc'
  set r : K := -(c₀ * c' none) with hr
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hp hR)
  have hidImpl : ∀ k, r * v k ^ (n + (n + 1)) =
      ∑ j, (∑ t : Fin (n + 1), c' (some (k, j, t)) * rowInProof_5 n v t) * f.arithmeticActionImpl v j := by
    intro k
    have hk := sumEqZero_55 n PP hdegImpl c₀ c' hc' k
    have hk' : ∑ j, expAevalIdentity n c' k j * PP j = C r * X ^ yMemTarget n k := by
      rw [hr, map_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hk
    have h1 := congrArg (fun A => logHeightLeFinrank (n + (n + 1)) A v) hk'
    simp only [Fin.sum_univ_two, addIdentity_636, mulIdentity_1277] at h1
    rw [addEqMul_59 n (n + 1) _ _ (natDegreeLeN_13 n c' k 0) (hdegImpl 0), addEqMul_59 n (n + 1) _ _ (natDegreeLeN_13 n c' k 1) (hdegImpl 1),
      hPolynomialIdentity_11, hPolynomialIdentity_11] at h1
    have hX : logHeightLeFinrank (n + (n + 1)) (X ^ yMemTarget n k) v = v k ^ (n + (n + 1)) := by
      revert k; rw [Fin.forall_fin_two]
      refine ⟨by simp [yMemTarget, powIdentity_583], by simp [yMemTarget, powIdentity_812]⟩
    have hA : ∀ j, logHeightLeFinrank n (expAevalIdentity n c' k j) v = ∑ t : Fin (n + 1), c' (some (k, j, t)) * rowInProof_5 n v t := by
      intro j; rw [logHeightLeFinrank, Finset.sum_range]; simp only [coeffIdentity_227, rowInProof_5]
    rw [Fin.sum_univ_two, ← hA, ← hA, ← hX, h1]
  set g : Fin 2 × (Fin (n + 1) × Fin 2) → rowInProof_9 n := fun q => some (q.1, q.2.2, q.2.1)
  set A := (r⁻¹ • c') ∘ g
  set z : Fin (n + 1) × Fin 2 → K := fun q => rowInProof_5 n v q.1 * f.arithmeticActionImpl v q.2
  have hfunImpl : (fun k => ∑ i, A (k, i) * z i) = v ^ (n + (n + 1)) := by
    funext k
    rw [Pi.pow_apply, ← mul_right_inj' hr0, hidImpl k]
    simp only [A, z, g, Function.comp, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have hlinImpl := logHeight_linearMap_apply_le A z
  rw [hfunImpl, logHeight_pow, NumberField.totalWeight_eq_finrank] at hlinImpl
  have coeffInProof_56 : logHeight A ≤ logHeight c' :=
    (logHeight_comp_le g _).trans (logHeight_smul_eq_logHeight c' (inv_ne_zero hr0)).le
  have hz : logHeight z = logHeight (rowInProof_5 n v) + logHeight (f.arithmeticActionImpl v) :=
    logHeight_fun_mul_eq (valueNeZero_661 n hvImpl) (hnz v hvImpl)
  have hm := localResolutionDataMatrix n hvImpl
  have hCardEqCardLeUniv_4 : (Fintype.card (rowInProof_9 n) : ℝ) = 4 * n + 5 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hZModEqBy_3 : (Nat.card (Fin (n + 1) × Fin 2) : ℝ) = ((n : ℝ) + 1) * 2 := by
    simp
  rw [hCardEqCardLeUniv_4] at hHcRow
  rw [hZModEqBy_3, hz] at hlinImpl
  have hN : (((n + (n + 1) : ℕ)) : ℝ) * logHeight v = (n : ℝ) * logHeight v + ((n : ℝ) + 1) * logHeight v := by
    push_cast; ring
  linarith

theorem logHeightLeFinrank_3 (h0 : mvPolynomialInProof_2.modelInProof_2) (n : ℕ) (f : ProjectiveLineEndomorphism K (n + 1)) (v : Fin 2 → K) (hvImpl : v ≠ 0) :
    logHeight (f.arithmeticActionImpl v) ≤ finrank ℚ K * Real.log ((n : ℝ) + 2) + formsHeight (n + 1) ![f.F, f.G] +
      ((n : ℝ) + 1) * logHeight v := by
  obtain ⟨-, -, -, -, -, hact, -, -, -⟩ := h0 K (n + 1) f
  have hfv : f.arithmeticActionImpl v = fun j => ∑ k, formCoeffs (n + 1) ![f.F, f.G] (j, k) * rowInProof_5 (n + 1) v k :=
    funext fun j => hact v j
  have hlinImpl := logHeight_linearMap_apply_le (formCoeffs (n + 1) ![f.F, f.G]) (rowInProof_5 (n + 1) v)
  rw [← hfv, NumberField.totalWeight_eq_finrank] at hlinImpl
  have hm := localResolutionDataMatrix (n + 1) hvImpl
  have hc : (Nat.card (Fin (n + 1 + 1)) : ℝ) = (n : ℝ) + 2 := by simp; ring
  rw [hc] at hlinImpl
  push_cast at hm
  unfold formsHeight
  linarith

theorem LieSubringCondition (h4 : mvPolynomialInProof_2.logHeightDistinct) (h0 : mvPolynomialInProof_2.modelInProof_2) : mvPolynomialInProof_2.AlgebraicNumbersIsCMCondition := by
  intro de hde
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  refine ⟨(4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5, ?_⟩
  intro K _ _ f v hvImpl
  have hL := finitePlaceLeInfinitePlace h4 h0 n f v hvImpl
  have hU := logHeightLeFinrank_3 h0 n f v hvImpl
  have hJ0Impl : 0 ≤ formsHeight (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have heightLeFinrank : mvPolynomialInProof_2.logHeightLeFinrank_2 f = finrank ℚ K + formsHeight (n + 1) ![f.F, f.G] := rfl
  have hl1Impl : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hl2Impl : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hn0Impl : (0 : ℝ) ≤ n := by positivity
  rw [heightLeFinrank, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg hd0Impl hn0Impl, mul_nonneg hJ0Impl hn0Impl, mul_nonneg hd0Impl (mul_nonneg hn0Impl hn0Impl),
      mul_nonneg hJ0Impl (mul_nonneg hn0Impl hn0Impl), mul_le_mul_of_nonneg_left hl1Impl hd0Impl]
  · nlinarith [mul_nonneg hd0Impl hn0Impl, mul_nonneg hJ0Impl hn0Impl, mul_nonneg hd0Impl (mul_nonneg hn0Impl hn0Impl),
      mul_nonneg hJ0Impl (mul_nonneg hn0Impl hn0Impl), mul_le_mul_of_nonneg_left hl2Impl hd0Impl]

end Main
end ProjectiveLineDynamics.M
