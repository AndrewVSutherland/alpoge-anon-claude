import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial


namespace totalDegreeSum

variable {R : Type*} [CommRing R]

def rangeCoeff_13 (p : R[X]) (d : ℕ) (t : R) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i * (1 + C t * X) ^ (d - i)

def mvPolynomialInProof_895 (p : R[X]) (d : ℕ) (t : R) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ Finset.range (d + 1), MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i *
    (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0) ^ (d - i)

lemma natDegreeLeOne_7 (t : R) : (1 + C t * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  simp only [natDegree_one, zero_le, max_le_iff, true_and]
  exact natDegree_C_mul_le _ _ |>.trans natDegree_X_le

lemma homogenizeEqMvPolynomial_2 (t : R) : (1 + C t * X).homogenize 1 =
    MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0 := by
  rw [homogenize_add, homogenize_one, homogenize_C_mul, homogenize_X one_ne_zero]
  simp

lemma homogenizeIdentity_2 {q : R[X]} (hq : q.natDegree ≤ 1) (k : ℕ) :
    (q ^ k).homogenize k = q.homogenize 1 ^ k := by
  induction k with
  | zero => simp [homogenize_one]
  | succ k ih =>
    have hk : (q ^ k).natDegree ≤ k :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hq)
    rw [pow_succ, homogenize_mul _ _ hk hq, ih, pow_succ]

lemma rangeCoeffEqMvPolynomial (p : R[X]) (d : ℕ) (t : R) :
    (rangeCoeff_13 p d t).homogenize d = mvPolynomialInProof_895 p d t := by
  unfold rangeCoeff_13 mvPolynomialInProof_895
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm := homogenize_mul (X ^ i) ((1 + C t * X) ^ (d - i)) (m := i) (n := d - i)
    (natDegree_X_pow_le i)
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - i) (natDegreeLeOne_7 t)))
  rw [show i + (d - i) = d by omega] at hm
  rw [mul_assoc, homogenize_C_mul, hm, homogenize_X_pow le_rfl,
    homogenizeIdentity_2 (natDegreeLeOne_7 t), homogenizeEqMvPolynomial_2]
  simp [mul_assoc]

lemma rangeCoeffLeD (p : R[X]) (d : ℕ) (t : R) : (rangeCoeff_13 p d t).natDegree ≤ d := by
  unfold rangeCoeff_13
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc _ ≤ (C (p.coeff i) * X ^ i).natDegree + ((1 + C t * X) ^ (d - i)).natDegree :=
        natDegree_mul_le
    _ ≤ i + (d - i) * 1 := add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le i))
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegreeLeOne_7 t)))
    _ = d := by omega

lemma mvPolynomialEqCoeff_49 (p : R[X]) (n : ℕ) :
    MvPolynomial.eval ![1, 0] (p.homogenize n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [homogenize_add, hp, hq]
  | monomial k r =>
    rcases lt_or_ge n k with h | h
    · rw [homogenize_monomial_of_lt h, coeff_monomial]
      simp [h.ne']
    · rw [homogenize_monomial h, MvPolynomial.eval_monomial, coeff_monomial]
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp [Finsupp.prod_fintype]
      · simp [Finsupp.prod_fintype, hlt.ne, Nat.sub_ne_zero_of_lt hlt]

lemma rangeCoeffEqRange (p : R[X]) (d : ℕ) (t : R) :
    (rangeCoeff_13 p d t).coeff d = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
  rw [← mvPolynomialEqCoeff_49, rangeCoeffEqMvPolynomial]
  simp [mvPolynomialInProof_895]

lemma homogenizeEqRange {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    p.homogenize d = ∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [homogenize_C_mul, homogenize_X_pow hi, mul_assoc]

lemma mvPolynomialEqHomogenize {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t : R) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]
      (mvPolynomialInProof_895 p d t) = p.homogenize d := by
  rw [homogenizeEqRange hp]
  simp [mvPolynomialInProof_895, MvPolynomial.algebraMap_eq]

lemma mvPolynomialIdentity_257 {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t x y : R) :
    MvPolynomial.eval ![x, y - t * x] (mvPolynomialInProof_895 p d t) =
      MvPolynomial.eval ![x, y] (p.homogenize d) := by
  rw [homogenizeEqRange hp]
  simp [mvPolynomialInProof_895]

end totalDegreeSum


namespace totalDegreeSum

lemma mvPolynomialIdentity_229 {K : Type*} [Field K] (t : K) :
    (MvPolynomial.aeval ![X, 1 + C t * X]).comp (MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]) =
      (MvPolynomial.aeval ![X, (1 : K[X])] : MvPolynomial (Fin 2) K →ₐ[K] K[X]) := by
  rw [MvPolynomial.comp_aeval]
  congr 1
  funext i
  fin_cases i <;> simp [Polynomial.algebraMap_eq]

lemma squarefreeRangeCoeff {K : Type*} [Field K] {p : K[X]} {d : ℕ} {t : K} (hp : p.natDegree ≤ d)
    (hd : (rangeCoeff_13 p d t).natDegree = d) (hG : Squarefree (p.homogenize d)) :
    Squarefree (rangeCoeff_13 p d t) := by
  set S : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0] with hS
  have hback : S ((rangeCoeff_13 p d t).homogenize d) = p.homogenize d := by
    rw [rangeCoeffEqMvPolynomial, hS, mvPolynomialEqHomogenize hp]
  have rEqZero : rangeCoeff_13 p d t ≠ 0 := by
    intro h
    rw [h, homogenize_zero, map_zero] at hback
    rw [← hback] at hG
    exact not_squarefree_zero hG
  intro a ⟨b, hb⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hb; exact rEqZero hb
  have hb0Impl : b ≠ 0 := by rintro rfl; simp at hb; exact rEqZero hb
  have hdegImpl : a.natDegree + a.natDegree + b.natDegree = d := by
    rw [← hd, hb, natDegree_mul (mul_ne_zero ha ha) hb0Impl, natDegree_mul ha ha]
  have key : (rangeCoeff_13 p d t).homogenize d = a.homogenize a.natDegree *
      a.homogenize a.natDegree * b.homogenize b.natDegree := by
    rw [hb, ← hdegImpl, homogenize_mul _ _ natDegree_mul_le le_rfl, homogenize_mul _ _ le_rfl le_rfl]
  rw [key, map_mul, map_mul] at hback
  have hu : IsUnit (S (a.homogenize a.natDegree)) :=
    hG _ ⟨S (b.homogenize b.natDegree), hback.symm⟩
  have hψ : MvPolynomial.aeval ![X, 1 + C t * X] (S (a.homogenize a.natDegree)) = a := by
    rw [← AlgHom.comp_apply, hS, mvPolynomialIdentity_229, aeval_homogenize_X_one _ le_rfl]
  rw [← hψ]
  exact hu.map _

lemma discrNeZero {f : ℤ[X]} (hf : Squarefree (f.map (Int.castRingHom ℚ))) :
    f.discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · rw [eq_C_of_natDegree_eq_zero h, discr_C]
    exact one_ne_zero
  · have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
      PerfectField.separable_iff_squarefree.mpr hf
    have hres := resultant_ne_zero _ _ ((separable_def _).mp hsep)
    have hdegImpl : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) _
    have coeffInProof_54 : (derivative (f.map (Int.castRingHom ℚ))).natDegree = f.natDegree - 1 := by
      rw [natDegree_derivative, hdegImpl]
    rw [coeffInProof_54, hdegImpl, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp h)] at hres
    intro hd
    apply hres
    simp [hd]

lemma rangeNeZero_2 {p : ℤ[X]} {d : ℕ} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) :
    ∃ t : ℕ, t ≤ d ∧ ∑ i ∈ Finset.range (d + 1), p.coeff i * (t : ℤ) ^ (d - i) ≠ 0 := by
  set h : ℤ[X] := ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i) with hh
  have heval : ∀ t : ℤ, h.eval t = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
    intro t
    simp [hh, eval_finsetSum]
  have hdegImpl : h.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have hi0Impl : p.natDegree ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hpd)
  have hcoeff : h.coeff (d - p.natDegree) = p.leadingCoeff := by
    rw [hh, finsetSum_coeff, Finset.sum_eq_single p.natDegree]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
      rfl
    · intro i hi hNeInProof
      have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hn
      exact absurd hi0Impl hn
  have h0 : h ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact leadingCoeff_ne_zero.mpr hp hcoeff.symm
  by_contra H
  push_neg at H
  have hcard := Finset.card_le_card_of_injOn (fun t : ℕ => (t : ℤ)) (s := Finset.range (d + 1))
    (t := h.roots.toFinset) (fun t ht => by
      have ht := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, heval]
      exact H t ht) (fun a _ b _ hab => by simpa using hab)
  have := (Multiset.toFinset_card_le h.roots).trans ((card_roots' h).trans hdegImpl)
  simp at hcard
  omega

def CoeffCondition_28 (q : ℤ[X]) : Prop := ∀ k, 0 ≤ q.coeff k

lemma coeffCondition_73 {p q : ℤ[X]} (hp : CoeffCondition_28 p) (hq : CoeffCondition_28 q) : CoeffCondition_28 (p * q) :=
  fun k => by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma coeffCondition_72 {q : ℤ[X]} (hq : CoeffCondition_28 q) (n : ℕ) : CoeffCondition_28 (q ^ n) := by
  induction n with
  | zero => intro k; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact coeffCondition_73 ih hq

lemma coeffLeEval_2 {q : ℤ[X]} (hq : CoeffCondition_28 q) (k : ℕ) : q.coeff k ≤ q.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ q.natDegree
  · exact Finset.single_le_sum (fun i _ => hq i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact Finset.sum_nonneg fun i _ => hq i

lemma coeffNonneg_4 (d t i k : ℕ) (ht : t ≤ d) :
    0 ≤ (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ∧
      (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ≤ ((d : ℤ) + 1) ^ d := by
  have hlinImpl : CoeffCondition_28 (1 + C (t : ℤ) * X) := fun k => by
    rw [coeff_add, coeff_one, coeff_C_mul_X]
    split_ifs <;> positivity
  have hX : CoeffCondition_28 (X ^ i : ℤ[X]) := fun k => by
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  have hN := coeffCondition_73 hX (coeffCondition_72 hlinImpl (d - i))
  refine ⟨hN k, (coeffLeEval_2 hN k).trans ?_⟩
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_add, eval_one, eval_C, mul_one]
  calc (1 + (t : ℤ)) ^ (d - i) ≤ ((d : ℤ) + 1) ^ (d - i) :=
        pow_le_pow_left₀ (by positivity) (by omega) _
    _ ≤ ((d : ℤ) + 1) ^ d := pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)

lemma coeffLePow_3 (p : ℤ[X]) (d t : ℕ) (ht : t ≤ d) (L : ℝ)
    (hL : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L) (k : ℕ) :
    |((rangeCoeff_13 p d (t : ℤ)).coeff k : ℝ)| ≤ ((d : ℝ) + 1) ^ (d + 1) * L := by
  have hL0Impl : 0 ≤ L := (abs_nonneg _).trans (hL 0 (Nat.zero_le _))
  have hc : (rangeCoeff_13 p d (t : ℤ)).coeff k = ∑ i ∈ Finset.range (d + 1),
      p.coeff i * (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k := by
    simp [rangeCoeff_13, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hc]
  push_cast
  calc _ ≤ ∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ) *
        ((X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (d + 1), L * ((d : ℝ) + 1) ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        obtain ⟨h0, h1⟩ := coeffNonneg_4 d t i k ht
        rw [abs_mul]
        refine mul_le_mul (hL i hi) ?_ (abs_nonneg _) hL0Impl
        rw [abs_of_nonneg (by exact_mod_cast h0)]
        exact_mod_cast h1
    _ = ((d : ℝ) + 1) ^ (d + 1) * L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma mvPolynomialLeD (q : ℤ[X]) (d : ℕ) :
    (MvPolynomial.aeval ![X, (1 : ℤ[X])] (q.homogenize d)).natDegree ≤ d := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' : m 0 + m 1 = d := by
    rw [MvPolynomial.mem_support_iff, coeff_homogenize] at hm
    by_contra hNeInProof
    exact hm (if_neg hNeInProof)
  rw [Polynomial.algebraMap_eq, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma rangeCoeffIdentity_10 (p : ℤ[X]) (d : ℕ) (t : ℤ) :
    (rangeCoeff_13 p d t).map (Int.castRingHom ℚ) =
      rangeCoeff_13 (p.map (Int.castRingHom ℚ)) d (t : ℚ) := by
  simp [rangeCoeff_13, Polynomial.map_sum, coeff_map]

end totalDegreeSum

theorem totalDegreeSum : ArithmeticAllDegreesFormCondition_4 := by
  intro _ d
  refine ⟨((d : ℝ) + 1) ^ (d + 1),
    one_le_pow₀ (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]), ?_⟩
  intro G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with hSpanIdentity
  have resInProof_17 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG hSpanIdentity.symm
  have hpd : p.natDegree ≤ d := by
    have := totalDegreeSum.mvPolynomialLeD p d
    rwa [resInProof_17, ← hSpanIdentity] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at resInProof_17
    rw [← resInProof_17, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := totalDegreeSum.rangeNeZero_2 hp0 hpd
  have hfc : (totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [totalDegreeSum.rangeCoeffEqRange]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (totalDegreeSum.rangeCoeffLeD p d t) hfc
  have rEqZero : totalDegreeSum.rangeCoeff_13 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have hSquarefreeEqBy_3 : Squarefree ((totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [totalDegreeSum.rangeCoeffIdentity_10]
    refine totalDegreeSum.squarefreeRangeCoeff (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← totalDegreeSum.rangeCoeffIdentity_10,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, resInProof_17]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← resInProof_17, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  refine ⟨totalDegreeSum.rangeCoeff_13 p d t, t, htd, rEqZero, hfd,
    totalDegreeSum.discrNeZero hSquarefreeEqBy_3, ?_, ?_⟩
  · unfold size
    rcases (totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).support.eq_empty_or_nonempty with he | hNeInProof
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L :=
        mul_nonneg (by positivity) ((abs_nonneg _).trans (hLp 0 (Nat.zero_le _)))
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ hNeInProof
        (fun i => ((totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact totalDegreeSum.coeffLePow_3 p d t htd L hLp k
  · intro x y
    rw [totalDegreeSum.rangeCoeffEqMvPolynomial, totalDegreeSum.mvPolynomialIdentity_257 hpd, resInProof_17]

end Arithmetic.MilnorWood.CoversAndRothBounds
