import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Module Arithmetic.V.EffectiveForm TupleHeightInequality

section Algebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem eNNRealEqProd_3 (D : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    eNNReal_2 D u = arithmeticEqMvPolynomial D u * ∏ l, (u l)⁻¹ := by
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.transpose (Matrix.of fun i j => D j (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [eNNReal_2, arithmeticEqMvPolynomial, h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

private theorem mvPolynomialIdentity_9 (D : Derivation ℚ K K) (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) :
    D (aeval u p) = ∑ j, aeval u (pderiv j p) * D (u j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Finset.mul_sum, Pi.single_apply,
      mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval u), map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_assoc]

private theorem aevalGtElim (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) : aeval u p ∈ gen u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

private theorem aevalDistinct_27 (hF : EtaleCoordinatesAlgOfSizeCondition) (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (i : Fin n)
    (r : MvPolynomial (Fin n) ℤ) (hu : eNNReal_2 D u ≠ 0) (hq : aeval u (pderiv i r) ≠ 0) :
    u i ≠ 0 ∧ aeval u r ≠ 0 ∧
      eNNReal_2 D u = aeval u r / (u i * aeval u (pderiv i r)) * eNNReal_2 D (Function.update u i (aeval u r)) ∧
      eNNReal_2 D (Function.update u i (aeval u r)) ≠ 0 := by
  classical
  set y := aeval u r with hy
  set q := aeval u (pderiv i r) with rangePolynomial_2
  have hJImpl := eNNRealEqProd_3 D u
  have hprodImpl : ∏ l, (u l)⁻¹ ≠ 0 := by rw [hJImpl] at hu; exact right_ne_zero_of_mul hu
  have hjacImpl : arithmeticEqMvPolynomial D u ≠ 0 := by rw [hJImpl] at hu; exact left_ne_zero_of_mul hu
  have hui : u i ≠ 0 := fun h => hprodImpl (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  obtain ⟨-, D', hD', hmul⟩ := (hF K n D u).2 hjacImpl
  have hDy : D' i y = q := by
    rw [hy, mvPolynomialIdentity_9, Finset.sum_eq_single i]
    · rw [hD' i i]
      simp [rangePolynomial_2]
    · intro j _ hj
      rw [hD' i j]
      simp [Ne.symm hj]
    · simp
  have hy0 : y ≠ 0 := by
    intro h
    apply hq
    rw [← hDy, h, map_zero]
  have hupd : arithmeticEqMvPolynomial D (Function.update u i y) = q * arithmeticEqMvPolynomial D u := by
    rw [hmul, (hF K n D' u).1 hD' i y, hDy]
  have hEquivIdentity_3 : ∏ l, (Function.update u i y l)⁻¹ = (∏ l, (u l)⁻¹) * u i * y⁻¹ := by
    have h1 : (fun l => (Function.update u i y l)⁻¹) = Function.update (fun l => (u l)⁻¹) i y⁻¹ := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    rw [h1, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun l => (u l)⁻¹)]
    field_simp
  have hV : eNNReal_2 D (Function.update u i y) = q * arithmeticEqMvPolynomial D u * ((∏ l, (u l)⁻¹) * u i * y⁻¹) := by
    rw [eNNRealEqProd_3, hupd, hEquivIdentity_3]
  refine ⟨hui, hy0, ?_, ?_⟩
  · rw [hV, hJImpl]
    field_simp
  · rw [hV]
    exact mul_ne_zero (mul_ne_zero hq hjacImpl) (mul_ne_zero (mul_ne_zero hprodImpl hui) (inv_ne_zero hy0))

end Algebra

section PlaceImpl
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private theorem algebraMapLeOne_3 (m : ℤ) : v (m : E) ≤ 1 := by
  have hnatImpl : ∀ k : ℕ, v (k : E) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact hnatImpl _
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact hnatImpl _

private theorem mvPolynomialLeOne_11 {ι : Type} (w : ι → E) (hw : ∀ j, v (w j) ≤ 1) (p : MvPolynomial ι ℤ) :
    v (aeval w p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [aeval_C] using algebraMapLeOne_3 v a
  | add p q hp hq => rw [map_add]; exact (FinitePlace.add_le v _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, aeval_X, map_mul]; exact (mul_le_mul hp (hw j) (apply_nonneg v _) zero_le_one).trans (le_of_eq (one_mul 1))

private theorem oneIdentity_375 {N : ℕ} (hN : v (N.factorial : E) = 1) (m : ℤ) (hm : m ≠ 0) (hle : m.natAbs ≤ N) :
    v (m : E) = 1 := by
  have hnatImpl : ∀ k : ℕ, v (k : E) ≤ 1 := fun k => by exact_mod_cast algebraMapLeOne_3 v k
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr hm) hle
  have hprodImpl : v (m.natAbs : E) * v (t : E) = 1 := by
    rw [← map_mul, ← Nat.cast_mul, ← ht]; exact hN
  have h1 : v (m.natAbs : E) = 1 := by
    have ha := hnatImpl m.natAbs
    have hb := hnatImpl t
    have ha0 := apply_nonneg v (m.natAbs : E)
    by_contra hNeInProof
    have : v (m.natAbs : E) < 1 := lt_of_le_of_ne ha hNeInProof
    nlinarith [mul_le_mul_of_nonneg_left hb ha0]
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact h1
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact h1

private theorem aevalLtOne_2 {n : ℕ} (W : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin n → E)
    (hw : ∀ j, v (w j) ≤ 1) (x : E) (hx : 1 < v x) (h0 : W.eval₂ (aeval w).toRingHom x = 0) :
    v (aeval w W.leadingCoeff) < 1 := by
  have hx0 : 0 < v x := by linarith
  have key : ∀ m, v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k) * v x ≤ v x ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : v (aeval w (W.coeff m) * x ^ m) ≤ v x ^ m := by
        rw [map_mul, map_pow]
        calc v (aeval w (W.coeff m)) * v x ^ m ≤ 1 * v x ^ m :=
              mul_le_mul_of_nonneg_right (mvPolynomialLeOne_11 v w hw _) (pow_nonneg hx0.le _)
          _ = v x ^ m := one_mul _
      have hxm : v x ^ m ≤ v x ^ (m + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ m)
      calc v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k + aeval w (W.coeff m) * x ^ m) * v x
          ≤ max (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k)) (v (aeval w (W.coeff m) * x ^ m)) * v x :=
            mul_le_mul_of_nonneg_right (FinitePlace.add_le v _ _) hx0.le
        _ ≤ v x ^ (m + 1) := by
            rcases le_total (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k))
              (v (aeval w (W.coeff m) * x ^ m)) with hle | hle
            · rw [max_eq_right hle, pow_succ]
              exact mul_le_mul_of_nonneg_right hm hx0.le
            · rw [max_eq_left hle]; exact ih.trans hxm
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
  have hd : aeval w W.leadingCoeff * x ^ W.natDegree =
      -∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k := eq_neg_of_add_eq_zero_right h0
  have hvImpl : v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x ≤ v x ^ W.natDegree := by
    have h := key W.natDegree
    have hd' : ∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k =
        -(aeval w W.leadingCoeff * x ^ W.natDegree) := by rw [hd, neg_neg]
    rwa [hd', map_neg_eq_map, map_mul, map_pow] at h
  have hpos : 0 < v x ^ W.natDegree := pow_pos hx0 _
  have hc0 := apply_nonneg v (aeval w W.leadingCoeff)
  have h2 : v (aeval w W.leadingCoeff) * v x ≤ 1 := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : v x ^ W.natDegree < v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x := by nlinarith
    linarith
  nlinarith

private theorem aevalEqMvPolynomial_2 {n : ℕ} {r : MvPolynomial (Fin n) ℤ} (hd : r.totalDegree ≠ 0) :
    ∃ i, pderiv i r ≠ 0 := by
  obtain ⟨m, hm, j, hj⟩ : ∃ m ∈ r.support, ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hd ((totalDegree_eq_zero_iff (p := r)).mpr fun m hm j => by_contra fun hj => hc ⟨m, hm, j, hj⟩)
  refine ⟨j, fun h => ?_⟩
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (m - Finsupp.single j 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
  have h0 : (0 : MvPolynomial (Fin n) ℤ).coeff (m - Finsupp.single j 1) = 0 := by simp
  rw [h0] at h1
  have h2 : (((m - Finsupp.single j 1 : Fin n →₀ ℕ) j : ℤ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) h2 h1

private theorem pderivEqZero {n : ℕ} (r : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    (pderiv i r).totalDegree + 1 ≤ r.totalDegree ∨ pderiv i r = 0 := by
  by_cases h : pderiv i r = 0
  · exact Or.inr h
  left
  have key : ∀ m ∈ (pderiv i r).support, (m.sum fun _ e => e) + 1 ≤ r.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ r.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have h1 := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i r).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  have h1 := key m hm
  have h2 : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := Finset.sup_le fun m hm => by
    have := key m hm
    omega
  omega

private theorem aevalEqOne_14 {n : ℕ} (w : Fin n → E) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) {b : ℕ} {r : MvPolynomial (Fin n) ℤ}
    (hb : Bounded b r) (hbMImpl : b ≤ M) (hr : r ≠ 0) (hd : r.totalDegree = 0) : v (aeval w r) = 1 := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  have h0 : r.coeff 0 ≠ 0 := by
    intro h
    apply hr
    rw [hd, h, C_0]
  rw [hd, aeval_C, algebraMap_int_eq, eq_intCast]
  apply hM _ h0
  have h1 : (r.coeff 0).natAbs ≤ 2 ^ b :=
    le_trans (Finset.single_le_sum (f := fun a => (r.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h0)) hb.2
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) hbMImpl)

private theorem boundedDegreeEqOne {n : ℕ} (w : Fin n → E) (hw : ∀ j, v (w j) ≤ 1) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) :
    ∀ (k b : ℕ) (r : MvPolynomial (Fin n) ℤ), r.totalDegree ≤ k → 2 ^ k * b ≤ M → Bounded b r → r ≠ 0 →
      v (aeval w r) < 1 → ∃ (r' : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded (2 ^ k * b) r' ∧
        v (aeval w r') < 1 ∧ v (aeval w (pderiv i r')) = 1 := by
  intro k
  induction k with
  | zero =>
    intro b r hd hkbImpl hb hr0 hlt
    have := aevalEqOne_14 v w M hM hb (by simpa using hkbImpl) hr0 (by omega)
    linarith
  | succ k ih =>
    intro b r hd hkbImpl hb hr0 hlt
    have hbkImpl : b ≤ 2 ^ (k + 1) * b := Nat.le_mul_of_pos_left b (by positivity)
    by_cases hd0Impl : r.totalDegree = 0
    · have := aevalEqOne_14 v w M hM hb (hbkImpl.trans hkbImpl) hr0 hd0Impl
      linarith
    obtain ⟨i, hi⟩ := aevalEqMvPolynomial_2 hd0Impl
    by_cases h1 : v (aeval w (pderiv i r)) = 1
    · exact ⟨r, i, (boundedDegree_2 (Fin n) (Fin n) b _ r r).1 hbkImpl hb, hlt, h1⟩
    · have hlt' : v (aeval w (pderiv i r)) < 1 := lt_of_le_of_ne (mvPolynomialLeOne_11 v w hw _) h1
      have hdegImpl : (pderiv i r).totalDegree ≤ k := by
        rcases pderivEqZero r i with h | h
        · omega
        · exact absurd h hi
      have hPowEqMulAssoc : 2 ^ k * (2 * b) ≤ M := by rw [← mul_assoc, ← pow_succ]; exact hkbImpl
      obtain ⟨r', i', h1Impl, h2', h3Impl⟩ :=
        ih (2 * b) (pderiv i r) hdegImpl hPowEqMulAssoc ((boundedDegree_2 (Fin n) (Fin n) b b r r).2.2.2.2.2.2.2.2.1 hb i) hi hlt'
      exact ⟨r', i', by rwa [pow_succ, mul_assoc], h2', h3Impl⟩

end PlaceImpl

section PairFilterLogUpdateCommData

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  have h := (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem boundedDegreeMvPolynomial_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem boundedDegreeMvPolynomial_64 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (1 + g) (X i * P) :=
  (boundedDegree_2 σ σ 1 g (X i) P).2.2.2.2.2.2.1 ((boundedDegree_2 σ σ 1 g (X i) P).2.2.1 i) hP

private theorem optionEquivLeftInProof {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (hP : Bounded g P) :
    NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ P) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, boundedDegree h hb, he⟩

private theorem filterCondition_2 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.FilterCondition z e) : X.FilterCondition z e' :=
  fun f hf => hz f (algOfSize h hf)

private theorem valueEqZero_200 {K E : Type} [Field K] [Field E] (z : FieldPointAbsoluteValueStrictData K E) : z.val 0 = 0 := by
  unfold FieldPointAbsoluteValueStrictData.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem aevalEqRange_3 {σ R : Type} [CommRing R] (P : MvPolynomial (Option σ) ℤ) (y : R) (w : σ → R) :
    aeval (fun o : Option σ => o.elim y w) P = (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y := by
  have h : ((Polynomial.eval₂RingHom (aeval w).toRingHom y).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim y w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact (RingHom.congr_fun h P).symm

end PairFilterLogUpdateCommData

theorem hframeHunit : LiftCondition_71 := by
  intro hF G G' hL hS hV s n X E _ _ z v u x hspImpl hgen hfac hframe hunit hx hxv
  obtain ⟨-, toSInProof, integralNormalizationInProof, -⟩ := hS
  have hG := hL.1
  have hns : n ≤ s := hspImpl.2.1
  let B : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hind : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x u) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_option, Cardinal.mk_fin] at h1
    have h2 : n + 1 ≤ n := by exact_mod_cast h1
    omega
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := integralNormalizationInProof B (s + 1) (Option (Fin n)) (fun o => o.elim x u)
    ⟨by simp [B]; omega, by simp; omega, fun o => by
      cases o with
      | none => exact algOfSize (by omega) hx
      | some l => exact algOfSize (by omega) (hframe.1 l)⟩ hind
  set W := optionEquivLeft ℤ (Fin n) H with hW
  have hsizeInProof_2 : NatDegreeBoundedDegreeCondition (G (s + 1)) W := optionEquivLeftInProof boundedDegree_138
  have hPolynomialGtAlgebraMap : W ≠ 0 := fun h => hH0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  set constantZeroImpl := G (s + 1) with hB0
  set B1Impl := 2 ^ constantZeroImpl * constantZeroImpl * 2 with hB1
  set g := s + B1Impl + 1 with hg
  have hp2 : ∀ b, 2 ^ (b + 2) ≤ G b := fun b => (Nat.pow_le_pow_left (by omega) _).trans (hG.2 b)
  have hlt : ∀ b, b < G b := fun b => by have := hp2 b; have := Nat.lt_two_pow_self (n := b + 2); omega
  have hMvPolynomialEqK : Monotone (fun k => G^[k] s) := monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (hlt _).le
  have hL' : ∀ {x : ℕ}, x ≤ G (G (G (G (G (G s))))) → x ≤ G' s := fun hx =>
    (hx.trans (hMvPolynomialEqK (show 6 ≤ 99 by norm_num))).trans (hL.2 s)
  have e2 : constantZeroImpl ≤ G (G s) := hG.1 (hlt s)
  have e3Impl : B1Impl ≤ G (G (G s)) := by
    refine le_trans ?_ ((hG.2 constantZeroImpl).trans (hG.1 e2))
    calc 2 ^ constantZeroImpl * constantZeroImpl * 2 ≤ (constantZeroImpl + 2) ^ constantZeroImpl * (constantZeroImpl + 2) * (constantZeroImpl + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) constantZeroImpl) (by omega)) (by omega)
      _ = (constantZeroImpl + 2) ^ (constantZeroImpl + 2) := by ring
  have e4 : G B1Impl ≤ G (G (G (G s))) := hG.1 e3Impl
  have hsB : s ≤ B1Impl := by
    have h1 := hlt (s + 1)
    have h2 : constantZeroImpl ≤ B1Impl := by rw [hB1]; have := Nat.one_le_two_pow (n := constantZeroImpl); nlinarith
    omega
  have eg : g ≤ G B1Impl := by
    have h1 := hp2 B1Impl
    have h2 := Nat.lt_two_pow_self (n := B1Impl)
    have h3 : 2 ^ (B1Impl + 2) = 4 * 2 ^ B1Impl := by ring
    omega
  have hb1 : 2 ^ B1Impl ≤ G' s := hL' (((Nat.pow_le_pow_right (by norm_num) (by omega : B1Impl ≤ B1Impl + 2)).trans
    (hp2 B1Impl)).trans (e4.trans ((hlt _).le.trans (hlt _).le)))
  have hb2 : G g ≤ G' s := hL' ((hG.1 (eg.trans e4)).trans (hlt _).le)
  have coeffInProof_53 : G (G g) ≤ G' s := hL' (hG.1 (hG.1 (eg.trans e4)))
  have hsg : s ≤ g := by omega
  have hDerivativeIdentity_2 : g ≤ G g := (hlt g).le
  obtain ⟨-, hinv, hvalImpl⟩ := hV (G g) n X E z (by omega) (filterCondition_2 coeffInProof_53 hgen)
  have hu' : ∀ l, AlgOfSize (G g) X.τ (u l) := fun l => algOfSize (by omega) (hframe.1 l)
  set w := z.val ∘ u with hw
  have hw1 : ∀ j, v (w j) ≤ 1 := fun j => (hunit j).le
  have hrel : W.eval₂ (aeval w).toRingHom (z.val x) = 0 := by
    have h := ((hvalImpl (Option (Fin n)) (fun o => o.elim x u) (fun o => by
      cases o with
      | none => exact algOfSize (by omega) hx
      | some l => exact hu' l)).1 H).1
    rw [hAevalIdentity_5, valueEqZero_200] at h
    have h' : (z.val ∘ fun o : Option (Fin n) => o.elim x u) = fun o => o.elim (z.val x) w := by
      funext o; cases o <;> rfl
    rw [h', aevalEqRange_3] at h
    exact h.symm
  have hlead := aevalLtOne_2 v W w hw1 (z.val x) hxv hrel
  have hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ B1Impl → v (m : E) = 1 :=
    fun m hm hle => oneIdentity_375 v hfac m hm (hle.trans hb1)
  obtain ⟨r, i, depGt_2, hrltImpl, hdr⟩ := boundedDegreeEqOne v w hw1 B1Impl hM constantZeroImpl constantZeroImpl W.leadingCoeff (hsizeInProof_2.2 _).1
    (by rw [hB1]; omega) (hsizeInProof_2.2 _) (Polynomial.leadingCoeff_ne_zero.mpr hPolynomialGtAlgebraMap) hlead
  have hAevalIdentity_92 : z.val (aeval u (pderiv i r)) = aeval w (pderiv i r) := ((hvalImpl (Fin n) u hu').1 _).1
  have hq0Impl : aeval u (pderiv i r) ≠ 0 := by
    intro h
    rw [h, valueEqZero_200] at hAevalIdentity_92
    rw [← hAevalIdentity_92, map_zero] at hdr
    exact zero_ne_one hdr
  obtain ⟨hui, hy0, heq, hNeInProof⟩ := aevalDistinct_27 hF X.D u i r hframe.2 hq0Impl
  have hrgImpl : Bounded g r := boundedDegree (by omega) depGt_2
  have hbg : Bounded g (MvPolynomial.X i * pderiv i r) := boundedDegree (by omega) (boundedDegreeMvPolynomial_64 (boundedDegreeMvPolynomial_5 depGt_2 i) i)
  have hQ : ∀ (a b : MvPolynomial (Fin n) ℤ) (y : X.K), Bounded g a → Bounded g b → aeval u b ≠ 0 →
      aeval u b * y = aeval u a → AlgOfSize (G g) X.τ y := fun a b y ha hb hb0Impl hy =>
    (toSInProof B g (Fin n)).1 u y (fun l => algOfSize hsg (hframe.1 l)) ⟨a, b, ha, hb, hb0Impl, hy⟩
  have hbu : aeval u (MvPolynomial.X i * pderiv i r) = u i * aeval u (pderiv i r) := by simp
  have ht0Impl : u i * aeval u (pderiv i r) ≠ 0 := mul_ne_zero hui hq0Impl
  have hy : AlgOfSize (G g) X.τ (aeval u r) := hQ r 1 _ hrgImpl (boundedDegreeMvPolynomial_2 g) (by simp) (by simp)
  have ht : AlgOfSize (G g) X.τ (u i * aeval u (pderiv i r)) :=
    hQ (MvPolynomial.X i * pderiv i r) 1 _ hbg (boundedDegreeMvPolynomial_2 g) (by simp) (by rw [hbu]; simp)
  have hAlgOfSizeIdentity : AlgOfSize (G g) X.τ (u i * aeval u (pderiv i r))⁻¹ :=
    hQ 1 (MvPolynomial.X i * pderiv i r) _ (boundedDegreeMvPolynomial_2 g) hbg (by rwa [hbu]) (by rw [hbu, mul_inv_cancel₀ ht0Impl, map_one])
  have hc : AlgOfSize (G g) X.τ (aeval u r / (u i * aeval u (pderiv i r))) :=
    hQ r (MvPolynomial.X i * pderiv i r) _ hrgImpl hbg (by rwa [hbu]) (by rw [hbu, mul_div_cancel₀ _ ht0Impl])
  refine ⟨Function.update u i (aeval u r), aeval u r / (u i * aeval u (pderiv i r)), ⟨fun l => ?_, hNeInProof⟩, ?_,
    algOfSize hb2 hc, heq, ?_⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [Function.update_self]; exact algOfSize hb2 hy
    · rw [Function.update_of_ne h]; exact algOfSize (by omega) (hframe.1 l)
  · exact div_mem (aevalGtElim u r)
      (mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (aevalGtElim u _))
  ·
    obtain ⟨-, htv⟩ := hinv _ ht0Impl ht
    have evalIdentity_74 : aeval u r / (u i * aeval u (pderiv i r)) =
        aeval (fun o : Option (Fin n) => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (MvPolynomial.X none * rename some r) := by
      rw [map_mul, aeval_X, aeval_rename]
      simp only [Option.elim, div_eq_mul_inv]
      rw [mul_comm]
      rfl
    have hcvImpl := ((hvalImpl (Option (Fin n)) (fun o => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (fun o => by
      cases o with
      | none => exact hAlgOfSizeIdentity
      | some l => exact hu' l)).1 (MvPolynomial.X none * rename some r)).1
    have hAevalIdentity_152 : z.val (u i * aeval u (pderiv i r)) = w i * aeval w (pderiv i r) := by
      rw [← hbu, ((hvalImpl (Fin n) u hu').1 _).1]; simp [hw]
    rw [← evalIdentity_74, map_mul, aeval_X, aeval_rename] at hcvImpl
    simp only [Function.comp_apply, Option.elim] at hcvImpl
    rw [hcvImpl, htv, hAevalIdentity_152, map_mul, map_inv₀, map_mul, hdr]
    change (v (w i) * 1)⁻¹ * v (aeval w r) < 1
    rw [show v (w i) = 1 from hunit i]
    simpa using hrltImpl

end Arithmetic.MilnorWood.Cone
