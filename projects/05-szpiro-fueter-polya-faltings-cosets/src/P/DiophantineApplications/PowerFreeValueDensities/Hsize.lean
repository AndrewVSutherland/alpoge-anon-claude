module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Real

private lemma iccBound_12 {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (Q : ℤ → (Fin n → ℤ) → Prop) [∀ t y, Decidable (Q t y)] :
    #{x ∈ Icc a b | Q (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | Q t y} := by
  classical
  calc #{x ∈ Icc a b | Q (x 0) (Fin.tail x)}
      = ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #{x ∈ {x ∈ Icc a b | Q (x 0) (Fin.tail x)} | Fin.tail x = y} := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩
    _ ≤ _ := by
        refine sum_le_sum fun y _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨⟨⟨h1, h2⟩, hQ⟩, rfl⟩ := hx
          exact ⟨⟨h1 0, h2 0⟩, hQ⟩
        · intro x hx x' hx' h
          simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun (hx.2.trans hx'.2.symm) i

private lemma iccIdentity_10 {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  push_cast
  rfl

private lemma iccLeAdd_2 {p : ℕ} (hp : 0 < p) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀)
    (r : ZMod p) :
    (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : #{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} ≤
      #(Icc (0 : ℤ) ((b₀ - a₀) / p)) := by
    apply card_le_card_of_injOn (fun t => (t - a₀) / p)
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
    · intro t ht t' ht' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hm : (t - a₀) % p = (t' - a₀) % p :=
        Int.ModEq.sub_right a₀ ((ZMod.intCast_eq_intCast_iff _ _ _).1 (ht.2.trans ht'.2.symm))
      have e1 := Int.mul_ediv_add_emod (t - a₀) p
      have e2 := Int.mul_ediv_add_emod (t' - a₀) p
      simp only at h
      rw [h, hm] at e1
      linarith
  have hq : 0 ≤ (b₀ - a₀) / p := Int.ediv_nonneg (by omega) hp'.le
  have hmul : (b₀ - a₀) / p * p ≤ b₀ - a₀ := Int.ediv_mul_le _ hp'.ne'
  rw [Int.card_Icc, sub_zero] at key
  have key2Impl : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℤ) ≤
      (b₀ - a₀) / p + 1 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ (b₀ - a₀) / p + 1 by omega)]
    exact_mod_cast key
  have keyImpl : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      (((b₀ - a₀) / p : ℤ) : ℝ) + 1 := by
    exact_mod_cast key2Impl
  have hmul' : (((b₀ - a₀) / p : ℤ) : ℝ) * p ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
    exact_mod_cast hmul
  have hValueEqZero_17 : (0 : ℝ) < p := by exact_mod_cast hp
  have : (((b₀ - a₀) / p : ℤ) : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ hValueEqZero_17]; exact hmul'
  linarith

private lemma iccLeNatDegree {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀) :
    (#{t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t} : ℝ) ≤
      g.natDegree * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by
  classical
  have := Fact.mk hp
  set s := {t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t}
  set f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hroots : s.image f ⊆ (g.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp only [f, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.1 ht).2
  have himage : (#(s.image f) : ℝ) ≤ g.natDegree := by
    have h1 := card_le_card hroots
    have h2 := Multiset.toFinset_card_le (g.map (Int.castRingHom (ZMod p))).roots
    have h3 := card_roots' (g.map (Int.castRingHom (ZMod p)))
    have h4 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  have hSLeUniv : ∀ r ∈ s.image f,
      (#{t ∈ s | f t = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    intro r _
    refine le_trans ?_ (iccLeAdd_2 hp.pos hab r)
    exact_mod_cast card_le_card fun t ht => by
      simp only [s, f, mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  have hB : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    have : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ b₀ - a₀)
    positivity
  calc (#s : ℝ) = ∑ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image f s
    _ ≤ ∑ r ∈ s.image f, (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := sum_le_sum hSLeUniv
    _ = #(s.image f) * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hB

private lemma castRingHomNeZero_5 {p : ℕ} {g : ℤ[X]} {j : ℕ} (hj : ¬ (p : ℤ) ∣ g.coeff j) :
    g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hj
  have := congrArg (fun q => q.coeff j) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

private lemma mvPolynomialLePow {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ}
    (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤
      (∑ m ∈ R.support, |(R.coeff m : ℝ)|) * X ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ (∑ i, m i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ X ^ R.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma natAbsBound_11 {N : ℤ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)) ≤ |(N : ℝ)| := by
  set S := N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)
  calc T ^ #S = ∏ _p ∈ S, T := (prod_const _).symm
    _ ≤ ∏ p ∈ S, (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => hT) fun p hp => (mem_filter.1 hp).2.le
    _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hN)
          ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _))
    _ = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma natAbsLeAdd_2 {N : ℤ} (hN : N ≠ 0) {X η M : ℝ} {D : ℕ}
    (hη : 0 < η) (hX : 1 ≤ X) (hM : M < X) (hNX : |(N : ℝ)| ≤ M * X ^ D) :
    #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤
      ⌈(D + 1 : ℝ) / η⌉₊ := by
  classical
  by_contra hk
  push Not at hk
  have h1 := natAbsBound_11 hN (T := X ^ η) (by positivity)
  have h2 : X ^ ((D + 1 : ℕ) : ℝ) ≤
      (X ^ η) ^ #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have := Nat.lt_of_ceil_lt hk
    rw [div_lt_iff₀ hη] at this
    push_cast
    linarith
  have h3 : M * X ^ D < X ^ ((D + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    have : 0 < X ^ D := by positivity
    nlinarith
  linarith

private lemma supportLeTotalDegree {n E : ℕ} (R : MvPolynomial (Fin n) ℤ) (hR : R.totalDegree ≤ E) :
    #R.support ≤ (E + 1) ^ n := by
  calc #R.support ≤ #(Fintype.piFinset fun _ : Fin n => range (E + 1)) := by
        refine card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
        intro i
        exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.1 hm)).trans
          ((MvPolynomial.degreeOf_le_totalDegree R i).trans hR))
    _ = (E + 1) ^ n := by simp

private lemma mvPolynomialEval_26 {n E RelativeInequalityAtEquivCondition : ℕ} {R : MvPolynomial (Fin n) ℤ}
    (hR : HasDegreeCoeffBound E RelativeInequalityAtEquivCondition R) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤ ((E : ℝ) + 1) ^ n * RelativeInequalityAtEquivCondition * X ^ E := by
  refine (mvPolynomialLePow R y hX hy).trans ?_
  have hsum : ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ((E : ℝ) + 1) ^ n * RelativeInequalityAtEquivCondition := by
    calc ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ∑ _m ∈ R.support, (RelativeInequalityAtEquivCondition : ℝ) :=
          sum_le_sum fun m _ => by exact_mod_cast hR.2 m
      _ = #R.support * (RelativeInequalityAtEquivCondition : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((E : ℝ) + 1) ^ n * RelativeInequalityAtEquivCondition := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast supportLeTotalDegree R hR.1
  have hpowImpl : X ^ R.totalDegree ≤ X ^ E := pow_le_pow_right₀ hX hR.1
  exact mul_le_mul hsum hpowImpl (by positivity) (by positivity)

private lemma iooBound {z : ℕ} (hz : 1 ≤ z) (N : ℕ) :
    ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
  have hz1Impl : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have key : ∀ k : ℕ, ∑ i ∈ range k, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      1 / z - 1 / ((z : ℝ) + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hu : (0 : ℝ) < z + k := by linarith
      have hu1 : (0 : ℝ) < z + (k + 1) := by linarith
      have hstepImpl : (((z : ℝ) + 1 + k) ^ 2)⁻¹ ≤ 1 / ((z : ℝ) + k) - 1 / ((z : ℝ) + (k + 1)) := by
        rw [div_sub_div _ _ hu.ne' hu1.ne', inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (mul_pos hu hu1)]
        nlinarith
      push_cast at ih ⊢
      linarith
  have hsub : Ioo z N ⊆ (range N).image fun i => z + 1 + i := by
    intro i hi
    rw [mem_Ioo] at hi
    rw [mem_image]
    exact ⟨i - (z + 1), mem_range.2 (by omega), by omega⟩
  calc ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ (range N).image (fun i => z + 1 + i), ((i : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ i ∈ range N, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ :=
        sum_image fun x _ y _ h => by simpa using h
    _ ≤ 1 / z - 1 / ((z : ℝ) + N) := key N
    _ ≤ 1 / z := by
        have : (0 : ℝ) ≤ 1 / ((z : ℝ) + N) := by positivity
        linarith

theorem hsizeInProof : CorollariesUpdateConditionCondition_29 := by
  classical
  intro hZImpl n R G E RelativeInequalityAtEquivCondition e hR hsize hG a z hz X hX lo hi hB
  obtain ⟨η, antidiagonalTupleInProof_5⟩ : ∃ η : ℝ, 1 / ((a : ℝ) + 1) = η := ⟨_, rfl⟩
  rw [antidiagonalTupleInProof_5] at hB
  have hη : 0 < η := by rw [← antidiagonalTupleInProof_5]; positivity
  obtain ⟨hZp, hZ0⟩ := hZImpl n R E hR hsize.1
  obtain ⟨zc, hTailInProof_8⟩ : ∃ zc : ℝ, (corollariesUpdateCondition_15 n E : ℝ) = zc := ⟨_, rfl⟩
  simp only [hTailInProof_8] at hZp hZ0
  have hzcImpl : 0 ≤ zc := hTailInProof_8 ▸ Nat.cast_nonneg _
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : ℕ, (a + 1) * (E + 1) = K := ⟨_, rfl⟩
  have hconst : (corollariesUpdateCondition_19 n E RelativeInequalityAtEquivCondition e a : ℝ) =
      RelativeInequalityAtEquivCondition + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1) := by
    rw [← hTailInProof_8, ← hLogIdentity_4]; simp only [corollariesUpdateCondition_19]; push_cast; ring
  have hz0Impl : (0 : ℝ) < z := by exact_mod_cast hz
  have hFieldTermLeMul : (z : ℝ) ^ (a + 1) + ((E : ℝ) + 1) ^ n * RelativeInequalityAtEquivCondition * 2 ^ E + 1 ≤ X := by
    have h := hX
    simp only [corollariesUpdateCondition_16] at h
    push_cast at h
    exact h
  have hpowImpl : (0 : ℝ) ≤ (z : ℝ) ^ (a + 1) := by positivity
  have hPowEqOneLeTwoPow : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have hNatDegreeEqCastNonneg : (0 : ℝ) ≤ ((E : ℝ) + 1) ^ n * RelativeInequalityAtEquivCondition := by positivity
  have hXLePow : ((E : ℝ) + 1) ^ n * RelativeInequalityAtEquivCondition < X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  have maxNonnegative_9 : (z : ℝ) ≤ X ^ η := by
    have h1 : (z : ℝ) ^ (a + 1) ≤ X := by nlinarith
    calc (z : ℝ) = ((z : ℝ) ^ (a + 1)) ^ η := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz0Impl.le, ← antidiagonalTupleInProof_5]
          push_cast
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ X ^ η := Real.rpow_le_rpow hpowImpl h1 hη.le
  have hL : 0 < X ^ η := hz0Impl.trans_le maxNonnegative_9
  by_cases hHsizeIdentity_2 : z < RelativeInequalityAtEquivCondition
  · have cardFinset : (1 : ℝ) ≤ RelativeInequalityAtEquivCondition / z := by
      rw [one_le_div hz0Impl]; exact_mod_cast hHsizeIdentity_2.le
    have scaleInProof_6 : (RelativeInequalityAtEquivCondition : ℝ) ≤ corollariesUpdateCondition_19 n E RelativeInequalityAtEquivCondition e a := by
      rw [hconst]
      have h1 : (0 : ℝ) ≤ 2 * e * zc := by positivity
      have h2 : (0 : ℝ) ≤ 2 * e * ((K : ℝ) + 1) := by positivity
      linarith
    refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) ?_
    calc (#(Icc lo hi) : ℝ) ≤ RelativeInequalityAtEquivCondition / z * #(Icc lo hi) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) cardFinset
      _ ≤ corollariesUpdateCondition_19 n E RelativeInequalityAtEquivCondition e a / z * #(Icc lo hi) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right scaleInProof_6 hz0Impl.le) (Nat.cast_nonneg _)
  have hNotLtIdentity : RelativeInequalityAtEquivCondition ≤ z := not_lt.1 hHsizeIdentity_2
  obtain ⟨m₁, hm₁⟩ : ∃ m, R.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (MvPolynomial.ext _ _ fun m => by simpa using h m)
  have arithmeticCondition_166 : ∀ p : ℕ, z < p → R.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro p hPowEqPolynomial_2 hRev_2
    have hc : (p : ℤ) ∣ R.coeff m₁ := by
      have := congrArg (fun q => q.coeff m₁) hRev_2
      simp only [MvPolynomial.coeff_map, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this.trans (by simp))
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hm₁) (Int.ofNat_dvd_left.1 hc)
    have h2 : ((R.coeff m₁).natAbs : ℤ) ≤ RelativeInequalityAtEquivCondition := by
      rw [Int.natCast_natAbs]; exact hsize.2 m₁
    have h3 : (R.coeff m₁).natAbs ≤ RelativeInequalityAtEquivCondition := by exact_mod_cast h2
    omega
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℤ) → ℤ[X],
      ∀ y, g y = (MvPolynomial.finSuccEquiv ℤ n G).map (MvPolynomial.eval y) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ y, (g y).natDegree ≤ e := fun y => by
    rw [hg]
    exact natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv G).le.trans
      ((MvPolynomial.degreeOf_le_totalDegree G 0).trans hG))
  have hK : ∀ N : ℤ, N ≠ 0 → |(N : ℝ)| ≤ ((E : ℝ) + 1) ^ n * RelativeInequalityAtEquivCondition * X ^ E →
      #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ K := by
    intro N hN hNX
    have h := natAbsLeAdd_2 hN hη hX1 hXLePow hNX
    have e1 : ((E : ℝ) + 1) / η = (K : ℝ) := by
      rw [← antidiagonalTupleInProof_5, div_div_eq_mul_div, div_one, ← hLogIdentity_4]; push_cast; ring
    rwa [e1, Nat.ceil_natCast] at h
  have hCardBound_12 : ∀ i, X ^ η ≤ ((hi i - lo i : ℤ) : ℝ) := fun i => (hB i).2.2
  have hab : lo 0 ≤ hi 0 := by
    have h0 : (0 : ℝ) < ((hi 0 - lo 0 : ℤ) : ℝ) := hL.trans_le (hCardBound_12 0)
    have : (0 : ℤ) < hi 0 - lo 0 := by exact_mod_cast h0
    omega
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, ((hi 0 - lo 0 : ℤ) : ℝ) = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (#(Icc (lo 0) (hi 0)) : ℝ) = h := ⟨_, rfl⟩
  have hunitInProof_8 : L + 1 = h := by
    have e : ((#(Icc (lo 0) (hi 0)) : ℕ) : ℤ) = hi 0 + 1 - lo 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have e' : (#(Icc (lo 0) (hi 0)) : ℝ) = ((hi 0 + 1 - lo 0 : ℤ) : ℝ) := by exact_mod_cast e
    rw [← hh, e', ← hLdef]; push_cast; ring
  have derivInProof_3 : X ^ η ≤ L := hLdef ▸ hCardBound_12 0
  have hL0Impl : 0 ≤ L := hL.le.trans derivInProof_3
  have listHeightLog : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
  obtain ⟨B', hB'⟩ : ∃ s, Icc (Fin.tail lo) (Fin.tail hi) = s := ⟨_, rfl⟩
  have hMulNonneg_3 : (0 : ℝ) ≤ #B' := Nat.cast_nonneg _
  have prodMulDistribHprod : (#(Icc lo hi) : ℝ) = h * #B' := by rw [iccIdentity_10, hh, hB']
  have hSLeUniv : ∀ (Q : ℤ → (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → ℝ),
      (∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) ≤ f y) →
        (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ) ≤ ∑ y ∈ B', f y := by
    intro Q f hf
    have h1 := iccBound_12 lo hi Q
    rw [hB'] at h1
    calc (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum hf
  obtain ⟨QL, hLogLeJ⟩ : ∃ QL : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, QL p t y ↔
      (g y).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : ℤ) ∣ (g y).eval t :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hLogBound_36 : ∀ p y, p.Prime →
      (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) ≤ e * (L / p + 1) := by
    intro p y hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hB0 : 0 ≤ L / p + 1 := by have := div_nonneg hL0Impl hp0.le; linarith
    by_cases hgm : (g y).map (Int.castRingHom (ZMod p)) ≠ 0
    · calc (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ)
          ≤ #{t ∈ Icc (lo 0) (hi 0) | (p : ℤ) ∣ (g y).eval t} := by
            exact_mod_cast card_le_card fun t ht => by
              simp only [mem_filter] at ht ⊢
              exact ⟨ht.1, ((hLogLeJ _ _ _).1 ht.2).2⟩
        _ ≤ (g y).natDegree * (((hi 0 - lo 0 : ℤ) : ℝ) / p + 1) := iccLeNatDegree hp hgm hab
        _ ≤ e * (L / p + 1) := by
            rw [hLdef]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hB0
    · rw [filter_false_of_mem fun t _ ht => hgm ((hLogLeJ _ _ _).1 ht).1]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
  obtain ⟨P, hP⟩ :
      ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p.Prime ∧ z < p ∧ p ≤ ⌊X ^ η⌋₊ :=
    ⟨(Ioc z ⌊X ^ η⌋₊).filter Nat.Prime, fun p => by
      simp only [mem_filter, mem_Ioc]; tauto⟩
  obtain ⟨TotalDegreeMatrixCondition, hAlgebraicNumbersDivisibility⟩ : ∃ TotalDegreeMatrixCondition : (Fin n → ℤ) → Finset ℕ, ∀ y,
      TotalDegreeMatrixCondition y = (MvPolynomial.eval y R).natAbs.primeFactors.filter fun p : ℕ =>
        X ^ η < (p : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨FixMemMvPolynomialSymplecticGroup, hOneLeMul_3⟩ :
      ∃ FixMemMvPolynomialSymplecticGroup : (Fin n → ℤ) → Prop, ∀ y, FixMemMvPolynomialSymplecticGroup y ↔ MvPolynomial.eval y R = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨IntermediateFieldCondition, hAddLeS⟩ : ∃ IntermediateFieldCondition : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, IntermediateFieldCondition p t y ↔
      (p : ℤ) ∣ MvPolynomial.eval y R ∧ QL p t y := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨valuationSubringOver, hQLeB⟩ : ∃ valuationSubringOver : ℤ → (Fin n → ℤ) → Prop, ∀ t y, valuationSubringOver t y ↔
      MvPolynomial.eval y R ≠ 0 ∧ ∃ p ∈ TotalDegreeMatrixCondition y, QL p t y := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨hMulEqOne_4, hQdisj⟩ :
      ∃ hMulEqOne_4 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, hMulEqOne_4 t y ↔ ∃ p ∈ P, IntermediateFieldCondition p t y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card (t := {x ∈ Icc lo hi | FixMemMvPolynomialSymplecticGroup (Fin.tail x)} ∪
    {x ∈ Icc lo hi | hMulEqOne_4 (x 0) (Fin.tail x)} ∪ {x ∈ Icc lo hi | valuationSubringOver (x 0) (Fin.tail x)}) ?_)) ?_
  · intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, p, hp, hPowEqPolynomial_2, hValueEqZero_17, ⟨j, hj⟩, resInProof_17⟩ := hx
    have hG' : MvPolynomial.eval x G = (g (Fin.tail x)).eval (x 0) := by
      rw [hg, ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    have hgm : (g (Fin.tail x)).map (Int.castRingHom (ZMod p)) ≠ 0 :=
      castRingHomNeZero_5 (j := j) (by rw [hg, coeff_map]; exact hj)
    rw [hG'] at resInProof_17
    have hTailIdentity := (hLogLeJ p (x 0) (Fin.tail x)).2 ⟨hgm, resInProof_17⟩
    by_cases hR0Impl : MvPolynomial.eval (Fin.tail x) R = 0
    · exact Or.inl (Or.inl ⟨hxB, (hOneLeMul_3 _).2 hR0Impl⟩)
    by_cases coprimeCard : p ≤ ⌊X ^ η⌋₊
    · exact Or.inl (Or.inr ⟨hxB, (hQdisj _ _).2 ⟨p, (hP p).2 ⟨hp, hPowEqPolynomial_2, coprimeCard⟩,
        (hAddLeS _ _ _).2 ⟨hValueEqZero_17, hTailIdentity⟩⟩⟩)
    · refine Or.inr ⟨hxB, (hQLeB _ _).2 ⟨hR0Impl, p, ?_, hTailIdentity⟩⟩
      rw [hAlgebraicNumbersDivisibility, mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, Int.ofNat_dvd_left.1 hValueEqZero_17, Int.natAbs_ne_zero.2 hR0Impl⟩,
        (Nat.floor_lt hL.le).1 (not_le.1 coprimeCard)⟩
  have hA : (#{x ∈ Icc lo hi | FixMemMvPolynomialSymplecticGroup (Fin.tail x)} : ℝ) ≤ zc * #B' / X ^ η * h := by
    have h2 : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | FixMemMvPolynomialSymplecticGroup y} : ℝ) ≤ if FixMemMvPolynomialSymplecticGroup y then h else 0 := by
      intro y _
      split_ifs with hy
      · rw [filter_true_of_mem fun _ _ => hy, hh]
      · rw [filter_false_of_mem fun _ _ => hy]; simp
    have h3 : (#{y ∈ B' | FixMemMvPolynomialSymplecticGroup y} : ℝ) ≤ zc * #B' / X ^ η := by
      have h4 := hZ0 (Fin.tail lo) (Fin.tail hi) (X ^ η) hL fun i => hCardBound_12 i.succ
      rw [hB'] at h4
      rw [filter_congr fun y _ => hOneLeMul_3 y]
      exact h4
    calc (#{x ∈ Icc lo hi | FixMemMvPolynomialSymplecticGroup (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if FixMemMvPolynomialSymplecticGroup y then h else 0 := hSLeUniv (fun _ y => FixMemMvPolynomialSymplecticGroup y) _ h2
      _ = #{y ∈ B' | FixMemMvPolynomialSymplecticGroup y} * h := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / X ^ η * h := mul_le_mul_of_nonneg_right h3 listHeightLog
  have hSp : ∀ p ∈ P, (#{x ∈ Icc lo hi | IntermediateFieldCondition p (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hpP
    obtain ⟨hp, hPowEqPolynomial_2, coprimeCard⟩ := (hP p).1 hpP
    have hpX : (p : ℝ) ≤ X ^ η := (Nat.le_floor_iff hL.le).1 coprimeCard
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hcountImpl : (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ zc * #B' / p := by
      have h4 := hZp p (Fin.tail lo) (Fin.tail hi) hp (arithmeticCondition_166 p hPowEqPolynomial_2)
        fun i => hpX.trans (hCardBound_12 i.succ)
      rw [hB'] at h4
      exact h4
    have hy : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | IntermediateFieldCondition p t y} : ℝ) ≤
        if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 := by
      intro y _
      split_ifs with hpy
      · refine le_trans ?_ (hLogBound_36 p y hp)
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ((hAddLeS _ _ _).1 ht.2).2⟩
      · rw [filter_false_of_mem fun t _ ht => hpy ((hAddLeS _ _ _).1 ht).1]; simp
    have hLp : L / p + 1 ≤ 2 * h / p := by
      have h1 : 1 ≤ L / p := (one_le_div hp0).2 (hpX.trans derivInProof_3)
      have h2 : L / p ≤ h / p := div_le_div_of_nonneg_right (by linarith) hp0.le
      have h3 : 2 * h / p = h / p + h / p := by ring
      linarith
    calc (#{x ∈ Icc lo hi | IntermediateFieldCondition p (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 :=
          hSLeUniv (IntermediateFieldCondition p) _ hy
      _ = #{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} * (e * (L / p + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / p * (e * (2 * h / p)) := by
          refine mul_le_mul hcountImpl (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)) ?_ ?_
          · have := div_nonneg hL0Impl hp0.le
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · exact div_nonneg (mul_nonneg hzcImpl hMulNonneg_3) hp0.le
      _ = 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
          rw [prodMulDistribHprod]; field_simp
  have hM : (#{x ∈ Icc lo hi | hMulEqOne_4 (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc / z * #(Icc lo hi) := by
    have hsub : {x ∈ Icc lo hi | hMulEqOne_4 (x 0) (Fin.tail x)} ⊆
        P.biUnion fun p => {x ∈ Icc lo hi | IntermediateFieldCondition p (x 0) (Fin.tail x)} := by
      intro x hx
      simp only [mem_filter, mem_biUnion] at hx ⊢
      obtain ⟨p, hpP, hpx⟩ := (hQdisj _ _).1 hx.2
      exact ⟨p, hpP, hx.1, hpx⟩
    have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
      calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
          ≤ ∑ i ∈ Ioo z (⌊X ^ η⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := (hP p).1 hp
            exact mem_Ioo.2 ⟨h1, by omega⟩
        _ ≤ 1 / z := iooBound hz _
    have hB0 : 0 ≤ 2 * e * zc * #(Icc lo hi) :=
      mul_nonneg (mul_nonneg (by positivity) hzcImpl) (Nat.cast_nonneg _)
    calc (#{x ∈ Icc lo hi | hMulEqOne_4 (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ p ∈ P, (#{x ∈ Icc lo hi | IntermediateFieldCondition p (x 0) (Fin.tail x)} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hSp
      _ = 2 * e * zc * #(Icc lo hi) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * e * zc * #(Icc lo hi) * (1 / z) := mul_le_mul_of_nonneg_left hinv hB0
      _ = 2 * e * zc / z * #(Icc lo hi) := by ring
  have containsSpecialLinearLog : (#{x ∈ Icc lo hi | valuationSubringOver (x 0) (Fin.tail x)} : ℝ) ≤
      ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := by
    have hnn : (0 : ℝ) ≤ e * (2 * h / X ^ η) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hL.le)
    refine hSLeUniv valuationSubringOver _ fun y hy => ?_
    by_cases hR0Impl : MvPolynomial.eval y R = 0
    · rw [filter_false_of_mem fun t _ ht => ((hQLeB _ _).1 ht).1 hR0Impl]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
    have distInProof_15 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      rw [← hB', mem_Icc] at hy
      have h1 : ((lo i.succ : ℤ) : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h2 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      have h3 := (hB i.succ).1
      have h4 := (hB i.succ).2.1
      rw [abs_le]
      constructor <;> linarith
    have hcard : #(TotalDegreeMatrixCondition y) ≤ K := by
      rw [hAlgebraicNumbersDivisibility]; exact hK _ hR0Impl (mvPolynomialEval_26 hsize y hX1 distInProof_15)
    have hsub : {t ∈ Icc (lo 0) (hi 0) | valuationSubringOver t y} ⊆
        (TotalDegreeMatrixCondition y).biUnion fun p => {t ∈ Icc (lo 0) (hi 0) | QL p t y} := by
      intro t ht
      simp only [mem_filter, mem_biUnion] at ht ⊢
      obtain ⟨_, p, hp, hq⟩ := (hQLeB _ _).1 ht.2
      exact ⟨p, hp, ht.1, hq⟩
    calc (#{t ∈ Icc (lo 0) (hi 0) | valuationSubringOver t y} : ℝ)
        ≤ ∑ p ∈ TotalDegreeMatrixCondition y, (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ TotalDegreeMatrixCondition y, (e : ℝ) * (2 * h / X ^ η) := by
          refine sum_le_sum fun p hp => ?_
          rw [hAlgebraicNumbersDivisibility, mem_filter] at hp
          refine (hLogBound_36 p y (Nat.prime_of_mem_primeFactors hp.1)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : L / p ≤ L / X ^ η := div_le_div_of_nonneg_left hL0Impl hL hp.2.le
          have h2 : L / X ^ η ≤ h / X ^ η := div_le_div_of_nonneg_right (by linarith) hL.le
          have h3 : 1 ≤ h / X ^ η := (one_le_div hL).2 (by linarith)
          have h4 : 2 * h / X ^ η = h / X ^ η + h / X ^ η := by ring
          linarith
      _ = #(TotalDegreeMatrixCondition y) * (e * (2 * h / X ^ η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (e * (2 * h / X ^ η)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn
  calc (#({x ∈ Icc lo hi | FixMemMvPolynomialSymplecticGroup (Fin.tail x)} ∪ {x ∈ Icc lo hi | hMulEqOne_4 (x 0) (Fin.tail x)} ∪
        {x ∈ Icc lo hi | valuationSubringOver (x 0) (Fin.tail x)}) : ℝ)
      ≤ #{x ∈ Icc lo hi | FixMemMvPolynomialSymplecticGroup (Fin.tail x)} + #{x ∈ Icc lo hi | hMulEqOne_4 (x 0) (Fin.tail x)} +
          #{x ∈ Icc lo hi | valuationSubringOver (x 0) (Fin.tail x)} := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ zc * #B' / X ^ η * h + 2 * e * zc / z * #(Icc lo hi) +
          ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := add_le_add (add_le_add hA hM) containsSpecialLinearLog
    _ ≤ corollariesUpdateCondition_19 n E RelativeInequalityAtEquivCondition e a / z * #(Icc lo hi) := by
        rw [sum_const, nsmul_eq_mul, prodMulDistribHprod, hconst]
        have hnum : 0 ≤ zc + 2 * K * e := add_nonneg hzcImpl (by positivity)
        have key : (zc + 2 * K * e) / X ^ η ≤ (zc + 2 * K * e) / z :=
          div_le_div_of_nonneg_left hnum hz0Impl maxNonnegative_9
        have e1 : zc * #B' / X ^ η * h + #B' * (K * (e * (2 * h / X ^ η))) =
            (zc + 2 * K * e) / X ^ η * (h * #B') := by ring
        have hprodImpl : (zc + 2 * K * e) / X ^ η * (h * #B') ≤
            (zc + 2 * K * e) / z * (h * #B') :=
          mul_le_mul_of_nonneg_right key (mul_nonneg listHeightLog hMulNonneg_3)
        have e2 : (RelativeInequalityAtEquivCondition + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1)) / z * (h * #B') =
            (zc + 2 * K * e) / z * (h * #B') + 2 * e * zc / z * (h * #B') +
              (RelativeInequalityAtEquivCondition + 2 * e) / z * (h * #B') := by ring
        have hrestImpl : 0 ≤ (RelativeInequalityAtEquivCondition + 2 * e) / z * (h * #B') :=
          mul_nonneg (div_nonneg (by positivity) hz0Impl.le) (mul_nonneg listHeightLog hMulNonneg_3)
        linarith

end Corollaries.PowerFreeValues
