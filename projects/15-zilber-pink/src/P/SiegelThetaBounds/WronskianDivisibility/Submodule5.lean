import P.SiegelThetaBounds.WronskianDivisibility.AevalEqZeroOfDvdAevalEqZeroMulTwo
import P.SiegelThetaBounds.WronskianDivisibility.DvdOfMulRightDvdDvdOfMulLeftDvd

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.FactorizationProdApplyDivXEqZeroTheory
open Polynomial PureShimuraBounds.submoduleInProof_11.matrixInProof_59
open PureShimuraBounds.K (mulIdentity subgroupEquivEval sAImpl)
theorem leTransMulIdentity : PureShimuraBounds.submoduleInProof_11.MvPolynomialCardCondition_6 := fun r f b dg cf hf hd => by
  classical
  have : mulIdentity (sAImpl b) f.natDegree 0 := ⟨dg⟩
  have : mulIdentity (sAImpl b) (f.coeff 0).natAbs 0 := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (cf 0))⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Bool → Fin f.natDegree) = n := ⟨_, rfl⟩
  have : mulIdentity (sAImpl b) n 1 := ⟨hn ▸ subgroupEquivEval _ _ _⟩
  obtain ⟨R, R1Impl, R2Impl, SubmoduleEvalCondition⟩ := natAbsLeMul_3 hf hd cf hn
  obtain ⟨c, _, hc₀⟩ : MulIdentityMvPolynomialCondition (sAImpl b) 9 fun U => n.factorial * (U + 2 * r) ^ n := MvPolynomialMulIdentityCondition.ex (by
    repeat' with_reducible first
      | exact MvPolynomialMulIdentityCondition.const (subgroupEquivEval _ _ _) | exact MvPolynomialMulIdentityCondition.idImpl | apply MvPolynomialMulIdentityCondition.add | apply MvPolynomialMulIdentityCondition.mul | refine MvPolynomialMulIdentityCondition.pow ?_ (subgroupEquivEval _ _ _))
  have hc := fun U h u e => (R2Impl U h e).trans (hc₀ U u)
  obtain ⟨T, _, hT⟩ : ∃ T : ℕ, mulIdentity (sAImpl b) T 9 ∧ ∀ h : ℤ, T ≤ h.natAbs → R.eval h ≠ 0 ∧ f.divX.eval h ≠ 0 :=
    ⟨n * (2 * r) + r + 2, ⟨subgroupEquivEval _ _ _⟩, fun h e => ⟨fun z => by have := SubmoduleEvalCondition h z; omega, fun z => by
      have := (PureShimuraBounds.K.ForAllDataInProof.denIsIntegral r _ (PureShimuraBounds.K.P.algebraMapIff_2 (Int.castRingHom ℂ) (z := h) ⟨f.divX, fun e => hd.ne' (by
        rw [divX_eq_zero_iff.1 e, natDegree_C]), natDegree_divX_le.trans dg, fun i => coeff_divX (p := f) ▸ cf _,
          (congrFun (coe_aeval_eq_eval h) _).trans z⟩)).1
      rw [eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at this
      have : h.natAbs ≤ r + 1 := by exact_mod_cast this
      omega⟩⟩
  obtain ⟨c', lc, hc'⟩ : MulIdentityMvPolynomialCondition (sAImpl b) 30 fun Z => (T * (4 * Z) + 2) ^ (c * 4) + ((f.coeff 0).natAbs + T + 1) + T * (4 * Z) := MvPolynomialMulIdentityCondition.ex (by
    repeat' with_reducible first
      | exact MvPolynomialMulIdentityCondition.const (subgroupEquivEval _ _ _) | exact MvPolynomialMulIdentityCondition.idImpl | apply MvPolynomialMulIdentityCondition.add | apply MvPolynomialMulIdentityCondition.mul | refine MvPolynomialMulIdentityCondition.pow ?_ (subgroupEquivEval _ _ _))
  refine ⟨c', lc.le, fun Z N hZImpl inlInr_2 hN => by_contra fun H => ?_⟩
  specialize hc (T * (4 * Z) + 2)
  specialize hc' Z hZImpl
  have U1Impl : ∀ h : ℤ, h.natAbs ≤ 4 * Z → (R.eval (T * h)).natAbs ≤ (T * (4 * Z) + 2) ^ c := fun h e =>
    hc _ (Nat.le_add_left _ _) (by rw [Int.natAbs_mul]; exact (Nat.mul_le_mul_left T e).trans (Nat.le_add_right _ _))
  have U2Impl : 0 < (T * (4 * Z) + 2) ^ c := by positivity
  simp only [pow_mul] at hc'
  generalize (T * (4 * Z) + 2) ^ c = U at hc' U1Impl U2Impl
  let a := fun i : ℕ => U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i
  let F := fun i => (f.eval (a i : ℤ)).natAbs
  have hcoordEach : ∀ i, U ^ 4 + 1 ≤ F i := fun i => by
    have h1 := Nat.le_mul_of_pos_right (a i) (Int.natAbs_pos.2 (hT (a i) (by simp only [a, Int.natAbs_natCast]; omega)).2)
    have h2 := congrArg (eval (a i : ℤ)) (X_mul_divX_add f)
    have h3 := Int.natAbs_mul (a i) (f.divX.eval (a i : ℤ))
    rw [eval_add, eval_mul, eval_X, eval_C] at h2
    have h4 : a i = U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i := rfl
    rw [Int.natAbs_natCast] at h3
    simp only [F, ← h2]
    omega
  have subfieldInProof_4 : ∀ i, F i ≠ 0 := fun i => (Nat.succ_pos _).trans_le (hcoordEach i) |>.ne'
  let S := Finset.range Z ∪ N.natAbs.primeFactors
  have S1 : S.card ≤ 2 * Z := by
    have h1 : 2 ^ N.natAbs.primeFactors.card ≤ 2 ^ Z := (Finset.pow_card_le_prod _ id 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le).trans ((Nat.le_of_dvd (Int.natAbs_pos.2 inlInr_2) (Nat.prod_primeFactors_dvd _)).trans
        (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hN))
    have h2 := Finset.card_union_le (Finset.range Z) N.natAbs.primeFactors
    rw [Nat.pow_le_pow_iff_right one_lt_two] at h1
    rw [Finset.card_range] at h2
    exact h2.trans (by omega)
  have S2Impl : ∀ p, p.Prime → p ∉ S → ∀ i < 4 * Z, ¬ p ∣ F i := fun p hp hS i hi e => H ⟨p, a i, hp,
    not_lt.1 fun c => hS (Finset.mem_union_left _ (Finset.mem_range.2 c)), fun c => hS (Finset.mem_union_right _
      (hp.mem_primeFactors (Int.natCast_dvd.1 c) (Int.natAbs_ne_zero.2 inlInr_2))), by
        rw [Nat.abs_cast]
        exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left T hi.le) _).trans hc', Int.natAbs_ne_zero.1 (subfieldInProof_4 i), Int.natCast_dvd.2 e⟩
  choose j j1Impl j2Impl using fun p : ℕ => Finset.exists_max_image (Finset.range (4 * Z)) (fun i => (F i).factorization p)
    ⟨0, Finset.mem_range.2 (by omega)⟩
  let W := (Finset.Icc (-(4 * Z) : ℤ) (4 * Z)).erase 0
  have submoduleInProof_24 : ∀ h ≠ 0, (R.eval (T * h : ℤ)).natAbs ≠ 0 := fun h e => Int.natAbs_ne_zero.2 (hT _ (by
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_right T (Int.natAbs_pos.2 e))).1
  have uniformPointsIffValuationSubring := Finset.prod_ne_zero_iff.2 fun h (e : h ∈ W) => submoduleInProof_24 h (Finset.mem_erase.1 e).1
  have natDegreeBound : ∏ i ∈ Finset.range (4 * Z) \ S.image j, F i ∣ ∏ h ∈ W, (R.eval (T * h : ℤ)).natAbs := by
    refine (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.2 fun i _ => subfieldInProof_4 i) uniformPointsIffValuationSubring).1 fun p hp => ?_
    rw [Nat.factorization_prod_apply fun i _ => subfieldInProof_4 i, Nat.factorization_prod_apply fun h e => submoduleInProof_24 h (Finset.mem_erase.1 e).1]
    by_cases hS : p ∈ S
    swap
    · exact (Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd
        (S2Impl p hp hS i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1))).trans_le (Nat.zero_le _)
    have ne : ∀ i ∈ Finset.range (4 * Z) \ S.image j, (i : ℤ) - j p ≠ 0 := fun i hi e =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_image.2 ⟨p, hS, by omega⟩)
    refine (Finset.sum_le_sum (g := fun i : ℕ => (R.eval (T * ((i : ℤ) - j p))).natAbs.factorization p) fun i hi => ?_).trans
      ((Finset.sum_image (f := fun h => (R.eval (T * h : ℤ)).natAbs.factorization p) (g := fun i : ℕ => (i : ℤ) - j p)
        fun i _ i' _ e => by simpa using e).ge.trans (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun i hi => ?_)))
    · have := R1Impl _ (a i) (a (j p)) (Int.natCast_dvd.2 (Nat.ordProj_dvd (F i) p)) (Int.natCast_dvd.2
        ((hp.pow_dvd_iff_le_factorization (subfieldInProof_4 _)).2 (j2Impl p i (Finset.mem_sdiff.1 hi).1)))
      rw [show (a i : ℤ) - a (j p) = T * (i - j p) by simp only [a]; push_cast; ring] at this
      exact (hp.pow_dvd_iff_le_factorization (submoduleInProof_24 _ (ne i hi))).1 (Int.natCast_dvd.1 this)
    · have h1 := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
      have h2 := Finset.mem_range.1 (j1Impl p)
      exact Finset.mem_erase.2 ⟨ne i hi, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have c1 : 2 * Z ≤ (Finset.range (4 * Z) \ S.image j).card := by
    have h1 := Finset.le_card_sdiff (S.image j) (Finset.range (4 * Z))
    have h2 := Finset.card_image_le (s := S) (f := j)
    rw [Finset.card_range] at h1
    omega
  have c2 : W.card = 4 * (2 * Z) := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  refine (Nat.pow_lt_pow_left (Nat.lt_succ_self (U ^ 4)) (n := 2 * Z) (by omega)).not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos _) c1).trans ((Finset.pow_card_le_prod _ _ _ fun i _ => hcoordEach i).trans
      ((Nat.le_of_dvd uniformPointsIffValuationSubring.bot_lt natDegreeBound).trans ((Finset.prod_le_pow_card _ _ U fun h e => U1Impl h ?_).trans_eq (by rw [c2, pow_mul])))))
  have := Finset.mem_Icc.1 (Finset.mem_erase.1 e).2
  omega
end PureShimura.H.FactorizationProdApplyDivXEqZeroTheory

namespace PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory
open Matrix PureShimura.N PureShimura.N.LeOrderSmulMonomialOneEqTheory SiegelModularVarieties.IntegralClosureBounds PureShimuraBounds.submoduleInProof_11.matrixInProof_59
open Finsupp (degree single)
open PureShimuraBounds.K (mulIdentity subgroupEquivEval sAImpl)
theorem submoduleInProof_474 : PureShimuraBounds.submoduleInProof_11.ElimCardSubCondition := fun r k N j b l => by
  have : mulIdentity (sAImpl b) N 0 := ⟨le_of_add_le_left l⟩
  have : mulIdentity (sAImpl b) j 0 := ⟨le_of_add_le_right l⟩
  obtain ⟨c, lc, hc⟩ : MulIdentityMvPolynomialCondition (sAImpl b) 30 fun X =>
    (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := MvPolynomialMulIdentityCondition.ex (by
    repeat' with_reducible first
      | exact MvPolynomialMulIdentityCondition.const (subgroupEquivEval _ _ _) | exact MvPolynomialMulIdentityCondition.idImpl | apply MvPolynomialMulIdentityCondition.add | apply MvPolynomialMulIdentityCondition.mul | refine MvPolynomialMulIdentityCondition.pow ?_ (nb _ _ _))
  refine ⟨c, lc.le, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, mulLePow⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.matrixNeZero φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, mvPowerSeries_3 k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := powPos h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have w1Impl : ∀ i, submoduleInProof_3 k R 1 (M + 1) (D ^ 1) (φ i) := fun i => addLeN.2 fun w hw => mulLePow _ (.inl ⟨i, w, hw, rfl⟩)
  have w2Impl : ∀ g a b, mvPowerSeries_3 k (D ^ 1) (T g a b) := fun g a b => mulLePow _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have submoduleExpSym : ∀ g i, submoduleInProof_3 k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (addLeN.2 fun w hw => mvPowerSeries_3.le (pow_add D _ _ ▸ nilElimCardEq (h1 g) (w2Impl g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => addLeN.1 (w1Impl i) u (c.trans_le hw)) d0 (by omega)).smul ((detInProof_4 ((Nat.factorial_le N.le_succ).trans d1) (w2Impl g)).pow j)
  refine recCard (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (addLeN.1 (w1Impl i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine addLeN.1 (((submoduleDet_3 (fun i => ?_) d1 d2).mul ((submoduleDet_3 (fun i => w1Impl _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (mulLePow z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [submoduleExpSym _ _, (w1Impl _).le d0 one_pos (by omega)]
end PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory
