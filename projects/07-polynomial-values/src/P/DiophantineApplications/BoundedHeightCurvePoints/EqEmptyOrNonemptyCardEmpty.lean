module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount
public import P.DiophantineApplications.BoundedHeightCurvePoints.AdjoinRootFractionRing

public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open Polynomial Real Arithmetic.V.EffectiveForm Corollaries.Curves

namespace MonicDegreeLeCondition_3

private def factorialInProof_17 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (G ((n + 2) ^ 4) * (n + 1))

private theorem polynomialEqCoeff_2 (p : ℚ[X][X]) (i k : ℕ) :
    ((Bivariate.swap p).coeff k).coeff i = (p.coeff i).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = k <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

private theorem coeffIffBivariate (p : ℚ[X][X]) (n : ℕ) :
    (∀ i, (p.coeff i).natDegree ≤ n) ↔ (Bivariate.swap p).natDegree ≤ n := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext i
    rw [polynomialEqCoeff_2, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)
  · intro h i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [← polynomialEqCoeff_2, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), coeff_zero]

private theorem coeffLeN_6 {p q : ℚ[X][X]} {n : ℕ} (hq : q ∣ p) (hp : p ≠ 0)
    (h : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ i, (q.coeff i).natDegree ≤ n := by
  rw [coeffIffBivariate] at h ⊢
  refine (natDegree_le_of_dvd (map_dvd Bivariate.swap hq) fun h0 => hp ?_).trans h
  exact Bivariate.swap.injective (h0.trans (map_zero _).symm)

private theorem isUnitGet {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := h
  have := hP.leadingCoeff
  rw [leadingCoeff_mul] at this
  exact ⟨⟨q.leadingCoeff, r.leadingCoeff, this, by rw [mul_comm]; exact this⟩, rfl⟩

private theorem natDegreePos {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    0 < q.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero h0]
  have := isUnitGet hP h
  rw [leadingCoeff, h0] at this
  exact this.map C

private theorem monicIffEvalEval {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ∀ a b : ℚ, Q.evalEval a b = 0 ↔ q.evalEval a b = 0 := by
  obtain ⟨c, hc1⟩ : ∃ c : ℚ[X], c * q.leadingCoeff = 1 := ⟨_, (isUnitGet hP h).val_inv_mul⟩
  have hcu : IsUnit c := ⟨⟨c, q.leadingCoeff, hc1, by rw [mul_comm]; exact hc1⟩, rfl⟩
  have hc : IsUnit (C c : ℚ[X][X]) := hcu.map C
  refine ⟨C c * q, ?_, (irreducible_isUnit_mul hc).2 hq, hc.mul_left_dvd.2 h, fun a b => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hc1
  · rw [evalEval_mul, evalEval_C, mul_eq_zero, or_iff_right]
    have := (hcu.map (evalRingHom a)).ne_zero
    rwa [coe_evalRingHom] at this

private theorem aevalAevalEqEvalEval {P : ℚ[X][X]} (hP : P.Monic) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (hNeInProof : T.Nonempty) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧
      T.card ≤ P.natDegree * (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
  set m := UniqueFactorizationMonoid.factors P with hm
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP.ne_zero
  have hcover : ∀ z ∈ T, ∃ q ∈ m, q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := by
    intro z hz
    have h0 := hT z hz
    rw [← hu, evalEval_mul, evalEval_multiset_prod] at h0
    have hu0 : evalEval (z 0 : ℚ) (z 1 : ℚ) (u : ℚ[X][X]) ≠ 0 := by
      have := (u.isUnit.map (evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ))).ne_zero
      rwa [coe_evalEvalRingHom] at this
    obtain ⟨q, hq, hq0Impl⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right hu0))
    exact ⟨q, hq, hq0Impl⟩
  have hdegImpl : m.card ≤ P.natDegree := by
    have h1 : m.prod.natDegree ≤ P.natDegree := natDegree_le_of_dvd ⟨u, hu.symm⟩ hP.ne_zero
    have h0 : (0 : ℚ[X][X]) ∉ m := fun h => (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
    rw [natDegree_multiset_prod m h0] at h1
    have h2 := Multiset.card_nsmul_le_sum (s := m.map natDegree) (a := 1) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact natDegreePos hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
        (UniqueFactorizationMonoid.irreducible_of_factor q hq))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨z, hz⟩ := hNeInProof
  obtain ⟨q₀, hq₀, -⟩ := hcover z hz
  obtain ⟨q, hq, hmax⟩ := m.toFinset.exists_max_image
    (fun q => (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card) ⟨q₀, Multiset.mem_toFinset.2 hq₀⟩
  rw [Multiset.mem_toFinset] at hq
  obtain ⟨Q, isMaximalInProof_12, hQi, hQP, hQz⟩ := monicIffEvalEval hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  refine ⟨Q, isMaximalInProof_12, hQi, hQP, ?_⟩
  rw [Finset.filter_congr fun z _ => hQz (z 0 : ℚ) (z 1 : ℚ)]
  calc T.card ≤ (m.toFinset.biUnion fun q => T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨q', hq', hCastPosIdentity_2⟩ := hcover z hz
        exact Finset.mem_biUnion.2 ⟨q', Multiset.mem_toFinset.2 hq', Finset.mem_filter.2 ⟨hz, hCastPosIdentity_2⟩⟩
    _ ≤ ∑ q ∈ m.toFinset, (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := Finset.card_biUnion_le
    _ ≤ m.toFinset.card • (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ P.natDegree * (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le m).trans hdegImpl)

private theorem degreeLe {Q : ℚ[X][X]} {n m : ℕ} (h : DegreeLe Q n) (hnm : n ≤ m) : DegreeLe Q m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem evalEvalInProof_4 {Q : ℚ[X][X]} {J J' : ℝ} {T : Finset (Fin 2 → ℤ)} (h : CountConditionCondition Q J T) (hJImpl : J ≤ J') :
    CountConditionCondition Q J' T :=
  fun z hz => ⟨fun i => ((h z hz).1 i).trans (exp_le_exp.2 hJImpl), (h z hz).2⟩

private theorem logHeightGt_2 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : ArithmeticAbelianHeightsCondition_14 S d a A B) : ArithmeticAbelianHeightsCondition_14 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem evalEvalInProof_7 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : EvalNatDegreeCondition S d a T) : EvalNatDegreeCondition S d b T := by
  obtain ⟨A, B, p, r, α, β, E, hf, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, h11Impl⟩ := h
  exact ⟨A, B, p, r, α, β, E, logHeightGt_2 hab hf, h1, h2, h3, h4, h5.trans hab, h6Impl.trans hab, h7, h8Impl, h9Impl,
    h10Impl.trans hab, h11Impl⟩

private theorem hfInProof_4 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : InjectiveCardCondition S d a T) : InjectiveCardCondition S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, logHeightGt_2 hab hf, logHeightGt_2 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem powBoundInProof_45 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem powLeMax_18 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) :=
  (hG.valuationStrictBound_2 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

private theorem powLeFactorial_8 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : G ((n + 2) ^ 4) ≤ factorialInProof_17 G n :=
  hG.1 (((hG.valuationStrictBound_2 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))))

private theorem addLeFactorial_10 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : G (n + 1) ≤ factorialInProof_17 G n :=
  hG.1 ((show n + 1 ≤ (n + 2) ^ 4 from (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)).trans
    (powLeMax_18 hG n))

private theorem cardLeAnalyticAt {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : 16 * n ^ 3 ≤ factorialInProof_17 G n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans ((powLeMax_18 hG n).trans (hG.valuationStrictBound_2 _).le)

private theorem factorialLePow_32 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : factorialInProof_17 G n ≤ G^[6] n := by
  have a1 : (n + 2) ^ 4 ≤ G^[2] n := hG.powBoundInProof_33 (i := 1) (by simpa using (hG.valuationStrictBound_2 n).le)
    (by have := hG.addBound_4 n; simp only [Function.iterate_one]; omega)
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.powBoundInProof_4 a1
  have a3 : n + 1 ≤ G^[3] n := by have := hG.addLeMax 3 n; omega
  have a4Impl : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := hG.mulLeMax a2 a3
  exact (hG.powBoundInProof_4 a4Impl).trans (hG.powLeSize (by norm_num) le_rfl)

private theorem factorialLePow_37 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : n * factorialInProof_17 G n ≤ G^[7] n :=
  hG.mulLeMax (hG.bLePow 6 n) (factorialLePow_32 hG n)

private theorem cardExpGt {n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (hJImpl : 0 ≤ J) (h : T.card ≤ B) :
    CardExpCondition_2 (fun _ => B) n J T := by
  left
  calc (T.card : ℝ) ≤ B := by exact_mod_cast h
    _ ≤ B * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (by positivity))

private theorem unfoldInProof_3 {G : ℕ → ℕ} {m n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (hJImpl : 0 ≤ J)
    (h : CardExpCondition_2 G m J T) (hnm : n ≤ m) (hB : G m ≤ B) : CardExpCondition_2 (fun _ => B) n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    refine h.trans (mul_le_mul (by exact_mod_cast hB) (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left hJImpl (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · right
    refine ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hB), fun i => (hp i).trans hB, fun x hx => ?_⟩
    obtain ⟨s, hs1, hs2Impl⟩ := hs x hx
    exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hJImpl)), hs2Impl⟩

private theorem hTCard {G' : ℕ → ℕ} {n B : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hJImpl : 0 ≤ J)
    (h : CardExpCondition_2 (fun _ => B) n J T₀) (hsub : T₀ ⊆ T) (hcard : T.card ≤ n * T₀.card) (h1 : n * B ≤ G' n)
    (h2 : B ≤ G' n) : CardExpCondition_2 G' n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    calc (T.card : ℝ) ≤ n * T₀.card := by exact_mod_cast hcard
      _ ≤ n * (B * exp (J / (n + 1))) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((n * B : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
      _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (exp_pos _).le
  · right
    refine ⟨p, T', hT'.trans hsub, ?_, fun i => (hp i).trans h2, fun x hx => ?_⟩
    · calc T.card ≤ n * T₀.card := hcard
        _ ≤ n * (B * T'.card) := Nat.mul_le_mul_left _ hc
        _ = n * B * T'.card := by ring
        _ ≤ G' n * T'.card := Nat.mul_le_mul_right _ h1
    · obtain ⟨s, hs1, hs2Impl⟩ := hs x hx
      exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hJImpl)), hs2Impl⟩

private theorem algebraicClosureNatDegree {D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop}
    (mono : ∀ {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}, a ≤ b → D S d a T →
      D S d b T)
    {G : ℕ → ℕ} (hG : ValuationCondition G) (arithmeticEffectiveForm_3 : TendstoIdealMembershipCondition G D) (count : NumberFieldMonicCondition G D) {n : ℕ} {J : ℝ} (hJImpl : 1 ≤ J)
    {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe Q n)
    (hz : CountConditionCondition Q J T) (hD : D (k := AlgebraicClosure ℚ) (fun _ => True) Q.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ factorialInProof_17 G n * exp (J / (n + 1)) := by
  obtain ⟨F, _, _, hF, hDF⟩ := arithmeticEffectiveForm_3 Q.natDegree ((n + 2) ^ 4) J T (hd.1.trans (powBoundInProof_45 n)) hJImpl
    (fun z hzT => (hz z hzT).1) hD
  have hlevel := powLeMax_18 hG n
  have h1 : 1 ≤ G ((n + 2) ^ 4) := by have := hG.addBound_4 ((n + 2) ^ 4); omega
  have h1Impl : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by exact_mod_cast h1
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h2aImpl : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.add_memInProof (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) := h2aImpl.trans hF'
  have hJ1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hJJ : J ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := (powBoundInProof_45 n).trans hlevel
  have hc := count (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * J) Q T F hJ1 hm hi (degreeLe hd hn)
    (evalEvalInProof_4 hz hJJ) ⟨hF.1.trans hF', hF.2⟩ (mono h2 hDF)
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

private theorem factorialGt_15 (branch : MonicEvalEvalCondition) (rangeMemNonunits : LaurentSeriesMonicCondition) (orderInl : SquarefreeNatDegreeCondition)
    (fraction : MonicDegreeLeCondition) (evalEvalInProof_5 : GeneratorsConditionArithmetic) (evalEvalInProof_3 : OrderMonicCondition) (common : CharZeroMonicCondition)
    {G : ℕ → ℕ} (hG : ValuationCondition G) (high : NumberFieldGenusCondition G) (liftInProof_13 : TendstoIdealMembershipCondition G EvalNatDegreeCondition)
    (arithmeticEffectiveForm_11 : TendstoIdealMembershipCondition G InjectiveCardCondition) (polynomial : MonicDegreeLeCondition_2 G) (univFilter_35 : NumberFieldMonicCondition G EvalNatDegreeCondition)
    (liftInProof_18 : NumberFieldMonicCondition G InjectiveCardCondition) {n : ℕ} {J : ℝ} (hJImpl : 1 ≤ J) {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe Q n) (hz : CountConditionCondition Q J T) :
    CardExpCondition_2 (fun _ => factorialInProof_17 G n) n J T := by
  have hJ0Impl : 0 ≤ J := by linarith
  have hpos : 0 < Q.natDegree := natDegreePos hm dvd_rfl hi
  by_cases hsingImpl : ∀ z ∈ T, (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0
  · refine cardExpGt hJ0Impl (le_trans ?_ (cardLeAnalyticAt hG n))
    have hNeInProof : derivative Q ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative Q).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (Fin 2 → ℤ)) ⊆ {z : Fin 2 → ℤ | Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧
        (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0} := fun z hzT => ⟨(hz z hzT).2, hsingImpl z hzT⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n Q (derivative Q) hm hi hd hNeInProof hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at hsingImpl
  obtain ⟨z, hzT, hz0Impl⟩ := hsingImpl
  obtain ⟨K, _, _, t, y, hmodImpl⟩ := Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData.irreducibleFractionRing Q hi hpos
  obtain ⟨hPolynomialMembership, ι, hι⟩ := branch K Q t y (z 0 : ℚ) (z 1 : ℚ) hm hmodImpl (hz z hzT).2 hz0Impl
  by_cases hg : 2 ≤ Corollaries.Curves.functionFieldGenus ℚ K
  · refine cardExpGt hJ0Impl (le_trans ?_ (addLeFactorial_10 hG n))
    have hsetImpl := high n ℚ K Q t y hPolynomialMembership hg hmodImpl hd hm.isPrimitive
    rw [Module.finrank_self] at hsetImpl
    have hsub : (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) '' ↑T ⊆ {p : ℚ × ℚ | Q.evalEval p.1 p.2 = 0} := by
      rintro _ ⟨z, hzT, rfl⟩
      exact (hz z hzT).2
    have hinj : Set.InjOn (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) ↑T := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq, Int.cast_inj] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2
    have h := Set.encard_le_encard hsub
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans hsetImpl
  have hV : ∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, OrderValuationSubringCondition ι j f := by
    intro j
    obtain ⟨V, h1, h2⟩ := rangeMemNonunits K Q t y (z 0 : ℚ) (z 1 : ℚ) ι hm hmodImpl (hz z hzT).2 hz0Impl hPolynomialMembership hι j
    exact ⟨V, by omega, h2⟩
  have hCellIdentity_4 := (orderInl K ι hPolynomialMembership hV).elim
    (evalEvalInProof_5 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm hmodImpl hPolynomialMembership hd hι hz)
    (evalEvalInProof_3 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm hmodImpl hPolynomialMembership hd hι hz)
  rcases hCellIdentity_4 with hp | hu | hc
  · exact unfoldInProof_3 hJ0Impl (polynomial _ J Q T hJImpl hm (degreeLe hd (powBoundInProof_45 n)) hz hp) (powBoundInProof_45 n)
      (powLeFactorial_8 hG n)
  · exact Or.inl (algebraicClosureNatDegree (D := EvalNatDegreeCondition) evalEvalInProof_7 hG liftInProof_13 univFilter_35 hJImpl hm hi hd hz hu)
  · exact Or.inl (algebraicClosureNatDegree (D := InjectiveCardCondition) hfInProof_4 hG arithmeticEffectiveForm_11 liftInProof_18 hJImpl hm hi hd hz hc)

end MonicDegreeLeCondition_3

open MonicDegreeLeCondition_3 in
theorem eqEmptyOrNonemptyCardEmpty (branch : MonicEvalEvalCondition) (rangeMemNonunits : LaurentSeriesMonicCondition) (orderInl : SquarefreeNatDegreeCondition)
    (fraction : MonicDegreeLeCondition) (evalEvalInProof_5 : GeneratorsConditionArithmetic) (evalEvalInProof_3 : OrderMonicCondition) (common : CharZeroMonicCondition)
    (G G' : ℕ → ℕ) (hG : Arithmetic.V.EffectiveForm.Lift G G') (high : Corollaries.Curves.NumberFieldGenusCondition G)
    (liftInProof_13 : TendstoIdealMembershipCondition G EvalNatDegreeCondition) (arithmeticEffectiveForm_11 : TendstoIdealMembershipCondition G InjectiveCardCondition) (polynomial : MonicDegreeLeCondition_2 G)
    (univFilter_35 : NumberFieldMonicCondition G EvalNatDegreeCondition) (liftInProof_18 : NumberFieldMonicCondition G InjectiveCardCondition) : MonicDegreeLeCondition_3 G' := by
  intro n J P T hJImpl hP hd hz
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · left
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, isMaximalInProof_12, hQi, hQP, hcard⟩ := aevalAevalEqEvalEval hP (fun z hzT => (hz z hzT).2) hT
  have hNatDegreeLeN_2 : DegreeLe Q n :=
    ⟨(natDegree_le_of_dvd hQP hP.ne_zero).trans hd.1, coeffLeN_6 hQP hP.ne_zero hd.2⟩
  have hzQ : CountConditionCondition Q J (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) := fun z hzT => by
    rw [Finset.mem_filter] at hzT
    exact ⟨(hz z hzT.1).1, hzT.2⟩
  exact hTCard hJ0Impl (factorialGt_15 branch rangeMemNonunits orderInl fraction evalEvalInProof_5 evalEvalInProof_3 common hG.1 high
    liftInProof_13 arithmeticEffectiveForm_11 polynomial univFilter_35 liftInProof_18 hJImpl isMaximalInProof_12 hQi hNatDegreeLeN_2 hzQ) (Finset.filter_subset _ _)
    (hcard.trans (Nat.mul_le_mul_right _ hd.1)) (hG.le (factorialLePow_37 hG.1 n) (by norm_num))
    (hG.le (factorialLePow_32 hG.1 n) (by norm_num))

end Corollaries.IntegralPointsOnCurves
