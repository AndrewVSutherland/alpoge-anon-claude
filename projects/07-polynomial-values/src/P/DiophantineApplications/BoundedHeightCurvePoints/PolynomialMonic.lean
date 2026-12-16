module
public import P.DiophantineApplications.BoundedHeightCurvePoints.BirationalData

public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
open Polynomial Real IntermediateField Arithmetic.V.EffectiveForm Corollaries.Curves

namespace IrreducibleIffNatDegreeDivAddOneTheory

private theorem natDegreeBound_23 {k K : Type} [Field k] [Field K] [Algebra k K] {P q : k[X][X]} {x y : K}
    (h : IsModel P x y) (hq : q.Monic) (hy : q.eval₂ (aeval x : k[X] →ₐ[k] K).toRingHom y = 0) :
    P.natDegree ≤ q.natDegree := by
  let ψ : k[X] →+* k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom
  have hψ : (algebraMap k⟮x⟯ K).comp ψ = (aeval x : k[X] →ₐ[k] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hq' : (q.map ψ).Monic := hq.map ψ
  have oneLeExpExp : aeval y (q.map ψ) = 0 := by rw [aeval_def, eval₂_map, hψ]; exact hy
  have hint : IsIntegral k⟮x⟯ y := ⟨q.map ψ, hq', oneLeExpExp⟩
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ q.natDegree := by
    rw [← hq.natDegree_map ψ]
    exact natDegree_le_of_dvd (minpoly.dvd _ y oneLeExpExp) hq'.ne_zero
  have htop : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (k⟮x⟯⟮y⟯).restrictScalars k := by
      rw [adjoin_simple_adjoin_simple, h.adjoin_eq]
      trivial
    exact hz
  have hfin := adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at hfin
  rw [h.natDegree_eq, hfin]
  exact hle

private theorem irreducible {k K : Type} [Field k] [Field K] [Algebra k K] {P : k[X][X]} {x y : K} (hP : P.Monic)
    (h : IsModel P x y) : Irreducible P := by
  rw [hP.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := h.natDegree_pos
    rw [h1, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = P.natDegree := by rw [← hfg, hf.natDegree_mul hg]
    have oneLeExpExp := h.root
    rw [← hfg, eval₂_mul, mul_eq_zero] at oneLeExpExp
    rcases oneLeExpExp with hr | hr
    · have := natDegreeBound_23 h hf hr
      omega
    · have := natDegreeBound_23 h hg hr
      omega

private theorem evalEvalInProof_4 {P : ℚ[X][X]} {J J' : ℝ} {T : Finset (ℚ × ℚ)} (h : CountConditionCondition P J T) (hJImpl : J ≤ J') :
    CountConditionCondition P J' T :=
  fun z hz => ⟨(h z hz).1.trans hJImpl, (h z hz).2.1.trans hJImpl, (h z hz).2.2⟩

private theorem degreeLe {P : ℚ[X][X]} {n m : ℕ} (h : DegreeLe P n) (hnm : n ≤ m) : DegreeLe P m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem logHeightGt_2 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : ArithmeticAbelianHeightsCondition_14 S d a A B) : ArithmeticAbelianHeightsCondition_14 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem hfInProof_4 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (ℚ × ℚ)}
    (hab : a ≤ b) (h : InjectiveCardCondition S d a T) : InjectiveCardCondition S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, logHeightGt_2 hab hf, logHeightGt_2 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem powBoundInProof_45 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem powLeMax_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : (n + 2) ^ 4 ≤ G^[2] n :=
  hG.powBoundInProof_33 (i := 1) (by simpa using (hG.valuationStrictBound_2 n).le)
    (by have := hG.addBound_4 n; simp only [Function.iterate_one]; omega)

private theorem cardLeAnalyticAt {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : 16 * n ^ 3 ≤ G^[2] n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans (powLeMax_4 hG n)

private theorem factorialBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := by
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.powBoundInProof_4 (powLeMax_4 hG n)
  have a3 : n + 1 ≤ G^[3] n := by have := hG.addLeMax 3 n; omega
  exact hG.mulLeMax a2 a3

private theorem addLePow_10 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : 3 * G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[6] n := by
  have ackBound_2 : G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[5] n := hG.powBoundInProof_4 (factorialBound_2 hG n)
  have a3 : 3 ≤ G^[5] n := by have := hG.addLeMax 5 n; omega
  exact hG.mulLeMax a3 ackBound_2

private theorem expBound_4 {a J : ℝ} (n : ℕ) (ha : 1 ≤ a) (hJImpl : 0 ≤ J) :
    exp (a * max 1 J / (a * (n + 1) + 1)) ≤ 3 * exp (J / (n + 1)) := by
  have hJ' : 0 < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax : max 1 J ≤ J + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : a * max 1 J / (a * (n + 1) + 1) ≤ max 1 J / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h2 : max 1 J / (n + 1) ≤ J / (n + 1) + 1 := by
    rw [div_add_one hn.ne', div_le_div_iff_of_pos_right hn]
    have : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    linarith
  calc exp (a * max 1 J / (a * (n + 1) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.2 (h1.trans h2)
    _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
    _ ≤ 3 * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

private theorem algebraicClosureNatDegree {G : ℕ → ℕ} (hG : ValuationCondition G) (arithmeticEffectiveForm_3 : TendstoIdealMembershipCondition G) (natDegreeLtOfLeOfLt : NumberFieldMonicCondition G) {n : ℕ} {J : ℝ}
    (hJImpl : 0 ≤ J) {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)} (hm : P.Monic) (hi : Irreducible P) (hd : DegreeLe P n)
    (hz : CountConditionCondition P J T) (hD : InjectiveCardCondition (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ (3 * G (G ((n + 2) ^ 4) * (n + 1)) : ℕ) * exp (J / (n + 1)) := by
  have hJ1 : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  obtain ⟨F, _, _, hF, hDF⟩ := arithmeticEffectiveForm_3 P.natDegree ((n + 2) ^ 4) (max 1 J) T (hd.1.trans (powBoundInProof_45 n)) hJ1
    (fun z hzT => ⟨(hz z hzT).1.trans (le_max_right _ _), (hz z hzT).2.1.trans (le_max_right _ _)⟩) hD
  have hlevel : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := (hG.valuationStrictBound_2 _).le
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h2aImpl : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.add_memInProof (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by
    have := hG.addBound_4 ((n + 2) ^ 4)
    exact_mod_cast (by omega : 1 ≤ G ((n + 2) ^ 4))
  have hMaxIdentity_44 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith
  have hJJ : J ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith [le_max_right 1 J]
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := ((powBoundInProof_45 n).trans hlevel).trans hF'
  have hc := natDegreeLtOfLeOfLt (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * max 1 J) P T F hMaxIdentity_44 hm hi
    (degreeLe hd hn) (evalEvalInProof_4 hz hJJ) ⟨hF.1.trans hF', hF.2⟩ (hfInProof_4 (h2aImpl.trans hF') hDF)
  have he := expBound_4 n h1 hJImpl
  push_cast at hc ⊢
  calc (T.card : ℝ) ≤ _ := hc
    _ ≤ G (G ((n + 2) ^ 4) * (n + 1)) * (3 * exp (J / (n + 1))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

end IrreducibleIffNatDegreeDivAddOneTheory

open IrreducibleIffNatDegreeDivAddOneTheory in
theorem polynomialMonic_2 (model : NumberFieldWeierstrassCurveCondition_32) (common : CharZeroMonicCondition) (G G' : ℕ → ℕ) (hG : Arithmetic.V.EffectiveForm.Lift G G')
    (high : Corollaries.Curves.NumberFieldGenusCondition G) (arithmeticEffectiveForm_3 : Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition.TendstoIdealMembershipCondition G)
    (natDegreeLtOfLeOfLt : NumberFieldMonicCondition G) : GenusDegreeLeCondition Polynomial.Monic G' := by
  intro n J K _ _ P x y T hJImpl hPolynomialMembership hsmoothInProof hmodImpl hd hprim hm hz
  have hi : Irreducible P := irreducible hm hmodImpl
  have hexpImpl : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have mvPolynomialLeFinrank : ∀ B : ℕ, T.card ≤ B → B ≤ G' n → (T.card : ℝ) ≤ G' n * exp (J / (n + 1)) := fun B h1 h2 =>
    calc (T.card : ℝ) ≤ G' n := by exact_mod_cast h1.trans h2
      _ ≤ G' n * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) hexpImpl
  by_cases hg : 2 ≤ functionFieldGenus ℚ K
  · refine mvPolynomialLeFinrank (G (n + 1)) ?_ (hG.le (hG.1.powBoundInProof_4 (i := 1) (by simpa using hG.1.addLeMax 1 n)) (by norm_num))
    have hsetImpl := high n ℚ K P x y hPolynomialMembership hg hmodImpl hd hprim
    rw [Module.finrank_self] at hsetImpl
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun z hzT => (hz z hzT).2.2
    have h := (Set.encard_le_encard hsub).trans hsetImpl
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hg1 : functionFieldGenus ℚ K = 1 := by omega
  have hpos : 0 < P.natDegree := hmodImpl.natDegree_pos
  by_cases hsingImpl : ∀ z ∈ T, (derivative P).evalEval z.1 z.2 = 0
  · refine mvPolynomialLeFinrank (16 * n ^ 3) ?_ (hG.le (cardLeAnalyticAt hG.1 n) (by norm_num))
    have hNeInProof : derivative P ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative P).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧
        (derivative P).evalEval (z.1 : ℚ) (z.2 : ℚ) = 0} := fun z hzT => ⟨(hz z hzT).2.2, by simpa using hsingImpl z hzT⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n P (derivative P) hm hi hd hNeInProof hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at hsingImpl
  obtain ⟨z, hzT, hz0Impl⟩ := hsingImpl
  have hD := model K P x y z.1 z.2 n J T hm hmodImpl hg1 hd (hz z hzT).2.2 hz0Impl hz
  refine (algebraicClosureNatDegree hG.1 arithmeticEffectiveForm_3 natDegreeLtOfLeOfLt hJImpl hm hi hd hz hD).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hG.le (addLePow_10 hG.1 n) (by norm_num)

end Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
