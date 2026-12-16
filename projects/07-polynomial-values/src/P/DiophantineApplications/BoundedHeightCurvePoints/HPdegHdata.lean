module
public import P.DiophantineApplications.BoundedHeightCurvePoints.AevalIff

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open Polynomial Real Height Arithmetic.V.EffectiveForm AevalAevalEquivSymmApplyLeadingTheory

namespace MonicDegreeLeCondition_2

theorem aevalConditionLeLog {G : ℕ → ℕ} (zero : MvPolynomialCardCondition_15 G) {n d d' N : ℕ} {J : ℝ} (hJImpl : 1 ≤ J)
    (hd : d ≤ n) (hd' : d' ≤ n) (hN : N = 2 * n ^ 2 + 1) (w : Fin N → Fin 2 → ℤ)
    (hwJ : ∀ i k, |(w i k : ℝ)| ≤ exp J) {i₀ i₁ : Fin N} {pr matrixInProof_4 : ℚ[X]} (hpr : pr.natDegree ≤ d)
    (hqr : matrixInProof_4.natDegree ≤ d') (τ : Fin N → ℚ) (hp : ∀ i, pr.eval (τ i) = w i 0)
    (hq : ∀ i, matrixInProof_4.eval (τ i) = w i 1) (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : PlaceCarrier d d' N → F), AevalCondition_5 (matrixCard d d' N w i₀ i₁) u ∧
      ∀ v, logHeight₁ (u v) ≤ G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) := by
  have listHeightLog : 0 ≤ J + log (n + 2) := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    linarith
  have hExpIdentity_99 : exp (J + log (n + 2)) = exp J * (n + 2) := by rw [exp_add, exp_log (by positivity)]
  set u₀ : PlaceCarrier d d' N → ℚ := Sum.elim (fun j => pr.coeff j) (Sum.elim (fun j => matrixInProof_4.coeff j) τ) with minimalPeriodInProof
  have aevalElim_16 : AevalCondition_5 (matrixCard d d' N w i₀ i₁) (fun v => algebraMap ℚ (AlgebraicClosure ℚ) (u₀ v)) := by
    rw [aevalConditionIffInl]
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h2 := hp i
      rw [eval_eq_sum_range' (n := d + 1) (by omega)] at h2
      simp only [minimalPeriodInProof, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => pr.coeff j * τ i ^ j), h2]
      simp
    · have h2 := hq i
      rw [eval_eq_sum_range' (n := d' + 1) (by omega)] at h2
      simp only [minimalPeriodInProof, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => matrixInProof_4.coeff j * τ i ^ j), h2]
      simp
    · simp [minimalPeriodInProof, h0]
    · simp [minimalPeriodInProof, h1]
  have hCardEqCardLeUniv_4 : Fintype.card (PlaceCarrier d d' N) ≤ 2 * n ^ 2 + 2 * n + 3 := by
    simp only [PlaceCarrier, Fintype.card_sum, Fintype.card_fin]
    omega
  have hAevalIdentity_14 : ∀ f ∈ matrixCard d d' N w i₀ i₁, SizedImpl (2 * n ^ 2 + 2 * n + 3) (J + log (n + 2)) f := by
    refine matrixCardSized (by omega) (fun i k => ?_) ?_
    · have hmax : ((max d d' + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : max d d' + 1 ≤ n + 1)
      have hExpEqExpLog : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [hExpIdentity_99]
      push_cast at hmax ⊢
      nlinarith [hwJ i k]
    · have hExpEqExpLog : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [hExpIdentity_99]
      nlinarith
  obtain ⟨F, fractionRingMvPolynomial_13, hHPdeg_4, u, -, iooCarrier_4, hFinrankIdentity⟩ := zero _ _ _ _ hCardEqCardLeUniv_4 listHeightLog hAevalIdentity_14 ⟨_, aevalElim_16⟩
  exact ⟨F, fractionRingMvPolynomial_13, hHPdeg_4, u, iooCarrier_4, hFinrankIdentity⟩

theorem inlEqAlgebraMap {F : Type} [Field F] [CharZero F] {n N : ℕ} {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (hPdeg : Corollaries.Curves.DegreeLe P n)
    (hdata : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp0 : 0 < p.natDegree) (hpn : p.natDegree ≤ n) (hqnImpl : q.natDegree ≤ n) (hN : 2 * n ^ 2 < N)
    (w : Fin N → Fin 2 → ℤ) (injectiveInProof_271 : Function.Injective w) (hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0)
    (hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0) (i₀ i₁ : Fin N) (u : PlaceCarrier p.natDegree q.natDegree N → F)
    (hz : AevalCondition_5 (matrixCard p.natDegree q.natDegree N w i₀ i₁) u) (j : Fin (p.natDegree + 1)) :
    u (Sum.inl j) = algebraMap ℚ F ((p.comp (C (aevalIff_4 A B (w i₁) - aevalIff_4 A B (w i₀)) * X +
      C (aevalIff_4 A B (w i₀)))).coeff j) := by
  rw [aevalConditionIffInl] at hz
  obtain ⟨hxF, nonnegativeGt, h0F, hHouseEqHouseIntCast⟩ := hz
  set s : Fin N → ℚ := fun i => aevalIff_4 A B (w i) with hs
  set σ : Fin N → F := fun i => u (Sum.inr (Sum.inr i)) with hσ
  set pt : F[X] := ∑ j : Fin (p.natDegree + 1), C (u (Sum.inl j)) * X ^ (j : ℕ) with hptImpl
  set cardLeIntermediateField : F[X] := ∑ j : Fin (q.natDegree + 1), C (u (Sum.inr (Sum.inl j))) * X ^ (j : ℕ) with hqt
  have hAlgebraMapIdentity_256 : ∀ m : ℤ, (m : F) = algebraMap ℚ F (m : ℚ) := fun m => by simp
  have hEvalEqAlgebraMap_4 : ∀ i, pt.eval (σ i) = algebraMap ℚ F (w i 0 : ℚ) := fun i => by
    rw [← hAlgebraMapIdentity_256, ← hxF i]; simp [hptImpl, eval_finsetSum, hσ]
  have hEvalEqAlgebraMap_5 : ∀ i, cardLeIntermediateField.eval (σ i) = algebraMap ℚ F (w i 1 : ℚ) := fun i => by
    rw [← hAlgebraMapIdentity_256, ← nonnegativeGt i]; simp [hqt, eval_finsetSum, hσ]
  have hInjectiveIdentity_4 : Function.Injective σ := by
    intro i j hij
    apply injectiveInProof_271
    funext k
    fin_cases k
    · have h1 := (hEvalEqAlgebraMap_4 i).symm.trans ((congrArg pt.eval hij).trans (hEvalEqAlgebraMap_4 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
    · have h1 := (hEvalEqAlgebraMap_5 i).symm.trans ((congrArg cardLeIntermediateField.eval hij).trans (hEvalEqAlgebraMap_5 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
  have hNatDegreeIdentity_46 : pt.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hNatDegreeIdentity_49 : cardLeIntermediateField.natDegree ≤ q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have logHeightLeFinrank : ∀ (r : F) (R : ℚ[X][X]), (aevalAeval pt cardLeIntermediateField R).eval r = aevalAeval (pt.eval r) (cardLeIntermediateField.eval r) R :=
    fun r R => by simpa [coe_aeval_eq_eval] using aevalAevalEqRed ((Polynomial.aeval r).restrictScalars ℚ) pt cardLeIntermediateField R
  have hAevalIdentity_133 : ∀ (r : F) (R : ℚ[X]), (aeval pt R).eval r = aeval (pt.eval r) R := fun r R => by
    simpa [coe_aeval_eq_eval] using (aeval_algHom_apply ((Polynomial.aeval r).restrictScalars ℚ) pt R).symm
  have hcast : ∀ (x y : ℚ) (R : ℚ[X][X]),
      aevalAeval (algebraMap ℚ F x) (algebraMap ℚ F y) R = algebraMap ℚ F (R.evalEval x y) := fun x y R => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact (aevalAevalEqRed (Algebra.ofId ℚ F) x y R).symm
  have hAevalAevalIdentity_3 : aevalAeval pt cardLeIntermediateField P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hInjectiveIdentity_4 (fun i => ?_) ?_
    · rw [logHeightLeFinrank, hEvalEqAlgebraMap_4, hEvalEqAlgebraMap_5, hcast, hw0 i, map_zero]
    · refine (aevalAevalLeNatDegree pt cardLeIntermediateField hPdeg).trans_lt ?_
      have h1 := Nat.mul_le_mul_left n (hNatDegreeIdentity_46.trans hpn)
      have h2 := Nat.mul_le_mul_left n (hNatDegreeIdentity_49.trans hqnImpl)
      simp only [Fintype.card_fin]
      nlinarith
  have hBDistinct : aeval pt B ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (σ i₀)) h0
    rw [hAevalIdentity_133, hEvalEqAlgebraMap_4, aeval_algebraMap_apply, eval_zero, coe_aeval_eq_eval] at h1
    exact hwB i₀ ((algebraMap ℚ F).injective (h1.trans (map_zero _).symm))
  obtain ⟨t, ht1Impl, htp, -, htA⟩ := natDegreeEqAeval hdata hp0 hNatDegreeIdentity_46 hAevalAevalIdentity_3 hBDistinct
  have hEvalEqAlgebraMap_3 : ∀ i, t.eval (σ i) = algebraMap ℚ F (s i) := by
    intro i
    have h1 := congrArg (eval (σ i)) htA
    rw [eval_mul, hAevalIdentity_133, logHeightLeFinrank, hEvalEqAlgebraMap_4, hEvalEqAlgebraMap_5, hcast, aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
    rw [hs]
    simp only [aevalIff_4, map_div₀]
    exact eq_div_of_mul_eq (by simpa using hwB i) h1
  have ht0Impl : t.coeff 0 = algebraMap ℚ F (s i₀) := by
    have h1 := hEvalEqAlgebraMap_3 i₀
    rw [eq_X_add_C_of_natDegree_le_one ht1Impl] at h1
    simpa [hσ, h0F] using h1
  have hCoeffEqAlgebraMap : t.coeff 1 = algebraMap ℚ F (s i₁ - s i₀) := by
    have h1 := hEvalEqAlgebraMap_3 i₁
    rw [eq_X_add_C_of_natDegree_le_one ht1Impl] at h1
    simp only [hσ, hHouseEqHouseIntCast, eval_add, eval_mul, eval_C, eval_X, mul_one] at h1
    rw [map_sub, ← h1, ht0Impl]
    ring
  have hTEqAlgebraMap : t = (C (s i₁ - s i₀) * X + C (s i₀)).map (algebraMap ℚ F) := by
    rw [eq_X_add_C_of_natDegree_le_one ht1Impl, ht0Impl, hCoeffEqAlgebraMap]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have hPtEqAlgebraMap : pt = (p.comp (C (s i₁ - s i₀) * X + C (s i₀))).map (algebraMap ℚ F) := by
    rw [← htp, hTEqAlgebraMap, Polynomial.map_comp, ← aevalEqAlgebraMap_17]
  have hc : pt.coeff j = u (Sum.inl j) := by
    rw [hptImpl, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow]
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hb
      · rfl
    · simp
  rw [← hc, hPtEqAlgebraMap, coeff_map]

theorem expBound_196 {n : ℕ} {d J Γ G' H x : ℝ} {k : ℤ} (hH : H = Γ * (1 + (J + log (n + 2)))) (hJImpl : 1 ≤ J)
    (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') (hx : |x| ≤ exp J)
    (hk : |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|)) : |(k : ℝ)| ≤ exp (G' * J) := by
  have hExpEqExpLog : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hsum : d + 1 + |x| ≤ exp (J + log (n + 2)) := by
    rw [exp_add, exp_log (by positivity)]
    have hnz : (0 : ℝ) ≤ n := by positivity
    nlinarith
  calc |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|) := hk
    _ ≤ exp ((d + 4) * H) * exp (J + log (n + 2)) := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp ((d + 4) * H + (J + log (n + 2))) := (exp_add _ _).symm
    _ ≤ exp (G' * J) := exp_le_exp.2 (by rw [hH]; exact logBound_6 hJImpl hd hΓ hG)

theorem cardIdentity_142 {G' : ℕ → ℕ} {n : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hT₀ : T₀ ⊆ T)
    (hcard : T.card ≤ G' n * T₀.card) {pr matrixInProof_4 : ℚ[X]} (hpr : pr.natDegree ≤ G' n) (hqr : matrixInProof_4.natDegree ≤ G' n)
    (τ : (Fin 2 → ℤ) → ℚ) (hτ : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ matrixInProof_4.eval (τ z) = z 1) {a : ℤ} (ha : a ≠ 0)
    (hk : ∀ z ∈ T₀, ∃ k : ℤ, (k : ℚ) = a * τ z ∧ |(k : ℝ)| ≤ exp (G' n * J)) :
    ∃ (p : Fin 2 → ℚ[X]) (T' : Finset (Fin 2 → ℤ)), T' ⊆ T ∧ T.card ≤ G' n * T'.card ∧
      (∀ i, (p i).natDegree ≤ G' n) ∧ ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G' n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i := by
  have hlinImpl : (C ((a : ℚ)⁻¹) * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((a : ℚ)⁻¹) 1
  refine ⟨![pr.comp (C ((a : ℚ)⁻¹) * X), matrixInProof_4.comp (C ((a : ℚ)⁻¹) * X)], T₀, hT₀, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hpr hlinImpl).trans (by simp))
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hqr hlinImpl).trans (by simp))
  · intro z hz
    obtain ⟨k, hAddLeB, hkbImpl⟩ := hk z hz
    refine ⟨k, hkbImpl, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hka : (a : ℚ)⁻¹ * k = τ z := by rw [hAddLeB, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    intro i
    fin_cases i
    · simp [eval_comp, hka, (hτ z hz).1]
    · simp [eval_comp, hka, (hτ z hz).2]

end MonicDegreeLeCondition_2

open MonicDegreeLeCondition_2 in
theorem hPdegHdata (G G' : ℕ → ℕ) (hG : Arithmetic.V.EffectiveForm.Lift G G') (zero : MvPolynomialCardCondition_15 G) : MonicDegreeLeCondition_2 G' := by
  intro n J P T hJImpl hSubringGtMvPolynomial hPdeg hZImpl hPdegInProof_3
  obtain ⟨A, B, p, q, hB0, hNatDegreeLeN_3, hp0, hpn, hqnImpl, hdata⟩ := hPdegInProof_3
  classical
  obtain ⟨hG1Impl, hCoeffMemSubring⟩ := logBound_5 hG n
  have hPowIdentity_641 : ((n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) : ℝ) ≤ G' n := by exact_mod_cast hCoeffMemSubring
  have hPowIdentity_544 : (1 : ℝ) ≤ G (2 * n ^ 2 + 2 * n + 3) := by exact_mod_cast hG1Impl
  have hn : 1 ≤ n := hp0.trans_le hpn
  have hFInProof : 2 * n ^ 2 + 2 * n + 3 ≤ G (2 * n ^ 2 + 2 * n + 3) :=
    le_trans ((Nat.lt_pow_self (by omega : 1 < 2 * n ^ 2 + 2 * n + 3 + 2)).le.trans' (by omega)) (hG.1.2 _)
  have hPolynomialDvdG : (n + 5) ^ 2 * (2 * n ^ 2 + 2 * n + 3) ≤ G' n := le_trans (Nat.mul_le_mul_left _ hFInProof) hCoeffMemSubring
  have hAddSubgroupDistinct : n * n + 1 ≤ G' n := by nlinarith
  have hzeroImpl : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := fun z hz => (hZImpl z hz).2
  set T₀ := T.filter (fun z => B.eval (z 0 : ℚ) ≠ 0) with hT₀
  have hcard : T.card ≤ T₀.card + n * n := by
    have h2 := filterLeMul hSubringGtMvPolynomial hPdeg.1 hB0 hNatDegreeLeN_3 T hzeroImpl
    have h1 : T ⊆ T₀ ∪ T.filter (fun z => B.eval (z 0 : ℚ) = 0) := by
      intro z hz
      by_cases h : B.eval (z 0 : ℚ) = 0 <;> simp [hT₀, hz, h]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases finsuppSingle_53 : T₀.card ≤ 2 * n ^ 2
  · left
    have h1 : T.card ≤ G' n := by nlinarith
    have h2 : (1 : ℝ) ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
    have h3 : (T.card : ℝ) ≤ G' n := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ G' n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  right
  set N := 2 * n ^ 2 + 1 with hN
  obtain ⟨S, hST, hRootsIdentity⟩ := Finset.exists_subset_card_eq (show N ≤ T₀.card by omega)
  let e : S ≃ Fin N := S.equivFin.trans (finCongr hRootsIdentity)
  set w : Fin N → Fin 2 → ℤ := fun i => (e.symm i : Fin 2 → ℤ) with hw
  have hwTImpl : ∀ i, w i ∈ T₀ := fun i => hST (e.symm i).2
  have injectiveInProof_271 : Function.Injective w := fun i j h => e.symm.injective (Subtype.ext h)
  have hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0 := fun i => hzeroImpl _ (Finset.mem_filter.1 (hwTImpl i)).1
  have hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0 := fun i => (Finset.mem_filter.1 (hwTImpl i)).2
  have hPowBound_4 : 3 ≤ N := by nlinarith
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  set s : Fin N → ℚ := fun i => aevalIff_4 A B (w i) with hs
  have hMulMemAdjoin : ∀ i, p.eval (s i) = w i 0 ∧ q.eval (s i) = w i 1 := fun i => evalIdentity_6 hdata (hw0 i) (hwB i)
  have hsinj : Function.Injective s := by
    intro i j h
    apply injectiveInProof_271
    funext k
    fin_cases k
    · exact_mod_cast (hMulMemAdjoin i).1.symm.trans ((congrArg p.eval h).trans (hMulMemAdjoin j).1)
    · exact_mod_cast (hMulMemAdjoin i).2.symm.trans ((congrArg q.eval h).trans (hMulMemAdjoin j).2)
  have hSubNeSubNeZero : s i₁ - s i₀ ≠ 0 := sub_ne_zero.2 (hsinj.ne (by simp [i₀, i₁, Fin.ext_iff]))
  set tr : ℚ[X] := C (s i₁ - s i₀) * X + C (s i₀) with htrImpl
  have hNatDegreeEqNatDegreeLinear : tr.natDegree = 1 := natDegree_linear hSubNeSubNeZero
  set pr := p.comp tr with hpr
  set matrixInProof_4 := q.comp tr with hqr
  have hNatDegreeIdentity_31 : pr.natDegree = p.natDegree := by rw [hpr, natDegree_comp, hNatDegreeEqNatDegreeLinear, mul_one]
  have hMatrixEqNatDegree : matrixInProof_4.natDegree = q.natDegree := by rw [hqr, natDegree_comp, hNatDegreeEqNatDegreeLinear, mul_one]
  set τ : (Fin 2 → ℤ) → ℚ := fun z => (aevalIff_4 A B z - s i₀) / (s i₁ - s i₀) with hτ
  have hEvalEqMatrix_2 : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ matrixInProof_4.eval (τ z) = z 1 := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have h := evalIdentity_6 hdata (hzeroImpl z hz'.1) hz'.2
    have htzImpl : tr.eval (τ z) = aevalIff_4 A B z := by
      simp only [htrImpl, hτ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    simp only [hpr, hqr, eval_comp, htzImpl]
    exact h
  have inlInProof_57 : τ (w i₀) = 0 := by simp [hτ, s]
  have hτ1 : τ (w i₁) = 1 := by simp only [hτ]; exact div_self hSubNeSubNeZero
  obtain ⟨F, fractionRingMvPolynomial_13, hHPdeg_4, u, iooCarrier_4, hFinrankIdentity⟩ := aevalConditionLeLog zero hJImpl hpn hqnImpl hN w
    (fun i k => (hZImpl (w i) (Finset.mem_filter.1 (hwTImpl i)).1).1 k) hNatDegreeIdentity_31.le hMatrixEqNatDegree.le (fun i => τ (w i))
    (fun i => (hEvalEqMatrix_2 _ (hwTImpl i)).1) (fun i => (hEvalEqMatrix_2 _ (hwTImpl i)).2) inlInProof_57 hτ1
  set H : ℝ := G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) with hH
  have hH0 : 0 ≤ H := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    positivity
  have hLogHeightEqBy_19 : ∀ j, logHeight₁ (pr.coeff j) ≤ H := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · calc logHeight₁ (pr.coeff j) ≤ logHeight₁ (algebraMap ℚ F (pr.coeff j)) := logHeightBound_53 _
        _ = logHeight₁ (u (Sum.inl ⟨j, by omega⟩)) := by
          rw [inlEqAlgebraMap hPdeg hdata hp0 hpn hqnImpl (by omega) w injectiveInProof_271 hw0 hwB i₀ i₁ u iooCarrier_4]
        _ ≤ H := hFinrankIdentity _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
      exact hH0
  obtain ⟨a, ha, hk⟩ := aNeEval pr (by omega) hH0 hLogHeightEqBy_19
  have h1 : 1 ≤ T₀.card := by omega
  refine cardIdentity_142 (Finset.filter_subset _ _) (by nlinarith) (hNatDegreeIdentity_31.le.trans (by nlinarith))
    (hMatrixEqNatDegree.le.trans (by nlinarith)) τ hEvalEqMatrix_2 ha (fun z hz => ?_)
  obtain ⟨k, hAddLeB, hkbImpl⟩ := hk (τ z) (z 0) (hEvalEqMatrix_2 z hz).1
  rw [hNatDegreeIdentity_31] at hkbImpl
  exact ⟨k, hAddLeB, expBound_196 hH hJImpl (by exact_mod_cast hpn) hPowIdentity_544 hPowIdentity_641 ((hZImpl z (Finset.mem_filter.1 hz).1).1 0) hkbImpl⟩

end Corollaries.IntegralPointsOnCurves
