module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues
namespace ExistsIntGtTendstoAtBotOfLeadingTheory
open MvPolynomial
open scoped Polynomial

theorem evalEqMul_5 (p : ℚ[X]) : ∃ L : ℤ, 0 < L ∧ ∀ x y : ℤ, ∃ k : ℤ,
    (L : ℚ) * (p.eval (x : ℚ) - p.eval (y : ℚ)) = ((x : ℚ) - y) * k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L₁, h₁, hp⟩ := hp
    obtain ⟨L₂, h₂, hq⟩ := hq
    refine ⟨L₁ * L₂, mul_pos h₁ h₂, fun x y => ?_⟩
    obtain ⟨k₁, hk₁⟩ := hp x y
    obtain ⟨k₂, hk₂⟩ := hq x y
    refine ⟨L₂ * k₁ + L₁ * k₂, ?_⟩
    simp only [Polynomial.eval_add]
    push_cast
    linear_combination (L₂ : ℚ) * hk₁ + (L₁ : ℚ) * hk₂
  | monomial n r =>
    refine ⟨r.den, by exact_mod_cast r.den_pos, fun x y => ?_⟩
    obtain ⟨j, hj⟩ := sub_dvd_pow_sub_pow x y n
    refine ⟨r.num * j, ?_⟩
    have hj' : (x : ℚ) ^ n - (y : ℚ) ^ n = ((x : ℚ) - y) * j := by exact_mod_cast hj
    have hr : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num r
    simp only [Polynomial.eval_monomial]
    push_cast
    linear_combination (r.num : ℚ) * hj' + ((x : ℚ) ^ n - (y : ℚ) ^ n) * hr

theorem evalPosInProof_2 {a : ℚ[X]} (ha : a ≠ 0) :
    ∃ R : ℚ, ∀ x y : ℚ, R ≤ x → R ≤ y → 0 < a.eval x * a.eval y := by
  rcases le_or_gt a.degree 0 with hd | hd
  · have hC := Polynomial.eq_C_of_degree_le_zero hd
    have hr : a.coeff 0 ≠ 0 := by
      intro h
      exact ha (by rw [hC, h, map_zero])
    refine ⟨0, fun x y _ _ => ?_⟩
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]
    exact mul_self_pos.2 hr
  · rcases le_or_gt 0 a.leadingCoeff with hl | hl
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atTop_of_leadingCoeff_nonneg hd hl).eventually_gt_atTop 0)
      exact ⟨R, fun x y hx hy => mul_pos (hR x hx) (hR y hy)⟩
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atBot_of_leadingCoeff_nonpos hd hl.le).eventually_lt_atBot 0)
      exact ⟨R, fun x y hx hy => mul_pos_of_neg_of_neg (hR x hx) (hR y hy)⟩

theorem cNeAlgebraMap {r : ℚ} (hr : r ≠ 0) : ∃ D m : ℤ, 0 < D ∧ (D : ℚ) = r * m := by
  have hn : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have hq : r * r.den = r.num := Rat.mul_den_eq_num r
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-r.num, -(r.den : ℤ), by omega, ?_⟩
    push_cast
    linear_combination hq
  · exact ⟨r.num, r.den, h, by push_cast; linear_combination -hq⟩

theorem addLtB_2 {κ : ℚ} (hκ : κ ≠ 0) (e b : ℚ) : ∃ T : ℤ, κ * T + e < b := by
  obtain ⟨n, hn⟩ := exists_int_gt ((|e| + |b|) / |κ|)
  have hk : 0 < |κ| := abs_pos.2 hκ
  have hn' : |e| + |b| < n * |κ| := (div_lt_iff₀ hk).1 hn
  have he := le_abs_self e
  have hb := neg_abs_le b
  rcases lt_or_gt_of_ne hκ with h | h
  · rw [abs_of_neg h] at hn'
    exact ⟨n, by linarith⟩
  · rw [abs_of_pos h] at hn'
    exact ⟨-n, by push_cast; linarith⟩

theorem mulPos_15 {M : ℤ} (hM : 0 < M) (q : ℚ) : ∃ n : ℤ, 0 < n ∧ q < (M : ℚ) * n := by
  obtain ⟨n, hn⟩ := exists_int_gt |q|
  have h0 : (0 : ℚ) < n := lt_of_le_of_lt (abs_nonneg q) hn
  have h1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  refine ⟨n, by exact_mod_cast h0, ?_⟩
  nlinarith [le_abs_self q]


theorem evalDistinct_35 (a g : ℚ[X]) {M : ℤ} (hM : 0 < M) (c₀ : ℚ) (P : ℚ → ℚ → Prop)
    (hP : ∀ c, c₀ < c → ∃ t₀, ∀ t, t₀ < t → P t c) :
    ∃ T X T' X' : ℤ, (T, X) ≠ (T', X') ∧ P ((M : ℚ) * T) ((M : ℚ) * X) ∧
      P ((M : ℚ) * T') ((M : ℚ) * X') ∧
      (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) =
        (M : ℚ) * T' * a.eval ((M : ℚ) * X') + g.eval ((M : ℚ) * X') := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  by_cases ha : a = 0
  · obtain ⟨X, -, hX⟩ := mulPos_15 hM c₀
    obtain ⟨t₀, ht⟩ := hP _ hX
    obtain ⟨T, -, hT⟩ := mulPos_15 hM t₀
    refine ⟨T, X, T + 1, X, by simp, ht _ hT, ht _ (by push_cast; nlinarith), by simp [ha]⟩
  obtain ⟨R, hR⟩ := evalPosInProof_2 ha
  obtain ⟨submoduleInProof_19, lamInProof_78, hda⟩ := evalEqMul_5 a
  obtain ⟨submoduleInProof_23, hAddLeL, torsionPoints⟩ := evalEqMul_5 g
  obtain ⟨X, -, hX⟩ := mulPos_15 hM (max c₀ R)
  have hXc : c₀ < (M : ℚ) * X := lt_of_le_of_lt (le_max_left _ _) hX
  have hXR : R ≤ (M : ℚ) * X := (le_max_right _ _).trans hX.le
  have hac : a.eval ((M : ℚ) * X) ≠ 0 := (mul_self_pos.1 (hR _ _ hXR hXR))
  obtain ⟨D₀, m, hFactorialIdentity, hMaxBound_2⟩ := cNeAlgebraMap hac
  set X' : ℤ := X + submoduleInProof_19 * submoduleInProof_23 * D₀ with hX'
  have hpos : 0 < submoduleInProof_19 * submoduleInProof_23 * D₀ := by positivity
  have hSubmoduleIdentity_95 : (0 : ℚ) < (submoduleInProof_19 : ℚ) * submoduleInProof_23 * D₀ := by exact_mod_cast hpos
  have ecInProof_2 : (M : ℚ) * X ≤ (M : ℚ) * X' := by
    rw [hX']; push_cast; nlinarith
  obtain ⟨k, hk⟩ := hda (M * X') (M * X)
  obtain ⟨k', hk'⟩ := torsionPoints (M * X') (M * X)
  push_cast [hX'] at hk hk'
  have hSubmoduleNeNe : (submoduleInProof_19 : ℚ) ≠ 0 := by exact_mod_cast lamInProof_78.ne'
  have hSubmoduleNeNe_2 : (submoduleInProof_23 : ℚ) ≠ 0 := by exact_mod_cast hAddLeL.ne'
  set ρ : ℤ := 1 + M * submoduleInProof_23 * m * k with hρ
  have ha' : a.eval ((M : ℚ) * X') = a.eval ((M : ℚ) * X) * ρ := by
    apply mul_left_cancel₀ hSubmoduleNeNe
    rw [hρ, hX']; push_cast
    linear_combination hk + ((M : ℚ) * submoduleInProof_19 * submoduleInProof_23 * k) * hMaxBound_2
  have hg' : g.eval ((M : ℚ) * X') =
      g.eval ((M : ℚ) * X) + M * submoduleInProof_19 * a.eval ((M : ℚ) * X) * m * k' := by
    apply mul_left_cancel₀ hSubmoduleNeNe_2
    rw [hX']; push_cast
    linear_combination hk' + ((M : ℚ) * submoduleInProof_19 * submoduleInProof_23 * k') * hMaxBound_2
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := by
    have h := hR _ _ hXR (hXR.trans ecInProof_2)
    rw [ha'] at h
    have h2 : (0 : ℚ) < (ρ : ℚ) := by
      by_contra hle
      have hle' := not_lt.1 hle
      nlinarith [mul_self_pos.2 hac]
    exact_mod_cast h2
  obtain ⟨t₀, ht⟩ := hP _ hXc
  obtain ⟨t₀', ht'⟩ := hP _ (lt_of_lt_of_le hXc ecInProof_2)
  obtain ⟨n₁, hn₁, h₁⟩ := mulPos_15 hM t₀'
  obtain ⟨n₂, hn₂, h₂⟩ := mulPos_15 hM t₀
  set s : ℤ := submoduleInProof_19 * m * k' with hs
  set T' : ℤ := n₁ + n₂ + |s| with hT'
  have hAbsNonnegIdentity_15 : n₁ ≤ T' := by have := abs_nonneg s; omega
  have hTn : n₂ ≤ T' * ρ + s := by
    have h1 : T' ≤ T' * ρ := by nlinarith [abs_nonneg s]
    have h2 := neg_abs_le s
    omega
  refine ⟨T' * ρ + s, X, T', X', ?_, ht _ ?_, ht' _ ?_, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  · have : (n₂ : ℚ) ≤ ((T' * ρ + s : ℤ) : ℚ) := by exact_mod_cast hTn
    nlinarith
  · have : (n₁ : ℚ) ≤ (T' : ℚ) := by exact_mod_cast hAbsNonnegIdentity_15
    nlinarith
  · rw [ha', hg', hs]
    push_cast
    ring

theorem mvPolynomialEqEval_8 (x : Fin 2 → ℚ) (i : Fin 2) (p : ℚ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (X i : BinaryPolynomial) p) = p.eval (x i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp [Polynomial.aeval_monomial]

theorem evalIdentity_388 {F : BinaryPolynomial} (hF : F.degreeOf 0 ≤ 1) :
    ∃ a g : ℚ[X], ∀ t c : ℚ, ev F (t, c) = t * a.eval c + g.eval c := by
  classical
  refine ⟨∑ m ∈ F.support.filter (fun m => m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    ∑ m ∈ F.support.filter (fun m => ¬ m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    fun t c => ?_⟩
  simp only [ev, MvPolynomial.eval_eq', Fin.prod_univ_two, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not F.support (fun m => m 0 = 1)]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.1 hm).2]
    simp
    ring
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h1 := MvPolynomial.monomial_le_degreeOf 0 (Finset.mem_filter.1 hm).1
    have h2 := (Finset.mem_filter.1 hm).2
    have h3 : m 0 = 0 := by omega
    rw [h3]
    simp

theorem iffLinearIndependentSubmodule (hT : MatrixCondition_5) {σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial} (h0 : finsuppEqAdd σ 0 = 0) (f : BinaryPolynomial) :
    ∃ M : ℤ, 0 < M ∧ ∃ W : ℤ → ℤ → ℤ × ℤ,
      (∀ T X T' X', W T X = W T' X' → T = T' ∧ X = X') ∧ ∀ T X : ℤ,
      finsuppEqAdd σ ((M : ℚ) * T, (M : ℚ) * X) = (((W T X).1 : ℚ), ((W T X).2 : ℚ)) ∧
      val f (W T X) = ev (σ f) ((M : ℚ) * T, (M : ℚ) * X) := by
  obtain ⟨logHeightLeFinrank, hbij, submoduleSpanInProof_52, -⟩ := hT σ f ∅ h0
  obtain ⟨M, hM, hM'⟩ := submoduleSpanInProof_52 1 one_pos
  have hw : ∀ T X : ℤ, ∃ w : ℤ × ℤ,
      finsuppEqAdd σ ((M : ℚ) * T, (M : ℚ) * X) = ((w.1 : ℚ), (w.2 : ℚ)) := by
    intro T X
    obtain ⟨w, -, -, hw⟩ := hM' (M * T, M * X) (dvd_mul_right _ _) (dvd_mul_right _ _)
    push_cast at hw
    exact ⟨w, hw⟩
  choose W hW using hw
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨M, hM, W, fun T X T' X' h => ?_, fun T X => ⟨hW T X, ?_⟩⟩
  · have h2 := hbij.1 ((hW T X).trans
      ((congrArg (fun w : ℤ × ℤ => ((w.1 : ℚ), (w.2 : ℚ))) h).trans (hW T' X').symm))
    simp only [Prod.mk.injEq, mul_right_inj' hMq, Int.cast_inj] at h2
    exact h2
  · rw [logHeightLeFinrank, hW]
    rfl

theorem evalIdentityEvalDistinct (hT : MatrixCondition_5) : BinaryPolynomialInjOnCondition := by
  rintro f S ⟨σ, c₀, h0, hdegImpl, hS⟩ hinj
  obtain ⟨M, hM, W, coeffReverse, hW⟩ := iffLinearIndependentSubmodule hT h0 f
  obtain ⟨a, g, hagImpl⟩ := evalIdentity_388 hdegImpl
  obtain ⟨T, X, T', X', hNeInProof, h1, h2, heq⟩ :=
    evalDistinct_35 a g hM c₀ (fun t c => finsuppEqAdd σ (t, c) ∈ S) hS
  apply hNeInProof
  have h := coeffReverse _ _ _ _ (hinj (x₁ := W T X) (x₂ := W T' X') (by
      change _ ∈ S
      rw [← (hW T X).1]
      exact h1) (by
      change _ ∈ S
      rw [← (hW T' X').1]
      exact h2) (by
      rw [(hW T X).2, (hW T' X').2, hagImpl, hagImpl]
      exact heq))
  rw [h.1, h.2]

theorem evalIdentityEval (hT : MatrixCondition_5) : BinaryPolynomialBddBelowCondition := by
  rintro f S ⟨σ, c₀, h0, hdegImpl, -⟩ ⟨b, hb⟩
  obtain ⟨M, hM, W, -, hW⟩ := iffLinearIndependentSubmodule hT h0 f
  obtain ⟨a, g, hagImpl⟩ := evalIdentity_388 hdegImpl
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hbnd : ∀ T X : ℤ, b ≤ (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) := by
    intro T X
    rw [← hagImpl, ← (hW T X).2]
    exact hb ⟨_, rfl⟩
  have ha : a = 0 := by
    by_contra ha
    have hX : ∃ X : ℤ, a.eval ((M : ℚ) * X) ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply ha
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (f := fun X : ℤ => (M : ℚ) * X) ?_ h
      intro X Y hXY
      simpa [hMq.ne'] using hXY
    obtain ⟨X, hX⟩ := hX
    obtain ⟨T, hT'⟩ := addLtB_2 (mul_ne_zero hMq.ne' hX) (g.eval ((M : ℚ) * X)) b
    have := hbnd T X
    linarith
  have hMem_33 : σ f = Polynomial.aeval (X 1 : BinaryPolynomial) g := by
    apply MvPolynomial.funext
    intro x
    have hx : (![x 0, x 1] : Fin 2 → ℚ) = x := by
      ext i
      fin_cases i <;> rfl
    rw [mvPolynomialEqEval_8]
    have := hagImpl (x 0) (x 1)
    simp only [ev, hx, ha, Polynomial.eval_zero, mul_zero, zero_add] at this
    exact this
  have hf : f = Polynomial.aeval (σ.symm (X 1)) g := by
    rw [Polynomial.aeval_algHom_apply, ← hMem_33, AlgEquiv.symm_apply_apply]
  rcases le_or_gt 2 g.natDegree with hd | hd
  · exact Or.inl ⟨g, σ.symm (X 1), hd, hf⟩
  have hg := Polynomial.eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hd)
  have h1 : g.coeff 1 = 0 := by
    by_contra h1
    obtain ⟨X, hX⟩ := addLtB_2 (mul_ne_zero h1 hMq.ne') (g.coeff 0) b
    have := hbnd 0 X
    rw [hg] at this
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at this
    linarith
  rw [h1, map_zero, zero_mul, zero_add] at hg
  refine Or.inr ⟨0, 0, -1, 0, g.coeff 0, fun h => ?_, ?_⟩
  · have := h.nonneg
    norm_num at this
  · rw [hf, hg, Polynomial.aeval_C]
    simp [MvPolynomial.algebraMap_eq]

theorem evalInProof_26 (hT : MatrixCondition_5) : BinaryPolynomialInjectiveCondition := by
  rintro f ⟨σ, c, b, g, h0, hσ⟩ hinj
  obtain ⟨M, hM, W, coeffReverse, hW⟩ := iffLinearIndependentSubmodule hT h0 f
  have hvalImpl : ∀ T X : ℤ, val f (W T X) =
      c * ((M : ℚ) * X) ^ 2 + b * ((M : ℚ) * X) + g.eval ((M : ℚ) * T) := by
    intro T X
    rw [(hW T X).2, hσ]
    simp [ev, mvPolynomialEqEval_8]
  by_cases hb : b = 0
  · have h := (coeffReverse 0 1 0 (-1) (hinj (by rw [hvalImpl, hvalImpl, hb]; ring))).2
    norm_num at h
  obtain ⟨L, hL, hd⟩ := evalEqMul_5 g
  obtain ⟨D₀, m, hFactorialIdentity, hMaxBound_2⟩ := cNeAlgebraMap (mul_ne_zero two_ne_zero hb)
  obtain ⟨k, hk⟩ := hd (M * (L * D₀)) 0
  have hLamIdentity_4 : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast at hk
  have hg : g.eval ((M : ℚ) * (L * D₀)) = g.eval 0 + 2 * b * M * m * k := by
    apply mul_left_cancel₀ hLamIdentity_4
    linear_combination hk + ((M : ℚ) * L * k) * hMaxBound_2
  have h := (coeffReverse (L * D₀) (-(m * k)) 0 (m * k) (hinj (by
    rw [hvalImpl, hvalImpl]
    push_cast
    rw [hg, mul_zero]
    ring))).1
  have : 0 < L * D₀ := by positivity
  omega

end ExistsIntGtTendstoAtBotOfLeadingTheory

theorem arithmeticDeduction_2 : MatrixConditionCondition_23 := fun hT =>
  ⟨ExistsIntGtTendstoAtBotOfLeadingTheory.evalIdentityEvalDistinct hT, ExistsIntGtTendstoAtBotOfLeadingTheory.evalIdentityEval hT, ExistsIntGtTendstoAtBotOfLeadingTheory.evalInProof_26 hT⟩
end Arithmetic.Deduction.BinaryValues
