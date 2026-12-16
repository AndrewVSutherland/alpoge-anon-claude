import P.PureShimuraBounds.PolydiscPointCounting.ValuationSubringInProofMono

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.MvPolynomialCardCondition_2
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n q m N K d R : ℕ} {p : ℕ → Polynomial ℂ} {ι : Type} {e : V a → ℂ} {z : V a} {j l : Fin a} {S : Finset (Fin a)} {C κ : ℝ} {ξ : ℂ}

abbrev U (a : ℕ) := matrixInProof_55 (3 / 4) a
def idealInProof (e : V a → ℂ) (z : V a) (j : Fin a) (ξ : ℂ) : ℂ := e (update z j ξ)
def arithmeticInProof_15 (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := fderiv ℂ e z (Pi.single j 1)
def idealUpdateMembership (N : ℕ) (p : ℕ → Polynomial ℂ) (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := rangeEval_2 N p (idealInProof e z j) (z j)
theorem updateMembership (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : update z j ξ ∈ U a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using x, by simpa [c] using h l]
theorem isOpenMemTarget (x : -(3 / 4) < ξ.im) : ∀ᶠ η in 𝓝 ξ, -(3 / 4) < η.im := (isOpen_lt continuous_const continuous_im).mem_nhds x
theorem analyticAtIdeal (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : AnalyticAt ℂ (idealInProof e z j) ξ :=
  (o _ (updateMembership h j x)).comp (analyticAtUpdate z j ξ)
theorem hasDerivAtIdeal (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : HasDerivAt (idealInProof e z j) (idealInProof (arithmeticInProof_15 j e) z j ξ) ξ :=
  (o _ (updateMembership h j x)).differentiableAt.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update z j ξ)
theorem analyticOnNhdInProof_14 (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (arithmeticInProof_15 j e) (U a) := fun z h =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V a)).analyticAt _).comp (o z h).fderiv
theorem iteratedDerivEqEval (i : ℕ) (o : AnalyticOnNhd ℂ e (U a)) :
    AnalyticOnNhd ℂ ((arithmeticInProof_15 j)^[i] e) (U a) ∧ ∀ z ∈ U a, iteratedDeriv i (idealInProof e z j) (z j) = (arithmeticInProof_15 j)^[i] e z := by
  induction i generalizing e with
  | zero => exact ⟨o, fun z _ => by simp [idealInProof]⟩
  | succ i h =>
    refine ⟨(h (analyticOnNhdInProof_14 o)).1, fun z c => ?_⟩
    rw [iteratedDeriv_succ', iterate_succ_apply, ← (h (analyticOnNhdInProof_14 o)).2 z c]
    exact EventuallyEq.iteratedDeriv_eq i ((isOpenMemTarget (c j)).mono fun η x => (hasDerivAtIdeal o c j x).deriv)
theorem rangeIdentity_311 (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) : idealUpdateMembership N p j e z = ∑ i ∈ range N, (p i).eval (z j) * (arithmeticInProof_15 j)^[i] e z := by
  unfold idealUpdateMembership rangeEval_2; exact sum_congr rfl fun i _ => by rw [(iteratedDerivEqEval i o).2 z h]
theorem analyticOnNhdInProof_16 (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (idealUpdateMembership N p j e) (U a) :=
  AnalyticOnNhd.congr isOpenMatrix_2 (fun z h => Finset.analyticAt_fun_sum _ fun i _ =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z).aeval_polynomial (p i)).mul ((iteratedDerivEqEval i o).1 z h)) fun z h => (rangeIdentity_311 o h).symm
theorem rangeEvalIdentity_2 (s : Finset ι) (c : ι → ℂ) {g : ℂ → ℂ} {h : ι → ℂ → ℂ} (o : ∀ t ∈ s, AnalyticAt ℂ (h t) ξ)
    (u : ∀ᶠ η in 𝓝 ξ, g η = ∑ t ∈ s, c t * h t η) : rangeEval_2 N p g ξ = ∑ t ∈ s, c t * rangeEval_2 N p (h t) ξ := by
  simp only [rangeEval_2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EventuallyEq.iteratedDeriv_eq i u, iteratedDeriv_fun_sum fun t x => (analyticAt_const.fun_mul (o t x)).contDiffAt, mul_sum]
  exact sum_congr rfl fun t _ => by rw [iteratedDeriv_const_mul_field]; ring
theorem rangeEvalIdentity {g h : ℂ → ℂ} (o : AnalyticAt ℂ g ξ) (o' : AnalyticAt ℂ h ξ) : rangeEval_2 N p (g - h) ξ = rangeEval_2 N p g ξ - rangeEval_2 N p h ξ := by
  simp only [rangeEval_2, ← sum_sub_distrib, ← mul_sub, iteratedDeriv_sub o.contDiffAt o'.contDiffAt]
theorem idealEqRangeEval : idealInProof (idealUpdateMembership N p j e) z j = rangeEval_2 N p (idealInProof e z j) := funext fun ξ => by
  unfold idealInProof idealUpdateMembership idealInProof; simp only [update_idem, update_self]
theorem updateEqRangeEval (c : l ≠ j) : idealUpdateMembership N p l e (update z j ξ) = rangeEval_2 N p (idealInProof e (update z j ξ) l) (z l) := by rw [idealUpdateMembership, update_of_ne c]

theorem fwdDiffInProof (g : ℂ → ℂ) (ξ : ℂ) : (fwdDiff 1)^[3] g ξ = ∑ k : Fin 4, (![-1, 3, -3, 1] : Fin 4 → ℂ) k * g (ξ + (k : ℕ)) := by
  simp [fwdDiff, Fin.sum_univ_four, add_assoc]; ring_nf
def TrdegOverCondition (S : Finset (Fin a)) : Set (V a) :=
  {z | ∀ l, (-(1 / 2) < (z l).im ∧ |(z l).re| ≤ 5) ∧ (l ∈ S → -(1 / 4) < (z l).im ∧ |(z l).re| < 1)}
def wt (K : ℕ) (S : Finset (Fin a)) (z : V a) : ℝ := Real.exp (2 * π * K * ∑ l ∈ Sᶜ, (z l).im)
theorem zMembership_14 (h : z ∈ TrdegOverCondition S) : z ∈ U a := fun l => lt_trans (by norm_num) (h l).1.1
theorem updateMembership_3 {S' : Finset (Fin a)} (h : z ∈ TrdegOverCondition S) (u : S' ⊆ S) (x : -(1 / 2) < ξ.im) (y : |ξ.re| ≤ 5) (w : j ∈ S' → -(1 / 4) < ξ.im ∧ |ξ.re| < 1) :
    update z j ξ ∈ TrdegOverCondition S' := fun l => by
  by_cases c : l = j
  · subst c; rw [update_self]; exact ⟨⟨x, y⟩, w⟩
  · rw [update_of_ne c]; exact ⟨(h l).1, fun t => (h l).2 (u t)⟩
theorem updateEqInsert (c : l ∉ S) : wt K S (update z l ξ) = wt K (insert l S) z * Real.exp (2 * π * K * ξ.im) := by
  rw [wt, wt, ← Real.exp_add, ← mul_add, compl_insert, ← sum_erase_add _ _ (mem_compl.2 c), update_self]
  congr 3
  exact sum_congr rfl fun t x => by rw [update_of_ne (ne_of_mem_erase x)]
structure IsAlgebraicInlIdentityCondition (K : ℕ) (S : Finset (Fin a)) (C : ℝ) (e : V a → ℂ) : Prop where
  analyticAtGtPolynomial : AnalyticOnNhd ℂ e (U a)
  aevalDistinct : ∀ j ∉ S, ∀ z ∈ U a, ∀ ξ : ℂ, -(3 / 4) < ξ.im → (fwdDiff 1)^[3] (idealInProof e z j) ξ = 0
  valuationLePow : ∀ z ∈ TrdegOverCondition S, ‖e z‖ ≤ C * wt K S z
  evalBoundInProof : ∀ j ∈ S, ∀ z ∈ TrdegOverCondition S, ∀ ξ : ℂ, (z j).im ≤ ξ.im → |ξ.re| < 1 →
    ‖e (update z j ξ) - e z‖ ≤ C * wt K S z * Real.exp (-π * (z j).im) * ‖ξ - z j‖
theorem IsAlgebraicInlIdentityCondition.congr (h : IsAlgebraicInlIdentityCondition K S C e) {e' : V a → ℂ} (u : ∀ z ∈ U a, e z = e' z) : IsAlgebraicInlIdentityCondition K S C e' where
  analyticAtGtPolynomial := h.analyticAtGtPolynomial.congr isOpenMatrix_2 u
  aevalDistinct j x z c ξ y := by
    rw [← h.aevalDistinct j x z c ξ y, fwdDiffInProof, fwdDiffInProof]
    exact sum_congr rfl fun k _ => by rw [idealInProof, idealInProof, u _ (updateMembership c j (by simpa using y))]
  valuationLePow z c := u z (zMembership_14 c) ▸ h.valuationLePow z c
  evalBoundInProof j x z c ξ y w := by rw [← u z (zMembership_14 c), ← u _ (updateMembership (zMembership_14 c) j ((zMembership_14 c j).trans_le y))]; exact h.evalBoundInProof j x z c ξ y w
def One (K N : ℕ) (p : ℕ → Polynomial ℂ) (κ : ℝ) : Prop := ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
  (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[3] g z = 0) →
  (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ 5 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
  ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖rangeEval_2 N p g z‖ ≤ κ * B ∧ ‖deriv (rangeEval_2 N p g) z‖ ≤ κ * B * Real.exp (-π * z.im)
theorem ltTransPolynomialIdentityLt (x : -(1 / 2) < ξ.im) : -(3 / 4) < ξ.im := lt_trans (by norm_num) x
theorem IsAlgebraicInlIdentityCondition.polynomialIdentity_2 (o : One K N p κ) (h : IsAlgebraicInlIdentityCondition K S C e) (c : l ∉ S) : IsAlgebraicInlIdentityCondition K (insert l S) (κ * C) (idealUpdateMembership N p l e) := by
  have key : ∀ z ∈ TrdegOverCondition (insert l S), _ := fun z x => o (idealInProof e z l) (C * wt K (insert l S) z) (fun _ y => analyticAtIdeal h.analyticAtGtPolynomial (zMembership_14 x) l (ltTransPolynomialIdentityLt y))
    (fun _ y => h.aevalDistinct l c z (zMembership_14 x) _ (ltTransPolynomialIdentityLt y)) fun ξ y w => by
      rw [mul_assoc, ← updateEqInsert c]; exact h.valuationLePow _ (updateMembership_3 x (subset_insert _ _) y w fun t => (c t).elim)
  have hMemInsertSelfIdentity_3 : ∀ z ∈ TrdegOverCondition (insert l S), _ := fun z x => (x l).2 (mem_insert_self l S)
  refine ⟨analyticOnNhdInProof_16 h.analyticAtGtPolynomial, fun j x z u ξ y => ?_, fun z x => by rw [mul_assoc]; exact (key z x _ (hMemInsertSelfIdentity_3 z x).1 (hMemInsertSelfIdentity_3 z x).2).1, fun j x z u ξ y w => ?_⟩
  · have n : l ≠ j := fun t => x (t ▸ mem_insert_self _ _)
    rw [fwdDiffInProof]
    simp only [idealInProof, updateEqRangeEval n]
    rw [← rangeEvalIdentity_2 (g := fun _ => 0) univ _ (fun k _ => analyticAtIdeal h.analyticAtGtPolynomial (updateMembership u j (by simpa using y)) l (u l)) ((isOpenMemTarget (u l)).mono fun η t => by
      rw [← h.aevalDistinct j (fun t => x (mem_insert_of_mem t)) _ (updateMembership u l t) ξ y, fwdDiffInProof]
      exact sum_congr rfl fun k _ => by rw [idealInProof, idealInProof, update_comm n])]
    simpa using rangeEvalIdentity_2 (N := N) (p := p) (g := fun _ => 0) (ξ := z l) (∅ : Finset Unit) 0 (h := 0) (by simp) (by simp)
  by_cases n : l = j
  · subst n
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := idealInProof (idealUpdateMembership N p l e) z l) (C := κ * (C * wt K (insert l S) z) * Real.exp (-π * (z l).im))
      (s := {η : ℂ | (z l).im ≤ η.im} ∩ ({η : ℂ | -1 < η.re} ∩ {η : ℂ | η.re < 1})) (x := z l) (y := ξ)
      (fun η t => (analyticAtIdeal (analyticOnNhdInProof_16 h.analyticAtGtPolynomial) (zMembership_14 u) l ((zMembership_14 u l).trans_le t.1)).differentiableAt) (fun η t => by
        obtain ⟨k1Impl, k2Impl⟩ := key z u η ((hMemInsertSelfIdentity_3 z u).1.trans_le t.1) (abs_lt.2 t.2)
        rw [idealEqRangeEval]
        exact k2Impl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show (z l).im ≤ η.im from t.1]))
          ((norm_nonneg _).trans k1Impl)))
      ((convex_halfSpace_im_ge _).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))) ⟨le_refl (z l).im, abs_lt.1 (hMemInsertSelfIdentity_3 z u).2⟩ ⟨y, abs_lt.1 w⟩
    simpa only [idealInProof, update_eq_self, mul_assoc] using this
  have maxNonnegative : j ∈ S := (mem_insert.1 x).resolve_left (Ne.symm n)
  have v := updateMembership (zMembership_14 u) j ((zMembership_14 u j).trans_le y)
  rw [updateEqRangeEval n, idealUpdateMembership, ← rangeEvalIdentity (analyticAtIdeal h.analyticAtGtPolynomial v l (zMembership_14 u l)) (analyticAtIdeal h.analyticAtGtPolynomial (zMembership_14 u) l (zMembership_14 u l))]
  refine (o _ (C * wt K (insert l S) z * Real.exp (-π * (z j).im) * ‖ξ - z j‖) (fun _ t => (analyticAtIdeal h.analyticAtGtPolynomial v l (ltTransPolynomialIdentityLt t)).sub (analyticAtIdeal h.analyticAtGtPolynomial (zMembership_14 u) l (ltTransPolynomialIdentityLt t)))
    (fun η t => ?_) (fun η t r => ?_) _ (hMemInsertSelfIdentity_3 z u).1 (hMemInsertSelfIdentity_3 z u).2).1.trans_eq (by ring)
  · have a1 := h.aevalDistinct l c _ v η (ltTransPolynomialIdentityLt t)
    have a2 := h.aevalDistinct l c _ (zMembership_14 u) η (ltTransPolynomialIdentityLt t)
    rw [fwdDiffInProof] at a1 a2 ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, a1, a2, sub_zero]
  · have := h.evalBoundInProof j maxNonnegative _ (updateMembership_3 u (subset_insert _ _) t r (j := l) fun t => (c t).elim) ξ (by rwa [update_of_ne (Ne.symm n)]) w
    rw [update_of_ne (Ne.symm n), updateEqInsert c, update_comm n] at this
    exact this.trans_eq (by ring)
theorem IsAlgebraicInlIdentityCondition.fin (h : IsAlgebraicInlIdentityCondition K univ C e) (x : z ∈ submoduleInProof_39 a) : ‖e z‖ ≤ C ∧ ∀ j, ‖arithmeticInProof_15 j e z‖ ≤ C * Real.exp (-π * (z j).im) := by
  have u : z ∈ TrdegOverCondition univ := fun l => ⟨⟨lt_trans (by norm_num) (x l).2, (x l).1.le.trans (by norm_num)⟩, fun _ => (x l).symm⟩
  have w : wt K univ z = 1 := by simp [wt]
  have b : ‖e z‖ ≤ C := by simpa [w] using h.valuationLePow z u
  refine ⟨b, fun j => ?_⟩
  have d : HasDerivAt (fun ξ => idealInProof e z j (z j + ξ)) (arithmeticInProof_15 j e z) ((0 : ℝ) : ℂ) := by
    have := hasDerivAtIdeal h.analyticAtGtPolynomial (zMembership_14 u) j (zMembership_14 u j)
    rw [idealInProof, update_eq_self] at this
    exact HasDerivAt.comp_const_add _ _ (by rwa [ofReal_zero, add_zero])
  refine d.comp_ofReal.le_of_lip' (mul_nonneg ((norm_nonneg _).trans b) (Real.exp_pos _).le) ?_
  have : ∀ᶠ t : ℝ in 𝓝 0, |(z j).re + t| < 1 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using (x j).1)
  filter_upwards [this] with t r
  simpa [idealInProof, w] using h.evalBoundInProof j (mem_univ j) z u (z j + t) (by simp) (by simpa using r)

variable {f : V a → V m} {G : V a → matrixDim n q} {v : Fin n → V a → ℂ}
def GeneralPositionImpl (f : V a → V m) (G : V a → matrixDim n q) (d : ℕ) (v : Fin n → V a → ℂ) : Prop :=
  ∃ A : Fin q → V a → ℂ, (∀ t, valuationSubringInProof d (U a) f (A t)) ∧ ∀ i, ∀ z ∈ U a, v i z = ∑ t, G z i t * A t z
variable (g : ∀ i k, AnalyticOnNhd ℂ (G · i k) (U a)) (oneLtValuation : PrimrecPredEncCondition R (U a) f) (subIsSymm : EvenAevalIdentityValuationData R f G)
include g oneLtValuation
theorem GeneralPositionImpl.analyticAtGtPolynomial (h : GeneralPositionImpl f G d v) (i : Fin n) : AnalyticOnNhd ℂ (v i) (U a) := h.elim fun _ h =>
  AnalyticOnNhd.congr isOpenMatrix_2 (fun z c => Finset.analyticAt_fun_sum _ fun t _ => (g i t z c).mul ((h.1 t).analyticAtGtPolynomial isOpenMatrix_2 oneLtValuation.1 z c)) fun z c => (h.2 i z c).symm
include subIsSymm
theorem GeneralPositionImpl.disjointCen (h : GeneralPositionImpl f G d v) : GeneralPositionImpl f G (d + R) fun i => arithmeticInProof_15 j (v i) := by
  obtain ⟨A, s, u⟩ := h
  obtain ⟨Ω, o, w⟩ := subIsSymm j
  refine ⟨_, fun t => (valuationSubringInProof.mprInProof univ fun k _ => (s k).mul (o t k)).add ((s t).aevalEqPolynomial isOpenMatrix_2 oneLtValuation j), fun i z c => ?_⟩
  show fderiv ℂ (v i) z (Pi.single j 1) = _
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (isOpenMatrix_2.mem_nhds c) (u i)), (HasFDerivAt.fun_sum fun t _ =>
    (g i t z c).differentiableAt.hasFDerivAt.fun_mul ((s t).analyticAtGtPolynomial isOpenMatrix_2 oneLtValuation.1 z c).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w z c, Matrix.mul_apply,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem GeneralPositionImpl.generalPositionGt (h : GeneralPositionImpl f G d v) (dp : ∀ i, (p i).natDegree ≤ 3) (mulMemAdjoin : valuationSubringInProof R (U a) f (· j)) : GeneralPositionImpl f G (d + (N + 3) * R) fun i => idealUpdateMembership N p j (v i) := by
  have : ∀ k, GeneralPositionImpl f G (d + k * R) fun i => (arithmeticInProof_15 j)^[k] (v i) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k u => simpa only [iterate_succ_apply', add_mul, one_mul, add_assoc] using u.disjointCen g oneLtValuation subIsSymm (j := j)
  choose A s u using this
  refine ⟨_, fun t => valuationSubringInProof.mprInProof (range N) fun k x => ((mulMemAdjoin.starRingEndEqPadicAlgCl (dp k)).mul (s k t)).mono (by nlinarith [mem_range.1 x]), fun i z c => ?_⟩
  simp only [rangeIdentity_311 (h.analyticAtGtPolynomial g oneLtValuation i) c, u _ i z c, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem rangeEqIdeal (o : One K N p κ) (dp : ∀ i, (p i).natDegree ≤ 3) (evalIdentity_4 : ∀ u : Polynomial ℂ, u.natDegree < 3 → ∀ ξ, rangeEval_2 N p u.eval ξ = u.eval 0)
    (mulMemAdjoin : ∀ j, valuationSubringInProof R (U a) f (· j)) (h : GeneralPositionImpl f G d v) {θ : Fin n → V a → ℂ} (t : ∀ i z j, ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ idealInProof (θ i) z j = u.eval)
    (b : ∀ i, IsAlgebraicInlIdentityCondition K ∅ C fun z => v i z - θ i z) (S : Finset (Fin a)) :
    ∃ v, GeneralPositionImpl f G (d + S.card * ((N + 3) * R)) v ∧ ∀ i, IsAlgebraicInlIdentityCondition K S (κ ^ S.card * C) fun z => v i z - θ i (S.piecewise 0 z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using h, by simpa using b⟩
  | insert l S c u =>
    obtain ⟨v, h, b⟩ := u
    rw [card_insert_of_notMem c, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    refine ⟨_, h.generalPositionGt g oneLtValuation subIsSymm dp (mulMemAdjoin l), fun i => ((b i).polynomialIdentity_2 o c).congr fun z x => ?_⟩
    obtain ⟨u, u1, primrecGtUnpair⟩ := t i (S.piecewise 0 z) l
    have : idealInProof (fun z => v i z - θ i (S.piecewise 0 z)) z l = idealInProof (v i) z l - u.eval := funext fun ξ => by
      rw [← primrecGtUnpair]; simp only [idealInProof, Pi.sub_apply, update_piecewise_of_notMem _ _ _ c]
    rw [idealUpdateMembership, this, rangeEvalIdentity (h := u.eval) (analyticAtIdeal (h.analyticAtGtPolynomial g oneLtValuation i) x l (x l)) (analyticAt_id.aeval_polynomial u), evalIdentity_4 u u1, piecewise_insert, ← congrFun primrecGtUnpair 0]
    rfl

end PureShimuraBounds.PolydiscPointCounting.MvPolynomialCardCondition_2
