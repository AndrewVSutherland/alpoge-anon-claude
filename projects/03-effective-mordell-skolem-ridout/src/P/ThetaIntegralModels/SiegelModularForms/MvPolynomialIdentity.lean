module
public import P.ThetaIntegralModels.SiegelModularForms.NatDegreeEqEval

@[expose] public section

noncomputable section

namespace Arithmetic.MatrixConditionSubmonoidSingleData

private theorem evalEqMvPolynomial_11 {N : Type*} (P : MvPolynomial N ℂ) (b d : N → ℂ) :
    ∃ Q : Polynomial ℂ, ∀ s : ℂ, Q.eval s = MvPolynomial.eval (b + s • d) P := by
  refine ⟨MvPolynomial.aeval (fun i => Polynomial.C (b i) + Polynomial.C (d i) * Polynomial.X) P,
    fun s => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

private theorem mvPolynomialIdentity_427 {N : Type*} (P : MvPolynomial N ℂ) (b d : N → ℂ) {s₀ : ℂ}
    (h : MvPolynomial.eval (b + s₀ • d) P ≠ 0) :
    {s : ℂ | MvPolynomial.eval (b + s • d) P = 0}.Finite := by
  obtain ⟨Q, hQ⟩ := evalEqMvPolynomial_11 P b d
  have hAevalGtElim : Q ≠ 0 := by
    rintro rfl
    exact h (by simpa using (hQ s₀).symm)
  refine (Polynomial.finite_setOfPred_isRoot hAevalGtElim).subset fun s hs => ?_
  simpa [Polynomial.IsRoot.def, hQ] using hs

private theorem updateEqEval {N : Type*} [Fintype N] {δ : MvPolynomial N ℂ}
    {e : (N → ℂ) → ℂ} (he : DifferentiableOn ℂ e {w | MvPolynomial.eval w δ ≠ 0}) {C : ℝ} {K : ℕ}
    (hb : ∀ w, MvPolynomial.eval w δ ≠ 0 → ‖e w‖ ≤ C * (1 + ‖w‖) ^ K) (b u : N → ℂ) {s₀ : ℂ}
    (hs₀ : MvPolynomial.eval (b + s₀ • u) δ ≠ 0) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ K ∧
      ∀ s : ℂ, MvPolynomial.eval (b + s • u) δ ≠ 0 → e (b + s • u) = q.eval s := by
  classical
  obtain ⟨D, hD⟩ := evalEqMvPolynomial_11 δ b u
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hs₀ (by simpa using (hD s₀).symm)
  have hZImpl : ∀ s, s ∉ D.roots.toFinset ↔ MvPolynomial.eval (b + s • u) δ ≠ 0 := by
    intro s
    simp [Polynomial.mem_roots hD0, ← hD]
  have hC : 0 ≤ C := by
    by_contra h
    have h1 := hb _ hs₀
    have h2 : C * (1 + ‖b + s₀ • u‖) ^ K < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    linarith [norm_nonneg (e (b + s₀ • u))]
  have hLogBound_36 : Differentiable ℂ (fun s : ℂ => b + s • u) :=
    (differentiable_const b).add (differentiable_id.smul_const u)
  have hdiff : DifferentiableOn ℂ (fun s => e (b + s • u)) (↑D.roots.toFinset)ᶜ :=
    he.comp hLogBound_36.differentiableOn fun s hs => (hZImpl s).1 hs
  have hbound : ∀ s ∉ D.roots.toFinset,
      ‖e (b + s • u)‖ ≤ C * (1 + ‖b‖ + ‖u‖) ^ K * (1 + ‖s‖) ^ K := by
    intro s hs
    refine (hb _ ((hZImpl s).1 hs)).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    calc 1 + ‖b + s • u‖ ≤ 1 + (‖b‖ + ‖s‖ * ‖u‖) := by
          gcongr
          exact (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ ≤ (1 + ‖b‖ + ‖u‖) * (1 + ‖s‖) := by
          nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg s), norm_nonneg u, norm_nonneg s]
  obtain ⟨q, hq, hqe⟩ := natDegreeEqEval_4 hdiff hbound
  exact ⟨q, hq, fun s hs => hqe s ((hZImpl s).2 hs)⟩

private theorem updateIdentity_33 {N : Type*} [DecidableEq N] (w : N → ℂ) (j : N) (x : ℂ) :
    Function.update w j x = Function.update w j 0 + x • Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem updateIdentity_39 {N : Type*} [DecidableEq N] (b d : N → ℂ) (j : N) (x s : ℂ) :
    Function.update (b + s • d) j x = Function.update b j x + s • Function.update d j 0 := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem mvPolynomialIdentity_350 {N : Type*} [DecidableEq N] (P : MvPolynomial N ℂ) (w : N → ℂ)
    (j : N) (t : ℂ) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (Function.update MvPolynomial.X j (MvPolynomial.C t)) P) =
      MvPolynomial.eval (Function.update w j t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    by_cases h : n = j
    · subst h; simp [hp]
    · simp [hp, h]

private theorem mvPolynomialEqEval_8 {N : Type*} (L : Polynomial ℂ) (w : N → ℂ) (j : N) :
    MvPolynomial.eval w (Polynomial.aeval (MvPolynomial.X j) L) = L.eval (w j) := by
  induction L using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private theorem updateIdentity_36 {N : Type*} [DecidableEq N] {δ : MvPolynomial N ℂ} {e : (N → ℂ) → ℂ}
    {K : ℕ}
    (hl : ∀ (b u : N → ℂ) (s₀ : ℂ), MvPolynomial.eval (b + s₀ • u) δ ≠ 0 → ∃ q : Polynomial ℂ,
      q.natDegree ≤ K ∧ ∀ s : ℂ, MvPolynomial.eval (b + s • u) δ ≠ 0 → e (b + s • u) = q.eval s)
    {t : Fin (K + 1) → ℂ} (ht : Function.Injective t) (j : N) {w : N → ℂ}
    (hw : MvPolynomial.eval w δ ≠ 0)
    (hwt : ∀ m, MvPolynomial.eval (Function.update w j (t m)) δ ≠ 0) :
    e w = ∑ m, e (Function.update w j (t m)) * (Lagrange.basis Finset.univ t m).eval (w j) := by
  obtain ⟨q, hq, hqe⟩ := hl (Function.update w j 0) (Pi.single j 1) (w j)
    (by rwa [← updateIdentity_33, Function.update_eq_self])
  have hMvPolynomialDistinct_11 : ∀ x, MvPolynomial.eval (Function.update w j x) δ ≠ 0 →
      e (Function.update w j x) = q.eval x := fun x hx => by
    rw [updateIdentity_33] at hx ⊢
    exact hqe x hx
  have hdegImpl : q.degree < ((Finset.univ : Finset (Fin (K + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq)
  have key := congrArg (Polynomial.eval (w j)) (Lagrange.eq_interpolate (s := Finset.univ) ht.injOn hdegImpl)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at key
  have hw' := hMvPolynomialDistinct_11 (w j) (by rwa [Function.update_eq_self])
  rw [Function.update_eq_self] at hw'
  rw [hw', key]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hMvPolynomialDistinct_11 (t m) (hwt m)]

private theorem mvPolynomialDistinct_35 {N : Type*} [DecidableEq N] {δ : MvPolynomial N ℂ}
    {e : (N → ℂ) → ℂ} {K : ℕ}
    (hl : ∀ (b u : N → ℂ) (s₀ : ℂ), MvPolynomial.eval (b + s₀ • u) δ ≠ 0 → ∃ q : Polynomial ℂ,
      q.natDegree ≤ K ∧ ∀ s : ℂ, MvPolynomial.eval (b + s • u) δ ≠ 0 → e (b + s • u) = q.eval s)
    (S : Finset N) :
    ∀ c : N → ℂ, (∃ w₀ : N → ℂ, (∀ i ∉ S, w₀ i = c i) ∧ MvPolynomial.eval w₀ δ ≠ 0) →
      ∃ p : MvPolynomial N ℂ, ∀ w : N → ℂ, (∀ i ∉ S, w i = c i) → MvPolynomial.eval w δ ≠ 0 →
        e w = MvPolynomial.eval w p := by
  induction S using Finset.induction_on with
  | empty =>
    intro c _
    refine ⟨MvPolynomial.C (e c), fun w hw _ => ?_⟩
    rw [funext fun i => hw i (Finset.notMem_empty i), MvPolynomial.eval_C]
  | insert j S hj ih =>
    rintro c ⟨w₀, hw₀, hδ₀⟩
    have hfin : {x : ℂ | MvPolynomial.eval (Function.update w₀ j 0 + x • Pi.single j 1) δ = 0}.Finite :=
      mvPolynomialIdentity_427 δ _ _ (s₀ := w₀ j) (by rwa [← updateIdentity_33, Function.update_eq_self])
    obtain ⟨t, ht, hNormLtSum⟩ : ∃ t : Fin (K + 1) → ℂ, Function.Injective t ∧
        ∀ m, MvPolynomial.eval (Function.update w₀ j (t m)) δ ≠ 0 := by
      let f := hfin.infinite_compl.natEmbedding
      refine ⟨fun m => f m, fun a b h => Fin.val_injective (f.injective (Subtype.ext h)), fun m => ?_⟩
      have := (f m).2
      rw [updateIdentity_33]
      exact this
    choose P hP using fun m => ih (Function.update w₀ j (t m))
      ⟨Function.update w₀ j (t m), fun _ _ => rfl, hNormLtSum m⟩
    let R : MvPolynomial N ℂ := ∑ m, MvPolynomial.bind₁
      (Function.update MvPolynomial.X j (MvPolynomial.C (t m))) (P m) *
        Polynomial.aeval (MvPolynomial.X j) (Lagrange.basis Finset.univ t m)
    have hR : ∀ w, MvPolynomial.eval w R = ∑ m, MvPolynomial.eval (Function.update w j (t m)) (P m) *
        (Lagrange.basis Finset.univ t m).eval (w j) := by
      intro w
      simp only [R, map_sum, map_mul, mvPolynomialIdentity_350, mvPolynomialEqEval_8]
    have sliceInProof_18 : ∀ w : N → ℂ, (∀ i ∉ insert j S, w i = c i) → ∀ m, ∀ i ∉ S,
        Function.update w j (t m) i = Function.update w₀ j (t m) i := by
      intro w hw m i hi
      by_cases hij : i = j
      · subst hij; simp
      · have hi' : i ∉ insert j S := by simp [hij, hi]
        simp [Function.update_of_ne hij, hw i hi', hw₀ i hi']
    have h1 : ∀ w : N → ℂ, (∀ i ∉ insert j S, w i = c i) → MvPolynomial.eval w δ ≠ 0 →
        (∀ m, MvPolynomial.eval (Function.update w j (t m)) δ ≠ 0) →
          e w = MvPolynomial.eval w R := by
      intro w hw hInlIdentity_4 hOneIdentity_18
      rw [updateIdentity_36 hl ht j hInlIdentity_4 hOneIdentity_18, hR]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hP m _ (sliceInProof_18 w hw m) (hOneIdentity_18 m)]
    refine ⟨R, fun w hw hInlIdentity_4 => ?_⟩
    obtain ⟨d, hd⟩ : ∃ d, d = w₀ - w := ⟨_, rfl⟩
    have hWLeD : w + d = w₀ := by rw [hd]; abel
    have hLogBound_36 : ∀ s : ℂ, ∀ i ∉ insert j S, (w + s • d) i = c i := by
      intro s i hi
      simp [hd, hw i hi, hw₀ i hi]
    have hB0 : {s : ℂ | MvPolynomial.eval (w + s • d) δ = 0}.Finite :=
      mvPolynomialIdentity_427 δ w d (s₀ := 0) (by simpa using hInlIdentity_4)
    have hB : ∀ m, {s : ℂ | MvPolynomial.eval
        (Function.update w j (t m) + s • Function.update d j 0) δ = 0}.Finite := fun m =>
      mvPolynomialIdentity_427 δ _ _ (s₀ := 1) (by rw [← updateIdentity_39, one_smul, hWLeD]; exact hNormLtSum m)
    obtain ⟨q, -, hq⟩ := hl w d 0 (by simpa using hInlIdentity_4)
    obtain ⟨Q, hQ⟩ := evalEqMvPolynomial_11 R w d
    have hqQ : q = Q := by
      refine Polynomial.eq_of_infinite_eval_eq q Q
        ((hB0.union (Set.finite_iUnion hB)).infinite_compl.mono fun s hs => ?_)
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
        not_exists] at hs
      obtain ⟨hs0, hsmImpl⟩ := hs
      have hsmImpl_2 : ∀ m, MvPolynomial.eval (Function.update (w + s • d) j (t m)) δ ≠ 0 := fun m => by
        rw [updateIdentity_39]; exact hsmImpl m
      show q.eval s = Q.eval s
      rw [← hq s hs0, hQ, h1 _ (hLogBound_36 s) hs0 hsmImpl_2]
    have h0 := hq 0 (by simpa using hInlIdentity_4)
    simp only [zero_smul, add_zero] at h0
    rw [h0, hqQ, hQ, zero_smul, add_zero]

theorem mvPolynomialIdentity_170 {N : Type*} [Fintype N] {δ : MvPolynomial N ℂ} (hδ : δ ≠ 0)
    {e : (N → ℂ) → ℂ} (he : DifferentiableOn ℂ e {w | MvPolynomial.eval w δ ≠ 0}) {C : ℝ} {K : ℕ}
    (hb : ∀ w, MvPolynomial.eval w δ ≠ 0 → ‖e w‖ ≤ C * (1 + ‖w‖) ^ K) :
    ∃ p : MvPolynomial N ℂ, ∀ w, MvPolynomial.eval w δ ≠ 0 → e w = MvPolynomial.eval w p := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ (MvPolynomial.funext fun x => by simpa using h x)
  obtain ⟨p, hp⟩ := mvPolynomialDistinct_35
    (fun b u s₀ hs₀ => updateEqEval he hb b u hs₀) Finset.univ a
    ⟨a, fun i hi => absurd (Finset.mem_univ i) hi, ha⟩
  exact ⟨p, fun w hw => hp w (fun i hi => absurd (Finset.mem_univ i) hi) hw⟩

end Arithmetic.MatrixConditionSubmonoidSingleData
