import P.PureShimuraVarieties.RootsAndWeights.GrindAdj

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT
open Matrix Finset PureShimura.Lie CartanMatrix
variable {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ} {f : ℕ → Fin (r + 1)} {e k : ℕ}

theorem evalEqZero_3 {X : ∀ n, Matrix (Fin n) (Fin n) ℤ} {s : ℕ} (h : Is M (X s) ∧ Fintype.card (Fin (r + 1)) = s) : Is M (X (r + 1)) ∧ r + 1 = s := by
  obtain rfl := (Fintype.card_fin _).symm.trans h.2
  exact ⟨h.1, rfl⟩
section
variable {s t p q : ℕ} (i j : Fin s)
theorem submoduleSubfield_4 {a b : ℤ} (u : p = i + 3) (v : q = j + 3) : Y 0 2 a b p q = A s i j := by
  simp only [Y, A, of_apply, Fin.ext_iff]; split_ifs <;> omega
theorem ofApplyExtIffEq (h : t = s + 1) (u : p = i + 3) (v : q = j + 3) : Y 0 t (-2) (-1) p q = B s i j ∧ Y 0 t (-1) (-2) p q = C s i j := by
  simp only [Y, B, C, of_apply, Fin.ext_iff]; split_ifs <;> omega
theorem ofApplyExtIffEq_2 (u : p + i = s + 2) (v : q + j = s + 2) : Y 0 3 (-1) (-2) p q = B s i j ∧ Y 0 3 (-2) (-1) p q = C s i j := by
  simp only [Y, B, C, of_apply, Fin.ext_iff]; split_ifs <;> omega
theorem derivationInProof_6 (h : 3 < s) : D s i j = if i.1 = j then 2 else if (i.1 + 1 = j ∧ j.1 + 1 < s) ∨ (j.1 + 1 = i ∧ i.1 + 1 < s) ∨
    (i.1 + 3 = s ∧ j.1 + 1 = s) ∨ (j.1 + 3 = s ∧ i.1 + 1 = s) then -1 else 0 := by
  simp only [D, of_apply, Fin.ext_iff]; split_ifs <;> omega
theorem subfieldInProof_31 (h : 3 < s) (u : p = if i.1 + 1 = s then 0 else i.1 + 3) (v : q = if j.1 + 1 = s then 0 else j.1 + 3) :
    Y s 2 0 0 p q = D s i j := by
  rw [derivationInProof_6 i j h, Y]
  split_ifs at u v <;> exact if_congr (by omega) rfl ((if_neg (by omega)).trans ((if_neg (by omega)).trans
    (if_congr (by omega) rfl rfl)))
theorem normBoundInProof (h : 3 < s) (u : p + i = if i + 1 = s then i.1 else s + 1) (v : q + j = if j + 1 = s then j.1 else s + 1) :
    Y 4 2 0 0 p q = D s i j := by
  rw [derivationInProof_6 i j h, Y]
  split_ifs at u v <;> exact if_congr (by omega) rfl ((if_neg (by omega)).trans ((if_neg (by omega)).trans
    (if_congr (by omega) rfl rfl)))
end
theorem existsValuationSubringSubring (h : TwoNegPosLieSubalgebraData M) (g : MatrixInjSubringGrindData M f 0 e) (z : 3 ≤ e) (a : ∀ w, ∃ i, subringInProof_34 0 e i ∧ f i = w) :
    Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨ Is M F₄ ∨ Is M G₂ := by
  have cf := g.prodGt h (by omega)
  have submoduleInProof_37 := fun y v B => cardEqS (y := y) g a v (s := e - 2) B (· + 3) (fun i _ => ⟨by omega, fun j _ => by omega⟩)
    (fun i _ _ => ⟨i - 3, by omega, by omega⟩) zero_le_one
  have logMax_2 := fun y v B => cardEqS (y := y) g a v (s := e - 2) B (e - ·) (fun i _ => ⟨by omega, fun j _ => by omega⟩)
    (fun i _ _ => ⟨e - i, by omega, by omega⟩) zero_le_one
  by_cases m : ∃ t, 3 ≤ t ∧ t < e ∧ (M (f t) (f (t + 1)) ≤ -2 ∨ M (f (t + 1)) (f t) ≤ -2)
  swap
  · exact .inl (evalEqZero_3 (submoduleInProof_37 _ (val (k := 0) (t := 2) h g zero_le_one le_rfl (by omega) fun i u v _ => by_contra fun q =>
      m ⟨i, u, v, by omega⟩) (A _) (Matrix.ext fun i j => submoduleSubfield_4 i j rfl rfl))).1
  obtain ⟨t, t1, t2, m⟩ := m
  have v := val (k := 0) (t := t) h g zero_le_one (by omega) (by omega) fun i u v d => by_contra fun q => by
    rcases lt_or_gt_of_ne d with l | l
    exacts [cf.expIdentityMemSubmoduleZMod (y := 0) (z := 1) rfl u l t2 (by omega) (by omega), cf.expIdentityMemSubmoduleZMod (y := 0) (z := 1) rfl t1 l v (by omega) (by omega)]
  have l := cf.l (t + 1) (by omega) t2
  have l' := cf.r t t1 t2
  have w := cf.starIdentity (t := t)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, imp_false, Nat.add_sub_cancel] at w l l'
  generalize M (f t) (f (t + 1)) = p at *
  generalize M (f (t + 1)) (f t) = q at *
  obtain ⟨w1Impl, w2Impl, submoduleExpSym, w⟩ := w
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = -2 ∧ q = -1) ∨ (p = -1 ∧ q = -2) ∨ (p = -3 ∧ q = -1) ∨
      (p = -1 ∧ q = -3) := by clear w; omega
  all_goals clear w1Impl w2Impl submoduleExpSym m; norm_num at w
  · obtain c | rfl | ⟨rfl, rfl⟩ : t = e - 2 + 1 ∨ t = 3 ∨ t = 4 ∧ e = 6 := by omega
    exacts [.inr (.inl (evalEqZero_3 (submoduleInProof_37 _ v (B _) (Matrix.ext fun i j => (ofApplyExtIffEq i j c rfl rfl).1))).1),
      .inr (.inr (.inl (evalEqZero_3 (logMax_2 _ v (C _) (Matrix.ext fun i j => (ofApplyExtIffEq_2 i j (by omega) (by omega)).2))).1)),
      .inr (.inr (.inr (.inl (submoduleInProof_37 _ v F₄ (by decide)).1)))]
  · obtain c | rfl | ⟨rfl, rfl⟩ : t = e - 2 + 1 ∨ t = 3 ∨ t = 4 ∧ e = 6 := by omega
    exacts [.inr (.inr (.inl (evalEqZero_3 (submoduleInProof_37 _ v (C _) (Matrix.ext fun i j => (ofApplyExtIffEq i j c rfl rfl).2))).1)),
      .inr (.inl (evalEqZero_3 (logMax_2 _ v (B _) (Matrix.ext fun i j => (ofApplyExtIffEq_2 i j (by omega) (by omega)).1))).1),
      .inr (.inr (.inr (.inl (logMax_2 _ v F₄ (by decide)).1)))]
  all_goals obtain ⟨rfl, rfl⟩ : t = 3 ∧ e = 4 := by omega
  exacts [.inr (.inr (.inr (.inr (submoduleInProof_37 _ v G₂ (by decide)).1))), .inr (.inr (.inr (.inr (logMax_2 _ v G₂ (by decide)).1)))]
theorem addBound_449 (h : TwoNegPosLieSubalgebraData M) (g : MatrixInjSubringGrindData M f 1 e) (z : 3 < k ∧ k < e) (a : ∀ w, ∃ i, subringInProof_34 1 e i ∧ f i = w)
    (c : M (f k) (f 0) ≤ -1 ∧ M (f 0) (f k) ≤ -1) : (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ := by
  have cf := g.prodGt h (by omega)
  have w := cf.star (k := k)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, imp_false] at w
  have v := val (k := k) (t := 2) h g le_rfl le_rfl (by omega) fun i u v _ => by_contra fun q => by
    rcases lt_or_ge i k with l | l
    · exact cf.expIdentityMemSubmoduleZMod (y := 1) (z := 0) rfl u l z.2 (by omega) (by omega)
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact cf.expIdentityMemSubmoduleZMod (y := 0) (z := 1) (s := k) rfl (by omega) l v (by omega) (by omega)
  replace v : ∀ i j, subringInProof_34 1 e i → subringInProof_34 1 e j → M (f i) (f j) = Y k 2 0 0 i j := fun i j p q => (v i j p q).trans (by unfold Y; grind)
  obtain rfl | rfl | ⟨rfl, q⟩ | ⟨rfl, q⟩ : e = k + 1 ∨ k = 4 ∨ (k = 5 ∧ (e = 7 ∨ e = 8 ∨ e = 9)) ∨ (e = k + 2 ∧ (k = 6 ∨ k = 7)) := by omega
  · clear w
    exact .inl ((evalEqZero_3 (cardEqS g a v (D k) (fun i => if i + 1 = k then 0 else i + 3) (fun i _ => ⟨by grind, fun j _ => by grind⟩)
      (fun i _ _ => ⟨if i = 0 then k - 1 else i - 3, by grind, by grind⟩) le_rfl (Matrix.ext fun i j => subfieldInProof_31 i j z.1 rfl rfl))).symm.imp_left
      (by omega))
  · clear w
    exact .inl ((evalEqZero_3 (cardEqS g a v (D (e - 1)) (fun i => if i + 2 = e then 0 else e - i) (fun i _ => ⟨by grind, fun j _ => by grind⟩)
      (fun i _ _ => ⟨if i = 0 then e - 2 else e - i, by grind, by grind⟩) le_rfl (Matrix.ext fun i j =>
        normBoundInProof i j (by omega) (by grind) (by grind)))).symm.imp_left (by omega))
  · have := fun s B => cardEqS g a v (s := s) B fun i => if i = 0 then 3 else if i = 1 then 0 else i + 2
    rcases q with rfl | rfl | rfl
    exacts [.inr (.inl (this _ E₆ (by decide) (by decide) le_rfl (by decide)).1),
      .inr (.inr (.inl (this _ E₇ (by decide) (by decide) le_rfl (by decide)).1)),
      .inr (.inr (.inr (this _ E₈ (by decide) (by decide) le_rfl (by decide)).1))]
  · have := fun s B => cardEqS g a v (s := s) B fun i => if i = 0 then k + 2 else if i = 1 then 0 else k + 3 - i
    rcases q with rfl | rfl
    exacts [.inr (.inr (.inl (this _ E₇ (by decide) (by decide) le_rfl (by decide)).1)),
      .inr (.inr (.inr (this _ E₈ (by decide) (by decide) le_rfl (by decide)).1))]

theorem valuationBoundLeInduction : MatrixCartanMatrixCondition := fun r M h => by
  obtain ⟨e, z, ⟨f, g⟩, valuationBound⟩ : ∃ e, 3 ≤ e ∧ (∃ f, MatrixInjSubringGrindData M f 0 e) ∧ ∀ f, ¬ MatrixInjSubringGrindData M f 0 (e + 1) := by
    by_contra n
    obtain ⟨f, g⟩ : ∃ f, MatrixInjSubringGrindData M f 0 (r + 4) := Nat.le_induction (m := 3) (P := fun e _ => ∃ f, MatrixInjSubringGrindData M f 0 e)
      ⟨0, fun i j => by omega, fun i => by omega⟩ (fun e z p => by_contra fun q => n ⟨e, z, p, fun f g => q ⟨f, g⟩⟩) _ (by omega)
    simpa using Fintype.card_le_of_injective (fun i : Fin (r + 2) => f (i + 3)) fun i j q =>
      Fin.ext (by have := g.inj _ _ (by omega) (by omega) q; omega)
  by_cases a : ∀ w, ∃ i, subringInProof_34 0 e i ∧ f i = w
  · have := existsValuationSubringSubring h g z a
    tauto
  obtain ⟨w, n, k, v, c⟩ := subringBound_15 h z a
  obtain ⟨f₁, g₁, rfl, q⟩ := g.add (by omega) n
  rw [← q k (by omega)] at c
  have i := valuationBound_6 g₁ valuationBound zero_lt_one one_le_two (by omega) (by omega) c
  by_cases a : ∀ w, ∃ i, subringInProof_34 1 e i ∧ f₁ i = w
  · have := addBound_449 h g₁ i a c
    tauto
  exfalso
  obtain ⟨w, n, j, u, d⟩ := subringBound_15 h z a
  obtain ⟨f₂, g₂, rfl, q₂⟩ := g₁.add (by omega) n
  rw [← q₂ k (by omega), ← q₂ 0 (by omega)] at c
  rw [← q₂ j (by omega)] at d
  have cf := g₂.prodGt h le_rfl
  by_cases j0Impl : j = 0
  · subst j0Impl
    refine cf.star (k := k) (1, 1, 1, 1, 3, 2, 1) (by simp) (by simp) c.2 c.1 ?_ ?_ fun _ => d <;> by_contra y <;> dsimp only at y
    · obtain rfl : k = 4 := by omega
      refine valuationBound _ (g₂.existsEncArr (fun i => if i = 3 then 1 else if i = 4 then 0 else i - 1) (fun i => by grind) (fun i j => by grind)
        fun i u v => ?_)
      obtain rfl | rfl | q : i = 3 ∨ i = 4 ∨ 4 < i := by omega
      exacts [.inr (d.2.trans_lt (by omega)).ne, .inr (c.2.trans_lt (by omega)).ne, .inl (by grind)]
    · obtain rfl : e = k + 1 := by omega
      refine valuationBound _ (g₂.existsEncArr (fun i => if i = k + 2 then 1 else if i = k + 1 then 0 else i) (fun i => by grind) (fun i j => by grind)
        fun i u v => ?_)
      obtain rfl | rfl | q : i = k ∨ i = k + 1 ∨ i < k := by omega
      exacts [.inr (by simpa using (c.1.trans_lt (by omega)).ne), .inr (by simpa using (d.1.trans_lt (by omega)).ne), .inl (by grind)]
  have i' := valuationBound_6 g₂ valuationBound one_lt_two le_rfl (by omega) (by omega) d
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rcases le_total k j with l | l
  exacts [cf.expIdentityMemSubmoduleZMod (y := 0) (z := 1) (s := k) (t := j + 1) rfl (by omega) (by omega) i'.2 (.inl ⟨by omega, c.symm⟩) (.inl ⟨by omega, d.symm⟩),
    cf.expIdentityMemSubmoduleZMod (y := 1) (z := 0) (s := j) (t := k + 1) rfl (by omega) (by omega) i.2 (.inl ⟨by omega, d.symm⟩) (.inl ⟨by omega, c.symm⟩)]

end PureShimura.LT
