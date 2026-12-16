import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CompElimSpanPow
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.NatDegreeNeEval2
set_option autoImplicit false

open MvPolynomial Matrix
open Fintype (card)
namespace CanonicalHeights.P.NegOneSqIsOfFinOrderIffPowEqOneTheory
variable {ι T α : Type} {d e : ℕ} {f f' : (ι → Q) → Q}
def MvPolynomialIsHomogeneousCondition (e : ℕ) (f : (ι → Q) → Q) : Prop := ∃ P : MvPolynomial ι Q, P.IsHomogeneous e ∧ ∀ z, eval z P = f z

theorem MvPolynomialIsHomogeneousCondition.co (i : ι) : MvPolynomialIsHomogeneousCondition 1 fun z => z i := ⟨X i, isHomogeneous_X _ _, fun _ => eval_X _⟩

theorem MvPolynomialIsHomogeneousCondition.mul (h : MvPolynomialIsHomogeneousCondition d f) (h' : MvPolynomialIsHomogeneousCondition e f') : MvPolynomialIsHomogeneousCondition (d + e) fun z => f z * f' z :=
  let ⟨P, a, b⟩ := h; let ⟨P', a', b'⟩ := h'; ⟨P * P', a.mul a', fun z => by rw [map_mul, b, b']⟩

theorem MvPolynomialIsHomogeneousCondition.intermediateFieldGt (h : MvPolynomialIsHomogeneousCondition e f) (h' : MvPolynomialIsHomogeneousCondition e f') : MvPolynomialIsHomogeneousCondition e fun z => f z - f' z :=
  let ⟨P, a, b⟩ := h; let ⟨P', a', b'⟩ := h'; ⟨P - P', a.sub a', fun z => by rw [map_sub, b, b']⟩

theorem MvPolynomialIsHomogeneousCondition.optionEquivLeftEqZero {u : (ι → Q) → α → Q} (h : ∀ a, MvPolynomialIsHomogeneousCondition 1 (u · a)) (w : Fin e → α) : MvPolynomialIsHomogeneousCondition e fun z => optionEquivLeftEqZero e (u z) w := by
  choose P a b using h
  exact ⟨∏ s, P (w s), by simpa using IsHomogeneous.prod Finset.univ (fun s => P (w s)) (fun _ => 1) fun s _ => a _, fun z => by simp [CanonicalHeights.optionEquivLeftEqZero, b]⟩

theorem MvPolynomialIsHomogeneousCondition.inlIdentity_2 [Fintype α] (p : α → Q) {u : (ι → Q) → α → Q} (h : ∀ a, MvPolynomialIsHomogeneousCondition e (u · a)) : MvPolynomialIsHomogeneousCondition e fun z => p ⬝ᵥ u z := by
  choose P a b using h
  exact ⟨∑ i, C (p i) * P i, IsHomogeneous.sum _ _ _ fun i _ => (a i).C_mul _, fun z => by simp [dotProduct, b]⟩

variable [Fintype ι]
theorem MvPolynomialIsHomogeneousCondition.natDegreeNeEval (g : (ι → Q) ≃ₗ[Q] ι → Q) {u : (ι → Q) → ι → Q} (h : ∀ a, MvPolynomialIsHomogeneousCondition e (u · a)) (i : ι) : MvPolynomialIsHomogeneousCondition e fun z => g (u z) i := by
  classical
  have q : ∀ y, g y i = LinearMap.toMatrix' g.toLinearMap i ⬝ᵥ y := fun y => (congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap y) i).symm
  simp only [q]
  exact MvPolynomialIsHomogeneousCondition.inlIdentity_2 _ h

theorem MvPolynomialIsHomogeneousCondition.natDegreeIdentity (h : MvPolynomialIsHomogeneousCondition e f) : ∃ p : subringInProof_4 e ι, ∀ z, f z = p ⬝ᵥ CanonicalHeights.optionEquivLeftEqZero e z :=
  let ⟨_, a, b⟩ := h; (CanonicalHeights.P.ExistsSubOneMemAndSmulLeOfFgOfLeTheory.natDegreeIdentity a).imp fun _ q z => (b z).symm.trans (q z)

omit [Fintype ι] in
theorem mvPolynomialIdentity_20 (e : ℕ) (c : Q) (z : ι → Q) : optionEquivLeftEqZero e (c • z) = c ^ e • optionEquivLeftEqZero e z := by
  funext w
  simp only [optionEquivLeftEqZero, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]

theorem aevalEqPolynomial_2 {P : MvPolynomial ι Q} (h : P.IsHomogeneous e) (c : Q) (z : ι → Q) : eval (c • z) P = c ^ e * eval z P := by
  obtain ⟨p, q⟩ := MvPolynomialIsHomogeneousCondition.natDegreeIdentity ⟨P, h, fun _ => rfl⟩
  rw [q, q, mvPolynomialIdentity_20, dotProduct_smul, smul_eq_mul]

theorem zMemRange (P : MvPolynomial ι Q) (t : ℕ) (z : ι → Q) (v : Q) (h : ∀ s : Q, eval (s • z) P = s ^ t * v) : eval z (homogeneousComponent t P) = v := by
  have q : ∑ n ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial n (eval z (homogeneousComponent n P)) = Polynomial.monomial t v := Polynomial.funext fun s => by
    rw [Polynomial.eval_monomial, mul_comm, ← h, Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.eval_monomial, aevalEqPolynomial_2 (homogeneousComponent_isHomogeneous n P), mul_comm]
  have r := congrArg (Polynomial.coeff · t) q
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, if_true] at r
  split_ifs at r with l
  · exact r
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero, r]

theorem const {x : T → ι → Q} (ne : ∀ a, x a ≠ 0) (vanishingIdealEqIdeal : ∀ P P', AevalNormCondition x (P * P') → AevalNormCondition x P ∨ AevalNormCondition x P') {A B : ι → MvPolynomial ι Q} (hA : ∀ i, (A i).IsHomogeneous e)
    (hB : ∀ i, (B i).IsHomogeneous e) (l : T → Q) (hl : ∀ a i, eval (x a) (A i) = l a * eval (x a) (B i)) {S : Set (MvPolynomial ι Q)} (hS : ∀ P ∈ S, AevalNormCondition x P) {t : ℕ}
    (ht : ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span (Set.range B ∪ S)) {a₀ : T} {i₀ : ι} (n0 : eval (x a₀) (B i₀) ≠ 0) :
    ∃ c : Q, ∀ a (s : Q) i, eval (s • x a) (A i) = c * eval (s • x a) (B i) := by
  classical
  have hl' : ∀ a (s : Q) i, eval (s • x a) (A i) = l a * eval (s • x a) (B i) := fun a s i => by rw [aevalEqPolynomial_2 (hA i), aevalEqPolynomial_2 (hB i), hl, mul_left_comm]
  have st : ∀ P ∈ Ideal.span (Set.range B ∪ S), ∃ P', ∀ a (s : Q), eval (s • x a) P' = l a * eval (s • x a) P := fun P h => by
    induction h using Submodule.span_induction with
    | mem P h =>
      rcases h with ⟨i, rfl⟩ | h
      · exact ⟨A i, fun a s => hl' a s i⟩
      · exact ⟨0, fun a s => by rw [hS P h, map_zero, mul_zero]⟩
    | zero => exact ⟨0, fun a s => by rw [map_zero, mul_zero]⟩
    | add P P' _ _ h h' => exact h.elim fun U u => h'.elim fun U' u' => ⟨U + U', fun a s => by rw [map_add, map_add, u, u', mul_add]⟩
    | smul c P _ h => exact h.elim fun U u => ⟨c * U, fun a s => by rw [smul_eq_mul, map_mul, map_mul, u, mul_left_comm]⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule Q (T → Q), V = .span Q (Set.range fun w a => optionEquivLeftEqZero t (x a) w) := ⟨_, rfl⟩
  have : FiniteDimensional Q V := hV ▸ FiniteDimensional.span_of_finite Q (Set.finite_range _)
  have mp : ∀ v ∈ V, LinearMap.mulLeft Q l v ∈ V := hV.le.trans ((Submodule.span_le (p := V.comap (LinearMap.mulLeft Q l))).2 (Set.range_subset_iff.2 fun w => by
    obtain ⟨P, p1, p2⟩ := MvPolynomialIsHomogeneousCondition.optionEquivLeftEqZero (u := fun z => z) MvPolynomialIsHomogeneousCondition.co w
    obtain ⟨U, u⟩ := st P (ht P p1)
    obtain ⟨p, q⟩ := MvPolynomialIsHomogeneousCondition.natDegreeIdentity ⟨_, homogeneousComponent_isHomogeneous t U, fun _ => rfl⟩
    refine hV.ge ((Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun a => ?_⟩)
    rw [Finset.sum_apply]
    exact (q (x a)).symm.trans (zMemRange U t _ _ fun s => by rw [u, aevalEqPolynomial_2 p1, p2, mul_left_comm]; rfl)))
  have fin : (Set.range l).Finite := (Module.End.finite_hasEigenvalue ((LinearMap.mulLeft Q l).restrict mp).dualMap).subset (by
    rintro _ ⟨a, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (LinearMap.proj a).comp V.subtype) ⟨Module.End.mem_eigenspace_iff.2 (LinearMap.ext fun v => rfl), fun z => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne a)
    exact Finset.prod_ne_zero_iff.2 (fun (_ : Fin t) (_ : _ ∈ Finset.univ) => hi) (LinearMap.congr_fun z ⟨_, hV.ge (Submodule.subset_span ⟨fun _ => i, rfl⟩)⟩))
  have pr : ∀ s : Finset Q, AevalNormCondition x (∏ c ∈ s, (A i₀ - C c * B i₀)) → ∃ c, AevalNormCondition x (A i₀ - C c * B i₀) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun h => absurd (h a₀ 1) (by simp)
    | insert c s n ih =>
      rw [Finset.prod_insert n]
      exact fun h => (vanishingIdealEqIdeal _ _ h).elim (⟨c, ·⟩) ih
  obtain ⟨c, hc⟩ := pr fin.toFinset fun a s => by
    rw [map_prod]
    exact Finset.prod_eq_zero (fin.mem_toFinset.2 ⟨a, rfl⟩) (by rw [map_sub, map_mul, eval_C, hl', sub_self])
  refine ⟨c, fun a s i => ?_⟩
  have q := (vanishingIdealEqIdeal (B i₀) (A i - C c * B i) fun a s => by
    have u := hc a s
    rw [map_sub, map_mul, eval_C, hl'] at u
    rw [map_mul, map_sub, map_mul, eval_C, hl']
    linear_combination eval (s • x a) (B i) * u).resolve_left (fun h => n0 (by simpa using h a₀ 1)) a s
  rwa [map_sub, map_mul, eval_C, sub_eq_zero] at q

theorem sMemEval (idealInProof_2 : FactorialAckCondition) (hk : YPairCondition) (lin : CardCondition_2) (matrixInProof_125 : MvPolynomialCardCondition_18)
    (mvPolynomialIffEval : ∀ (κ μ : Type) [Fintype κ] [Fintype μ] (G : Matrix κ μ Q) (B : ℝ), (∀ i, ht (ackMembership (G i)) ≤ B) → ht (ackMembership fun p : κ × μ => G p.1 p.2) ≤ card κ * B)
    {D : Type} [AddCommGroup T] [AddCommGroup D] {k : intermediateFieldAlgebraicNumbers_2} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (m : FiniteDimensionalCardInjAckData k R β x ξ τ) (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : intermediateFieldAlgebraicNumbers_2)
    (Y : Set T) (H : ℝ) (hY : ∀ b (p : subringInProof_4 (2 * R) ι), (∀ a ∈ Y, p ⬝ᵥ optionEquivLeftEqZero (2 * R) (x a) = 0) → p ⬝ᵥ optionEquivLeftEqZero (2 * R) (x b) = 0)
    (h : ∀ a ∈ Y, ∀ n ∈ ({1, 2} : Set ℕ), subringMvPolynomial_3 k₁ (g (x (n • a))) ∧ ht (g (x (n • a))) ≤ H) : numberFieldHeight β ξ (mapDomainEqDegree 2 R * (H + 1)) ∧
      ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, subalgebraInProof k₁ (F i)) ∧ ∀ a, IdealIndRenameBindData (F *ᵥ optionEquivLeftEqZero 4 (g (x a))) (g (x (2 • a))) := by
  classical
  obtain ⟨L, ex⟩ := m.tor.exact
  obtain ⟨ne, ad⟩ := m.ext L ex
  obtain ⟨le, -, N2⟩ := m.le
  have genIdentity : ∀ a, g (x a) ≠ 0 := fun a => g.map_ne_zero_iff.2 (ne a)
  have den : ∀ e ≤ 2 * R, ∀ f, MvPolynomialIsHomogeneousCondition e f → (∀ a ∈ Y, f (x a) = 0) → ∀ b, f (x b) = 0 := fun e l f hf z b => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne b)
    have q := hf.mul (MvPolynomialIsHomogeneousCondition.optionEquivLeftEqZero (u := fun z => z) MvPolynomialIsHomogeneousCondition.co fun _ : Fin (2 * R - e) => i)
    rw [Nat.add_sub_cancel' l] at q
    obtain ⟨p, q⟩ := q.natDegreeIdentity
    exact (mul_eq_zero.1 ((q _).trans (hY b p fun a ha => (q _).symm.trans (mul_eq_zero_of_left (z a ha) _)))).resolve_right
      (Finset.prod_ne_zero_iff.2 fun (_ : Fin (2 * R - e)) (_ : _ ∈ Finset.univ) => hi)
  have H0 : 0 ≤ H := by
    by_contra n
    exact one_ne_zero (den 0 (Nat.zero_le _) (fun _ => 1) ⟨1, isHomogeneous_one _ _, fun _ => map_one _⟩ (fun a ha => (n ((hk _ Unit _ 1).1.trans (h a ha 1 (by simp)).2)).elim) 0)
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (ne 0)
  have sigInProof : ξ 0 o ≠ 0 := by
    obtain ⟨c, c0, u⟩ := m.par 0
    rw [u, map_zero]
    exact mul_ne_zero c0 ho
  obtain ⟨F₀, f1, f2⟩ : ∃ F₀ : Matrix ι (Fin 4 → ι) Q, (∀ a, F₀ *ᵥ optionEquivLeftEqZero 4 (g (ξ a)) = ξ 0 o • g (ξ (2 • a))) ∧ ∀ a, IdealIndRenameBindData (F₀ *ᵥ optionEquivLeftEqZero 4 (g (x a))) (g (x (2 • a))) := by
    have q := MvPolynomialIsHomogeneousCondition.optionEquivLeftEqZero (e := 2) (MvPolynomialIsHomogeneousCondition.natDegreeNeEval g.symm MvPolynomialIsHomogeneousCondition.co)
    choose F₀ q using fun i => (MvPolynomialIsHomogeneousCondition.natDegreeNeEval g (u := fun z j => castGtNeSec L (g.symm z) (g.symm z) (j, o)) (fun j => MvPolynomialIsHomogeneousCondition.inlIdentity_2 (L (j, o)) fun w => (q w.1).mul (q w.2)) i).natDegreeIdentity
    have r : ∀ z, (of F₀) *ᵥ optionEquivLeftEqZero 4 (g z) = g fun j => castGtNeSec L z z (j, o) := fun z => funext fun i => (q i (g z)).symm.trans (by rw [g.symm_apply_apply])
    refine ⟨of F₀, fun a => ?_, fun a => ?_⟩
    · rw [r, ex, ← map_smul, two_nsmul, sub_self]
      exact congrArg g (funext fun j => mul_comm _ _)
    · obtain ⟨c, c0, u⟩ := ad a a
      refine ⟨c * x 0 o, mul_ne_zero c0 ho, ?_⟩
      rw [r, u, ← map_smul, two_nsmul, sub_self]
      exact congrArg g (funext fun j => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))
  choose y y1Impl c1 c0 y2 using fun (a : Y) (n : ({1, 2} : Set ℕ)) => (h a a.2 n n.2).1
  have yh : ∀ a n, ht (y a n) ≤ H := fun a n => ((hk _ Unit _ 1).2.1 _ ⟨_, c0 a n, y2 a n⟩).ge.trans (h a a.2 n n.2).2
  have y0Impl : ∀ a n, y a n ≠ 0 := fun a n z => genIdentity _ (by rw [y2 a n, z, smul_zero])
  have fx : ∀ (s : Q ≃ₐ[k₁] Q) a n i, s (y a n i) = y a n i := fun s a n i => s.commutes ⟨_, y1Impl a n i⟩
  obtain ⟨u, hu⟩ : ∃ u : ({1, 2} : Set ℕ), u.1 = 1 := ⟨⟨1, by simp⟩, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v : ({1, 2} : Set ℕ), v.1 = 2 := ⟨⟨2, by simp⟩, rfl⟩
  have hLogBound_4 : ∀ a : Y, g (x a) = c1 a u • y a u := fun a => by rw [← y2, hu, one_nsmul]
  have eisensteinSeriesUpperHalfPlane : ∀ a : Y, g (x (2 • a)) = c1 a v • y a v := fun a => by rw [← y2, hvImpl]
  obtain ⟨Γ, g1, g2, continuousLinearMapInProof⟩ := lin (Y × ι × ι) (ι × (Fin 4 → ι)) k₁ (fun p => evalEqSum (Pi.single p.2.1 (y p.1 v p.2.2) - Pi.single p.2.2 (y p.1 v p.2.1)) (optionEquivLeftEqZero 4 (y p.1 u))) fun s p =>
    ⟨p, 1, one_ne_zero, funext fun w => by simp [evalEqSum, optionEquivLeftEqZero, fx, Pi.single_apply, apply_ite s]⟩
  have wd : ∀ (p : ι × (Fin 4 → ι) → Q) (a : Y) i j, p ⬝ᵥ evalEqSum (Pi.single i (y a v j) - Pi.single j (y a v i)) (optionEquivLeftEqZero 4 (y a u)) = 0 ↔
      ((of fun i w => p (i, w)) *ᵥ optionEquivLeftEqZero 4 (g (x a))) i * (F₀ *ᵥ optionEquivLeftEqZero 4 (g (x a))) j - ((of fun i w => p (i, w)) *ᵥ optionEquivLeftEqZero 4 (g (x a))) j * (F₀ *ᵥ optionEquivLeftEqZero 4 (g (x a))) i = 0 := fun p a i j => by
    obtain ⟨c, n, q⟩ := f2 a
    have e : ∀ z : ι → Q, p ⬝ᵥ evalEqSum z (optionEquivLeftEqZero 4 (y a u)) = z ⬝ᵥ (of fun i w => p (i, w)) *ᵥ optionEquivLeftEqZero 4 (y a u) := fun z => by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, evalEqSum, Finset.mul_sum, of_apply, mul_left_comm (z _)]
    rw [q, eisensteinSeriesUpperHalfPlane, hLogBound_4, mvPolynomialIdentity_20, mulVec_smul, e, sub_dotProduct, single_dotProduct, single_dotProduct, ← mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero n (c0 a v)) (pow_ne_zero 4 (c0 a u)))]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Eq.congr_left (by ring)
  have n0 : ∀ a, F₀ *ᵥ optionEquivLeftEqZero 4 (g (x a)) ≠ 0 := fun a => (f2 a).elim fun c q => q.2 ▸ smul_ne_zero q.1 (genIdentity _)
  obtain ⟨j, hj⟩ : ∃ j, (of fun i w => Γ j (i, w)) *ᵥ optionEquivLeftEqZero 4 (g (x 0)) ≠ 0 := by
    by_contra! n
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 fun p => F₀ p.1 p.2).1 fun p => (wd _ p.1 p.2.1 p.2.2).2 (sub_eq_zero.2 (mul_comm _ _)))
    have e' : F₀ = ∑ j, c j • of fun i w => Γ j (i, w) := Matrix.ext fun i w => by simpa [Matrix.sum_apply] using (congrFun e (i, w)).symm
    exact n0 0 (by rw [e', sum_mulVec]; exact Finset.sum_eq_zero fun j _ => by rw [smul_mulVec, n, smul_zero])
  have h1 := continuousLinearMapInProof (5 * H) (by positivity) (fun p => (((hk _ _ (evalEqSum (y p.1 v) (optionEquivLeftEqZero 4 (y p.1 u))) _).2.2.2.2.2.1 fun w => by
      by_cases a : w.1 = p.2.1 <;> by_cases b : w.1 = p.2.2
      · exact .inl (by simp [evalEqSum, ← a, ← b])
      · exact .inr ⟨(p.2.2, w.2), 1, IsOfFinOrder.one, by simp [evalEqSum, ← a, b]⟩
      · exact .inr ⟨(p.2.1, w.2), -1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by simp [evalEqSum, ← b, a]⟩
      · exact .inl (by simp [evalEqSum, a, b])).trans_eq ((hk _ _ _ _).2.2.2.1 (y0Impl _ _) (by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 (y0Impl p.1 u)
        exact Function.ne_iff.2 ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => hi⟩))).trans (by
      rw [(hk _ Unit _ 1).2.2.2.2.1]
      push_cast
      linarith [yh p.1 u, yh p.1 v])) j
  have i1Impl : ∀ i, subalgebraInProof k₁ ((of fun i w => Γ j (i, w)) i) := fun i w => g1 j (i, w)
  have w1Impl := fun a i i' => (wd (Γ j) a i i').1 ((g2 _).2 (Submodule.subset_span ⟨j, rfl⟩) (a, i, i'))
  have h1Impl : ht (ackMembership fun p : ι × (Fin 4 → ι) => (of fun i w => Γ j (i, w)) p.1 p.2) ≤ _ := h1
  generalize (of fun i w => Γ j (i, w)) = F at hj i1Impl w1Impl h1Impl
  have hm : ∀ e (p : subringInProof_4 e ι), MvPolynomialIsHomogeneousCondition e fun z => p ⬝ᵥ optionEquivLeftEqZero e (g z) := fun e p => MvPolynomialIsHomogeneousCondition.inlIdentity_2 p (MvPolynomialIsHomogeneousCondition.optionEquivLeftEqZero (MvPolynomialIsHomogeneousCondition.natDegreeNeEval g MvPolynomialIsHomogeneousCondition.co))
  have w2Impl := fun i i' => den 8 (by omega) _ (((hm 4 (F i)).mul (hm 4 (F₀ i'))).intermediateFieldGt ((hm 4 (F i')).mul (hm 4 (F₀ i)))) fun a ha => w1Impl ⟨a, ha⟩ i i'
  choose A a1 a2 using fun i => hm 4 (F i)
  choose B b1Impl b2Impl using fun i => hm 4 (F₀ i)
  choose i₀ hi using fun a => Function.ne_iff.1 (n0 a)
  have hi' : ∀ a, F₀ (i₀ a) ⬝ᵥ optionEquivLeftEqZero 4 (g (x a)) ≠ 0 := hi
  obtain ⟨t, -, ht'⟩ := matrixInProof_125 ι R (Set.range B ∪ {P | P.IsHomogeneous β ∧ AevalNormCondition x P}) (by omega) (by
      rintro _ (⟨i, rfl⟩ | q)
      exacts [⟨4, by omega, b1Impl i⟩, ⟨β, by omega, q.1⟩]) fun z q => by
    by_contra n
    obtain ⟨a, c, n', rfl⟩ := m.cut z n fun p r => by
      obtain ⟨P, p1, p2⟩ := MvPolynomialIsHomogeneousCondition.inlIdentity_2 p (MvPolynomialIsHomogeneousCondition.optionEquivLeftEqZero (u := fun z => z) MvPolynomialIsHomogeneousCondition.co)
      exact (p2 z).symm.trans (q P (.inr ⟨p1, fun a s => by rw [aevalEqPolynomial_2 p1, (p2 _).trans (r a), mul_zero]⟩))
    exact mul_ne_zero (pow_ne_zero 4 n') (hi' a) ((congrArg (c ^ 4 * ·) (b2Impl (i₀ a) (x a))).symm.trans ((aevalEqPolynomial_2 (b1Impl _) c (x a)).symm.trans (q _ (.inl ⟨_, rfl⟩))))
  obtain ⟨c, hc⟩ := const ne m.mNePolynomial.vanishingIdealEqIdeal a1 b1Impl (fun a => F (i₀ a) ⬝ᵥ optionEquivLeftEqZero 4 (g (x a)) / F₀ (i₀ a) ⬝ᵥ optionEquivLeftEqZero 4 (g (x a))) (fun a i => by
    rw [a2, b2Impl, div_mul_eq_mul_div, eq_div_iff (hi' a)]
    exact sub_eq_zero.1 (w2Impl i (i₀ a) a)) (fun P q => q.2) ht' (a₀ := 0) (i₀ := i₀ 0) (by rw [b2Impl]; exact hi' 0)
  have hc' : ∀ a (s : Q), F *ᵥ optionEquivLeftEqZero 4 (g (s • x a)) = c • F₀ *ᵥ optionEquivLeftEqZero 4 (g (s • x a)) := fun a s => funext fun i => (a2 i _).symm.trans ((hc a s i).trans (by rw [b2Impl]; rfl))
  have hc1 : ∀ a, F *ᵥ optionEquivLeftEqZero 4 (g (x a)) = c • F₀ *ᵥ optionEquivLeftEqZero 4 (g (x a)) := fun a => by simpa using hc' a 1
  have zeroLocusGt : c ≠ 0 := fun z => hj (by rw [hc1, z, zero_smul])
  refine ⟨?_, F, i1Impl, fun a => (f2 a).elim fun s q => ⟨c * s, mul_ne_zero zeroLocusGt q.1, by rw [hc1, q.2, smul_smul]⟩⟩
  obtain ⟨G, -, k2Impl, k3⟩ := lin Y _ k₁ (fun a => optionEquivLeftEqZero β (y a u)) fun s a => ⟨a, 1, one_ne_zero, funext fun w => by simp [optionEquivLeftEqZero, fx]⟩
  have inrLeValuation : ∀ i a, G i ⬝ᵥ optionEquivLeftEqZero β (g (x a)) = 0 := fun i => den β (by omega) _ (hm β (G i)) fun a ha => by
    rw [hLogBound_4 ⟨a, ha⟩, mvPolynomialIdentity_20, dotProduct_smul, (k2Impl _).2 (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c * ξ 0 o)⁻¹ three_pos
  have s0 : s ≠ 0 := fun z => inv_ne_zero (mul_ne_zero zeroLocusGt sigInProof) (by rw [← hs, z, zero_pow three_ne_zero])
  let E := (Fintype.equivFin (Fin β → ι)).symm
  refine ⟨g.trans (LinearEquiv.smulOfNeZero Q _ s s0), _, F, of fun i => G (E i), ?_, fun z q q' => by_contra fun n => ?_, fun a => ?_⟩
  · have h2 := mvPolynomialIffEval _ _ (of fun i => G (E i)) _ fun i => k3 (β * H) (by positivity) (fun a => ((hk _ Unit _ 1).2.2.2.2.1 β).trans_le (mul_le_mul_of_nonneg_left (yh a u) β.cast_nonneg)) (E i)
    have h3 := (Nat.cast_le (α := ℝ)).2 (((distLeAdd.ackBound (N := card ι) (β := β) (Nat.le_add_left _ R) (by omega)).trans (idealInProof_2.2.2.1 0 R _ (idealInProof_2.2.1 0 R))).trans (idealInProof_2.1 _ 2 R R (by omega) le_rfl))
    rw [Fintype.card_fin] at h2
    refine (hk _ _ _ _).2.2.2.2.2.2.1.trans ((add_le_add (h1Impl.trans ?_) (h2.trans_eq ?_)).trans ((distLeAdd.natDegreeNeEval H0).trans (mul_le_mul_of_nonneg_right h3 (by positivity))))
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have n2Impl : (2 : ℝ) ≤ card ι := by exact_mod_cast N2
      push_cast
      generalize (card ι : ℝ) = N at n2Impl
      have primrecGtPair : 0 ≤ N ^ 4 := by positivity
      generalize N ^ 4 = M at primrecGtPair
      rw [mul_assoc, mul_assoc, mul_left_comm N (M + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)) (by positivity)
    · rw [Fintype.card_fun, Fintype.card_fin]
  · obtain ⟨a, r, tendstoGtAtTop, e⟩ := m.cut (g.symm z) (g.symm.map_ne_zero_iff.2 n) fun p r => by
      obtain ⟨p', e⟩ := (MvPolynomialIsHomogeneousCondition.inlIdentity_2 p (MvPolynomialIsHomogeneousCondition.optionEquivLeftEqZero (MvPolynomialIsHomogeneousCondition.natDegreeNeEval g.symm MvPolynomialIsHomogeneousCondition.co))).natDegreeIdentity
      obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((k2Impl p').1 fun a => by
        have : p' ⬝ᵥ optionEquivLeftEqZero β (g (x a)) = 0 := (e (g (x a))).symm.trans (by rw [g.symm_apply_apply]; exact r a)
        rwa [hLogBound_4 a, mvPolynomialIdentity_20, dotProduct_smul, smul_eq_zero_iff_right (pow_ne_zero _ (c0 a u))] at this)
      rw [e z, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      rw [← E.apply_symm_apply i]
      exact congrFun q (E.symm i)
    rw [g.symm_apply_eq.1 e, map_smul, mvPolynomialIdentity_20, mulVec_smul, hc1] at q'
    exact smul_ne_zero (pow_ne_zero 4 tendstoGtAtTop) (smul_ne_zero zeroLocusGt (n0 a)) q'
  · obtain ⟨r, -, e⟩ := m.par a
    show _ *ᵥ optionEquivLeftEqZero β (s • g (ξ a)) = 0 ∧ F *ᵥ optionEquivLeftEqZero 4 (s • g (ξ a)) = s • g (ξ (2 • a))
    refine ⟨funext fun i => ?_, ?_⟩
    · show G (E i) ⬝ᵥ _ = 0
      rw [e, map_smul, mvPolynomialIdentity_20, mvPolynomialIdentity_20, dotProduct_smul, dotProduct_smul, inrLeValuation, smul_zero, smul_zero]
    · have q := hc' (τ a) r
      rw [← e, f1] at q
      rw [mvPolynomialIdentity_20, mulVec_smul, q, smul_smul c, smul_smul, pow_succ', hs, inv_mul_cancel_right₀ (mul_ne_zero zeroLocusGt sigInProof)]

end CanonicalHeights.P.NegOneSqIsOfFinOrderIffPowEqOneTheory
