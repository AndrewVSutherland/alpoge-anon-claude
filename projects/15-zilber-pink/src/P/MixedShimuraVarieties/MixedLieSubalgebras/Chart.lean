import P.PureShimuraVarieties.LieLattices.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace PureShimura.SubmoduleCondition_4
open Matrix Complex PureShimura.Dt
open MvPolynomial (eval X C)
open SiegelModularVarieties (MvPolynomialMetricCondition existsNeZeroInjective)

variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {u ξ η Δ q : MatrixMvPolynomialCondition D.n ℂ} {c : FlipCondition D.n ℂ}

theorem zMembership (hx : x ∈ D.X) (h : submoduleInProof_3 x (-I) η) (a : N.IsUnitCondition D (D.e2 η)) (t : D.subringInProof_7 η x y) :
    (∀ u, submoduleInProof_3 y I u → submoduleInProof_3 x I (D.e2 (-η) *ᵥ u)) ∧ ∀ u, D.pm x *ᵥ (D.e2 (-η) *ᵥ u) = 0 → D.pm y *ᵥ u = 0 := by
  obtain ⟨i1Impl, i2Impl⟩ := mulEqOne_11 hx h
  have n1 := t.2 ▸ submoduleInProof_178 t.1 (comapIdentity y - D.e2 η *ᵥ comapIdentity x)
  have e : D.e2 η * D.ofRealIdentity_2 x = (D.ofRealIdentity_2 y - ad D.L ℂ (comapIdentity y - D.e2 η *ᵥ comapIdentity x)) * D.e2 η := by
    rw [subIdentity, ofRealIdentity_2, ofRealIdentity_2, sub_sub_cancel, a.2]
  generalize comapIdentity y - D.e2 η *ᵥ comapIdentity x = m at n1 e
  generalize D.e2 η = g, D.e2 (-η) = g' at i1Impl i2Impl e ⊢
  have n2Impl : ∀ u, submoduleInProof_3 y I u → ad D.L ℂ m *ᵥ u = 0 := fun u w => (n1.colIdentity w).aevalIff t.1 2 (by push_cast; ring) (by norm_num)
  refine ⟨fun u w => ?_, fun u w => ?_⟩
  · rw [submoduleInProof_3, mulVec_mulVec, ← one_mul (D.ofRealIdentity_2 x), ← i1Impl, mul_assoc g', e, mul_assoc, mul_assoc, i2Impl, mul_one, ← mulVec_mulVec,
      sub_mulVec, n2Impl u w, sub_zero, w, mulVec_smul]
  · have toNNRealSubmodule : D.pm y * ad D.L ℂ m = ad D.L ℂ m * D.natDegreeNeEval_2 y := by
      have s := n1.shift
      have s2 : D.ofRealIdentity_2 y * (ad D.L ℂ m * D.ofRealIdentity_2 y) = _ := (mul_assoc _ _ _).symm.trans (congrArg (· * D.ofRealIdentity_2 y) s)
      simp only [Dt.pm, natDegreeNeEval_2, sq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, s, s2]
      module
    rw [show ad D.L ℂ m * D.natDegreeNeEval_2 y = 0 from ext_iff_mulVec.2 fun u => by
      rw [← mulVec_mulVec, n2Impl _ (submoduleInProof_178 t.1 u), zero_mulVec]] at toNNRealSubmodule
    have powBoundInProof_3 : D.pm y * g * D.ofRealIdentity_2 x = -I • (D.pm y * g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_sub, toNNRealSubmodule, sub_zero, (mulIdentity_354 t.1).2.1, smul_mul_assoc]
    have addLePow : D.pm y * g * D.pm x = D.pm y * g := by
      generalize D.pm y * g = G at powBoundInProof_3
      simp only [Dt.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, powBoundInProof_3, smul_mul_assoc]
      match_scalars
      linear_combination -I_mul_I
    rw [← mul_one (D.pm y), ← i2Impl, ← mul_assoc, ← addLePow, ← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_zero]

def subgroupEquiv (x : MatrixMvPolynomialCondition D.n ℝ) (c : FlipCondition D.n ℂ) (q η : MatrixMvPolynomialCondition D.n ℂ) : MatrixMvPolynomialCondition D.n ℂ := D.pm x *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (comapIdentity x - q + I • η)))

theorem top (h : submoduleInProof_3 x (-I) η) (t : D.subringInProof_7 η x y) (h1 : c * D.ofRealIdentity_2 y = D.ofRealIdentity_2 y * c) (h2 : c *ᵥ (comapIdentity y - q) = 0) :
    submoduleInProof_3 y I (c *ᵥ (comapIdentity x - q + I • η)) := by
  have n1 := t.2 ▸ submoduleInProof_178 t.1 (comapIdentity y - D.e2 η *ᵥ comapIdentity x)
  rw [show comapIdentity x - q + I • η = comapIdentity y - q - (comapIdentity y - D.e2 η *ᵥ comapIdentity x) by rw [comapIdentityIdentity_22 h]; abel, mulVec_sub c (comapIdentity y - q), h2,
    zero_sub]
  refine submoduleInProof_3.existsCharZeroIsAlgClosed ?_
  rw [submoduleInProof_3, mulVec_mulVec, ← h1, ← mulVec_mulVec, n1, mulVec_smul]

theorem bEqZero_3 {n : ℕ} {f : ℂ → MatrixMvPolynomialCondition n ℂ} (a b c d : MatrixMvPolynomialCondition n ℂ) (h : ∀ e, f e = a + e • b + e ^ 2 • c + e ^ 3 • d)
    (h' : ∀ i, deriv (fun e => f e i) 0 = 0) : b = 0 := funext fun i => by
  have : HasDerivAt (fun e : ℂ => a i + e * b i + e ^ 2 * c i + e ^ 3 * d i) _ 0 :=
    ((((hasDerivAt_id' 0).mul_const _).const_add _).fun_add ((hasDerivAt_pow 2 0).mul_const _)).fun_add
      ((hasDerivAt_pow 3 0).mul_const _)
  simpa using this.deriv.symm.trans (Eq.trans (by simp only [h]; rfl) (h' i))

theorem aevalEqPolynomial (hx : x ∈ D.X) (h : submoduleInProof_3 x (-I) η) (a : N.IsUnitCondition D (D.e2 η)) (t : D.subringInProof_7 η x y) (h1 : c * D.ofRealIdentity_2 y = D.ofRealIdentity_2 y * c)
    (h2 : c *ᵥ (comapIdentity y - q) = 0) (hΔ : submoduleInProof_3 x (-I) Δ) (h3 : ∀ i, deriv (fun e : ℂ => subgroupEquiv x c q (η + e • Δ) i) 0 = 0) :
    c *ᵥ (D.pm y *ᵥ Δ) = 0 := by
  obtain ⟨f1, f2⟩ := zMembership hx h a t
  have m1 := (hΔ.colIdentity (f1 _ (top h t h1 h2))).pm (by ring)
  have e : ∀ e : ℂ, subgroupEquiv x c q (η + e • Δ) = D.pm x *ᵥ (D.e2 ((-e) • Δ) *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (comapIdentity x - q + I • η)) +
      (e * I) • D.e2 (-η) *ᵥ (c *ᵥ Δ))) := fun e => by
    rw [subgroupEquiv, neg_add_rev, ← neg_smul, addEqMul_10 hx (hΔ.smul _) h.existsCharZeroIsAlgClosed, ← mulVec_mulVec, smul_add, ← add_assoc, smul_smul,
      mulVec_add c, mulVec_add (D.e2 (-η)), mulVec_smul, mulVec_smul, mul_comm I]
  replace f2 := f2 (c *ᵥ Δ)
  generalize D.e2 (-η) *ᵥ (c *ᵥ (comapIdentity x - q + I • η)) = m, D.e2 (-η) *ᵥ (c *ᵥ Δ) = k at m1 e f2
  have := bEqZero_3 (D.pm x *ᵥ m) (I • D.pm x *ᵥ k) ((2 : ℂ)⁻¹ • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ m)) -
    I • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ k)) ((2⁻¹ * I) • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ k))) (fun s => (e s).trans (by
      simp only [addIdentity_155, matrixMapSmulEq, smul_mulVec, mulVec_add, mulVec_smul, m1]
      module)) h3
  rw [mulVec_mulVec, show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec]
  exact f2 ((smul_eq_zero.1 this).resolve_left I_ne_zero)

section
variable {σ : Type} {n : ℕ} {f g : (σ → ℂ) → MatrixMvPolynomialCondition n ℂ}
def ElimSubmonoidCondition (f : (σ → ℂ) → MatrixMvPolynomialCondition n ℂ) : Prop := ∀ j, ∃ P, ∀ z, eval z P = f z j
theorem ElimSubmonoidCondition.const (a : MatrixMvPolynomialCondition n ℂ) : ElimSubmonoidCondition fun _ : σ → ℂ => a := fun j => ⟨C (a j), fun _ => MvPolynomial.eval_C _⟩
theorem ElimSubmonoidCondition.existsArithmeticAbelianHeights (e : Fin n → σ) : ElimSubmonoidCondition fun z => z ∘ e := fun j => ⟨X (e j), fun _ => MvPolynomial.eval_X _⟩
theorem ElimSubmonoidCondition.add (h : ElimSubmonoidCondition f) (h' : ElimSubmonoidCondition g) : ElimSubmonoidCondition fun z => f z + g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P + Q, fun z => by rw [map_add, a, b]; rfl⟩
theorem ElimSubmonoidCondition.intermediateFieldGt (h : ElimSubmonoidCondition f) (h' : ElimSubmonoidCondition g) : ElimSubmonoidCondition fun z => f z - g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P - Q, fun z => by rw [map_sub, a, b]; rfl⟩
theorem ElimSubmonoidCondition.smul (h : ElimSubmonoidCondition f) (c : ℂ) : ElimSubmonoidCondition fun z => c • f z := fun j =>
  (h j).elim fun P a => ⟨C c * P, fun z => by rw [map_mul, a, MvPolynomial.eval_C]; rfl⟩
theorem ElimSubmonoidCondition.mul {M : (σ → ℂ) → FlipCondition n ℂ} (h : ∀ i, ElimSubmonoidCondition fun z => M z i) (h' : ElimSubmonoidCondition f) : ElimSubmonoidCondition fun z => M z *ᵥ f z := fun i => by
  choose P a using h i
  choose Q b using h'
  exact ⟨∑ j, P j * Q j, fun z => by simp only [map_sum, map_mul, a, b]; rfl⟩
theorem ElimSubmonoidCondition.ad (L : LieLattice n) (h : ElimSubmonoidCondition f) (i : Fin n) : ElimSubmonoidCondition fun z => ad L ℂ (f z) i := fun j => by
  choose Q b using h
  exact ⟨∑ k, Q k * C (L.c k i j : ℂ), fun z => by simp [PureShimura.ad, b, Matrix.sum_apply]⟩
end

theorem subgroupEquivGt_3 {σ : Type} {M : (σ → ℂ) → FlipCondition D.n ℂ} {f : (σ → ℂ) → MatrixMvPolynomialCondition D.n ℂ} (x : MatrixMvPolynomialCondition D.n ℝ) (q : MatrixMvPolynomialCondition D.n ℂ)
    (h : ∀ i, ElimSubmonoidCondition fun z => M z i) (h' : ElimSubmonoidCondition f) : ElimSubmonoidCondition fun z => subgroupEquiv x (M z) q (f z) := by
  have a := ElimSubmonoidCondition.mul h ((ElimSubmonoidCondition.const (comapIdentity x - q)).add (h'.smul I))
  have b := ((ElimSubmonoidCondition.const 0).intermediateFieldGt h').ad D.L
  simp only [zero_sub] at b
  simp only [subgroupEquiv, addIdentity_155]
  exact ElimSubmonoidCondition.mul (fun _ => .const _) ((a.add (ElimSubmonoidCondition.mul b a)).add ((ElimSubmonoidCondition.mul b (ElimSubmonoidCondition.mul b a)).smul _))

theorem chartImpl (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    submoduleInProof_3 x (-I) (D.co x y) ∧ N.IsUnitCondition D (D.e2 (D.co x y)) ∧ D.subringInProof_7 (D.co x y) x y :=
  have h := ((ch D).1 x hx).2 y hy
  ⟨h.1 ▸ submoduleInProof_230 hx _, (auImpl D).1 _ (((auImpl D).2.2 x hx).2.1 _ h.1), h.2.1⟩

theorem linearIndependentIff (ta : SiegelModularVarieties.MvPolynomialSubmoduleCondition) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) : F.LieCastCondition := by
  intro D U U' N v y w hy hw rk finsuppStrictBound hvImpl hU hU' h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have b0Impl : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨⟨N', d⟩, a1, -, -, -, -, -, -, a2⟩ := addBound_3 D U' _ hU'
  obtain ⟨v', hv'⟩ := (a1 N').1 d
  have c := fun t ht => chartImpl ch auImpl x0 (hy.2.1 t ht)
  have c1 := fun t ht => castIdentity_10 (N := N') auImpl (hy.2.1 t ht) ((a2 N' v' hv' _ (hy.2.1 t ht)).2
    ((dimInProof_3 D U' _ hU').1 _ (h t ht).1).1)
  have c2 : ∀ t ∈ Metric.ball (0 : ℂ) 1, renameEqCoeff N' (v'.map Int.cast) *ᵥ (comapIdentity (y t) - comapIdentity (y 0)) = 0 := fun t ht =>
    (congrArg _ (funext fun i => (ofReal_sub _ _).symm)).trans (castEqZero hv' hU' (h t ht).1.2)
  have idealSpan := ElimSubmonoidCondition.existsArithmeticAbelianHeights (σ := Fin D.n × Fin D.n ⊕ Fin D.n) .inr
  choose subalgebraInProof_4 e0 using (ElimSubmonoidCondition.mul (fun i => .const (D.pm D.y₀ i)) idealSpan).intermediateFieldGt idealSpan
  choose E1Impl e1 using subgroupEquivGt_3 (M := fun z => renameEqCoeff N (of fun i j => z (Sum.inl (i, j)))) D.y₀ 0
    (fun i => (ElimSubmonoidCondition.const _).intermediateFieldGt (ElimSubmonoidCondition.existsArithmeticAbelianHeights fun j => Sum.inl (i, j))) idealSpan
  choose E2 e2 using subgroupEquivGt_3 (M := fun _ => renameEqCoeff N' (v'.map Int.cast)) D.y₀ (comapIdentity (y 0)) (fun _ => .const _) idealSpan
  obtain ⟨W, uniformPointsIffValuationSubring, IsOpenConvexCondition⟩ : ∃ W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ), Module.finrank ℂ W = Module.finrank ℂ ↥(D.slice U' (y 0) ⊓
      D.slice U (y 0)) ∧ ∀ Δ, D.pm D.y₀ *ᵥ Δ = Δ → D.pm (y 0) *ᵥ Δ ∈ D.slice U' (y 0) ⊓ D.slice U (y 0) → Δ ∈ W := by
    have i := invertibleOfIsUnitDet _ (((ch D).1 _ x0).2 _ hU.1).2.2.1.isUnit
    refine ⟨_, (toLinearEquiv' _ i).symm.finrank_map_eq _, fun Δ a b => ⟨_, b, (toLinearEquiv' _ i).symm_apply_eq.2 ?_⟩⟩
    change _ = (_ + _) *ᵥ Δ
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, sub_mulVec 1 (D.pm D.y₀), one_mulVec, a, sub_self, mulVec_zero,
      add_zero]
  rw [← uniformPointsIffValuationSubring]
  refine ta _ _ _ 1 (existsNeZeroInjective w) _ (Sum.elim subalgebraInProof_4 (Sum.elim E1Impl E2)) W hw hy.1 rk ?_ fun Δ k => ?_
  · rintro (i | i | i) t ht
    · exact (e0 i _).trans (congrFun (sub_eq_zero.2 (((ch D).1 _ x0).2 _ (hy.2.1 t ht)).1) i)
    · obtain ⟨k1Impl, k2Impl, k3⟩ := c t ht
      have k4 := congrArg (· *ᵥ comapIdentity D.y₀) (((((auImpl D).2.2 _ x0).2.2.2 _ _ k2Impl k3).2.2 (w t)).1 (h t ht).2).1
      have k5 := (submoduleComapIdentity D.y₀).pm (by ring)
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, k5, sub_zero, zero_mulVec,
        inv_eq_left_inv (mulEqOne_11 x0 k1Impl).1] at k4
      refine (e1 i _).trans (congrFun (show subgroupEquiv D.y₀ (renameEqCoeff N (w t)) 0 (D.co D.y₀ (y t)) = 0 from ?_) i)
      rw [subgroupEquiv, sub_zero, ← comapIdentityIdentity_22 k1Impl, renameEqCoeff, sub_mulVec, mulVec_sub, mulVec_sub, k4, sub_zero, smul_mulVec, one_mulVec,
        mulVec_smul, mulVec_mulVec (comapIdentity D.y₀), (mulEqOne_11 x0 k1Impl).1, one_mulVec, mulVec_smul, k5, smul_zero]
    · obtain ⟨k1Impl, k2Impl, k3⟩ := c t ht
      exact (e2 i _).trans (congrFun (((zMembership x0 k1Impl k2Impl k3).1 _ (top k1Impl k3 (c1 t ht) (c2 t ht))).pm rfl) i)
  obtain ⟨k1Impl, k2Impl, k3⟩ := c 0 b0Impl
  have d0 := sub_eq_zero.1 (bEqZero_3 (f := fun e => D.pm D.y₀ *ᵥ (D.co D.y₀ (y 0) + e • Δ) - (D.co D.y₀ (y 0) + e • Δ))
    (D.pm D.y₀ *ᵥ D.co D.y₀ (y 0) - D.co D.y₀ (y 0)) (D.pm D.y₀ *ᵥ Δ - Δ) 0 0
    (fun e => by rw [mulVec_add, mulVec_smul]; module) fun i => by
      have := k (.inl i)
      simp only [Sum.elim_inl, e0] at this
      exact this)
  have d1 : submoduleInProof_3 D.y₀ (-I) Δ := d0 ▸ submoduleInProof_230 x0 Δ
  refine IsOpenConvexCondition Δ d0 ⟨⟨integralBoundMembership_9 hv' (aevalEqPolynomial x0 k1Impl k2Impl k3 (c1 0 b0Impl) (c2 0 b0Impl) d1 fun i => ?_), _, rfl⟩, integralBoundMembership_9 hvImpl (aevalEqPolynomial (q := 0) x0 k1Impl k2Impl k3
    (castIdentity_10 auImpl hU.1 (finsuppStrictBound ▸ (h 0 b0Impl).2)) (by rw [sub_zero]; exact castEqZero hvImpl (submoduleSubmoduleIdentity hU) hU.2.2) d1 fun i => ?_), _, rfl⟩
  · have := k (.inr (.inr i))
    simp only [Sum.elim_inr, e2] at this
    exact this
  · have := k (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, e1] at this
    rw [← finsuppStrictBound]
    exact this

end PureShimura.SubmoduleCondition_4
