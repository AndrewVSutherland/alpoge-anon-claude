import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.PolynomialMvPolynomial
set_option autoImplicit false

namespace CanonicalHeights.P.IsLeAddDivTheory
open MvPolynomial Matrix Filter
variable {ι σ T : Type} [Fintype ι]

theorem intermediateFieldGt (A : (ι → Q) →ₗ[Q] σ → Q) : ∃ S : MvPolynomial σ Q →ₐ[Q] MvPolynomial ι Q, (∀ P v, eval v (S P) = eval (A v) P) ∧ ∀ P n, P.IsHomogeneous n → (S P).IsHomogeneous n := by
  classical
  refine ⟨bind₁ fun j => ∑ i, C (A (fun k => if i = k then 1 else 0) j) * X i, fun P v => ?_, fun P n h => ?_⟩
  · refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (_root_.funext fun j => ?_))
    rw [A.pi_apply_eq_sum_univ v]
    simp [Finset.sum_apply, mul_comm]
  · have := h.aeval (fun j => ∑ i, (C (A (fun k => if i = k then 1 else 0) j) * X i : MvPolynomial ι Q)) fun j => IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X _ _).C_mul _
    rwa [one_mul] at this
theorem isHomogeneousIdentity (ε : ι ≃ σ) {e : ℕ} (p : subringInProof_4 e ι) : ∃ P : MvPolynomial σ Q, P.IsHomogeneous e ∧ ∀ y, aeval (y ∘ ε.symm) P = p ⬝ᵥ optionEquivLeftEqZero e y := by
  obtain ⟨P, a, b⟩ := SubmoduleCondition.aevalIdentity_20 (SubmoduleCondition.gMemIdeal Q ε) (SubmoduleCondition.isHomogeneousInProof_46 ε) p fun a => ⟨p a, rfl⟩
  exact ⟨P, a, fun y => (b _).trans (congrArg (p ⬝ᵥ ·) (_root_.funext fun w => SubmoduleCondition.aevalEqProd_5 ε w y))⟩
omit [Fintype ι] in
theorem mvPolynomialEqAlgebraMap_6 (e : ℕ) (c : Q) (y : ι → Q) : optionEquivLeftEqZero e (c • y) = c ^ e • optionEquivLeftEqZero e y := by
  ext w
  simp [optionEquivLeftEqZero, Finset.prod_mul_distrib]
theorem existsEncArr (hk : YPairCondition) [Fintype σ] (ε : σ ≃ ι) (v : ι → Q) : ht (v ∘ ε) = ht v :=
  le_antisymm ((hk ι σ v _).2.2.2.2.2.1 fun j => .inr ⟨ε j, 1, .one, (one_mul _).symm⟩) ((hk σ ι _ v).2.2.2.2.2.1 fun j => .inr ⟨ε.symm j, 1, .one, by simp⟩)
theorem natDegreeNeEval (hk : YPairCondition) [Fintype σ] (A : (ι → Q) →ₗ[Q] σ → Q) : ∃ C, ∀ v, ht (A v) ≤ ht v + C := by
  classical
  refine ⟨ht (fun p : σ × ι => LinearMap.toMatrix' A p.1 p.2) + Real.log (Fintype.card ι), fun v => ?_⟩
  have := (hk ι σ v 0).2.2.2.2.2.2.2 (LinearMap.toMatrix' A)
  rw [LinearMap.toMatrix'_mulVec] at this
  linarith

variable [Fintype σ] (A : (ι → Q) ≃ₗ[Q] σ → Q) {x : T → ι → Q}
theorem mNePolynomial (h : addSubmonoidInProof x) : addSubmonoidInProof (A ∘ x) := by
  obtain ⟨S, s1, s2⟩ := intermediateFieldGt A.toLinearMap
  obtain ⟨S', t1, t2⟩ := intermediateFieldGt A.symm.toLinearMap
  have v : ∀ P, AevalNormCondition (A ∘ x) P ↔ AevalNormCondition x (S P) := fun P => forall₂_congr fun a c => by rw [s1, map_smul]; rfl
  refine ⟨fun P P' o => ?_, fun P o o' => MvPolynomial.funext fun z => ?_, fun P P' n c oneMemPow powBoundInProof oneBound => ?_⟩
  · simp only [v, map_mul] at o ⊢
    exact h.vanishingIdealEqIdeal _ _ o
  · have := s1 P (A.symm z)
    rw [h.lin _ ((v P).1 o) (s2 _ _ o'), map_zero] at this
    rw [map_zero, this]
    exact congrArg (eval · P) (A.apply_symm_apply z).symm
  · simp only [v, map_add, map_pow, map_sum, map_mul] at oneMemPow oneBound
    obtain ⟨L, a, b⟩ := h.inlEqMvPolynomial _ _ n (fun i => S (c i)) oneMemPow (fun i => s2 _ _ (powBoundInProof i)) oneBound
    refine ⟨S' L, t2 _ _ a, (v _).2 fun z c => ?_⟩
    have e : eval (c • x z) (S (S' L)) = eval (c • x z) L := (s1 _ _).trans ((t1 _ _).trans (congrArg (eval · L) (A.symm_apply_apply _)))
    have := b z c
    simp only [map_sub, map_mul, e] at this ⊢
    exact this
theorem aevalEqRange {β : ℕ} (h : CutOutInWeightImpl β x) (o : T) (z : σ → Q) (hz : ∀ P, AevalNormCondition (A ∘ x) P → P.IsHomogeneous β → eval z P = 0) : ∃ a, ∃ c : Q, z = c • A (x a) := by
  by_cases z0 : z = 0
  · exact ⟨o, 0, z0.trans (zero_smul _ _).symm⟩
  obtain ⟨S, s1, s2⟩ := intermediateFieldGt A.symm.toLinearMap
  obtain ⟨a, c, -, e⟩ := h (A.symm z) (A.symm.map_ne_zero_iff.2 z0) fun p hp => by
    obtain ⟨P, a, b⟩ := isHomogeneousIdentity (.refl ι) p
    refine (b _).symm.trans ((s1 P z).symm.trans (hz _ (fun t c => (s1 _ _).trans ((b _).trans ?_)) (s2 _ _ a)))
    rw [map_smul, mvPolynomialEqAlgebraMap_6, dotProduct_smul]
    exact smul_eq_zero_of_right _ ((congrArg (p ⬝ᵥ optionEquivLeftEqZero β ·) (A.symm_apply_apply _)).trans (hp t))
  exact ⟨a, c, by rw [← map_smul, ← e, A.apply_symm_apply]⟩
omit [Fintype σ] in
theorem den (ne : ∀ a, x a ≠ 0) {G e : ℕ} {S : Set T} (h : ∀ b, b ∈ rowInProof_2 G x S) {H : MvPolynomial σ Q} (he : e ≤ G) (hH : H.IsHomogeneous e) (v : ∀ a ∈ S, eval (A (x a)) H = 0) (b : T) :
    eval (A (x b)) H = 0 := by
  obtain ⟨W, s1, s2⟩ := intermediateFieldGt A.toLinearMap
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne b)
  have : Nonempty ι := ⟨i⟩
  have ho := (s2 _ _ hH).mul (isHomogeneous_X_pow i (G - e))
  rw [Nat.add_sub_cancel' he] at ho
  obtain ⟨p, -, hp⟩ := SubmoduleCondition.aevalEqProd_2 Q (.refl ι) ho
  have k : ∀ a, p ⬝ᵥ optionEquivLeftEqZero G (x a) = eval (A (x a)) H * x a i ^ (G - e) := fun a => (hp (x a)).symm.trans (by
    show eval (x a) _ = _
    rw [map_mul, s1, map_pow, eval_X]
    rfl)
  exact (mul_eq_zero.1 ((k b).symm.trans (h b p fun a o => by rw [k, v a o, zero_mul]))).resolve_right (pow_ne_zero _ hi)

variable [AddCommGroup T]
omit [Fintype σ] in
theorem existsMvPolynomialIdeal (ε : ι ≃ σ) {y : T → ι → Q} {k : intermediateFieldAlgebraicNumbers_2} {F : Matrix ι (Fin 4 → ι) Q} (AlgebraicIndependentCardCondition : ∀ i, subalgebraInProof k (F i)) (hF : ∀ a, IdealIndRenameBindData (F *ᵥ optionEquivLeftEqZero 4 (y a)) (y (2 • a))) :
    ∃ F' : σ → MvPolynomial σ Q, (∀ j, (F' j).IsHomogeneous 4) ∧ (∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, (fun j => aeval (c • y a ∘ ε.symm) (F' j)) = (c ^ 4 * c') • y (2 • a) ∘ ε.symm) ∧
      ∀ z, subalgebraInProof k z → subalgebraInProof k fun j => aeval z (F' j) := by
  choose F' h1 h2 using fun j => isHomogeneousIdentity ε (F (ε.symm j))
  refine ⟨F', h1, fun a => (hF a).imp fun c' o => ⟨o.1, fun c => _root_.funext fun j => (h2 j (c • y a)).trans ?_⟩, fun z hz j => ?_⟩
  · rw [mvPolynomialEqAlgebraMap_6, dotProduct_smul, mul_smul]
    exact congrArg (c ^ 4 • ·) (congrFun o.2 (ε.symm j))
  · have := h2 j (z ∘ ε)
    rw [Function.comp_assoc, ε.self_comp_symm, Function.comp_id] at this
    show aeval z (F' j) ∈ k
    rw [this]
    exact sum_mem fun w _ => mul_mem (AlgebraicIndependentCardCondition _ w) (prod_mem fun s _ => hz _)

theorem idealInProof (hk : YPairCondition) (ql : IsOfFinAddOrderSubmoduleCondition) (fderivGt : arithmeticAbelianHeights_3 (ht ∘ x)) {U : ℝ} (up : ∀ a, ht (x a) ≤ subringMonomial (ht ∘ x) a + U) {f : (σ → Q) → σ → Q}
    (hf : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, f (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a))) (a : T) {c : Q} (c0 : c ≠ 0) (l : ℕ) (ω : ℝ) :
    (∃ C : ℝ, ∀ n, l * ht (f^[n] (c • A (x a))) ≤ ω * (4 : ℕ) ^ n + C) ↔ l * subringMonomial (ht ∘ x) a ≤ ω := by
  have it : ∀ n, IdealIndRenameBindData (f^[n] (c • A (x a))) (A (x (2 ^ n • a))) := fun n => by
    induction n with
    | zero => exact ⟨c, c0, by simp⟩
    | succ n ih =>
      obtain ⟨d, d0, e⟩ := ih
      obtain ⟨c', c1, e'⟩ := hf (2 ^ n • a)
      exact ⟨_, mul_ne_zero (pow_ne_zero 4 d0) c1, by rw [Function.iterate_succ_apply', e, e', pow_succ' 2 n, mul_smul 2]⟩
  have e : ∀ n, ht (f^[n] (c • A (x a))) = ht (A (x (2 ^ n • a))) := fun n => (hk σ σ _ 0).2.1 _ (it n)
  obtain ⟨C, hC⟩ := natDegreeNeEval hk A.toLinearMap
  obtain ⟨C', hC'⟩ := natDegreeNeEval hk A.symm.toLinearMap
  have analyticAtInProof : (0 : ℝ) ≤ l := l.cast_nonneg
  have p : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ) ^ 2 = ((4 : ℕ) : ℝ) ^ n := fun n => by
    rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [e]
  refine ⟨fun ⟨B, h⟩ => ?_, fun h => ⟨l * (U + C), fun n => ?_⟩⟩
  · have t := (tendsto_const_nhds (x := B + l * C')).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < (4 : ℕ) by norm_num))
    refine (le_of_tendsto_of_tendsto' (((fderivGt.1 a).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul (l : ℝ)) (t.const_add ω) fun n => ?_).trans_eq (add_zero ω)
    have u : ht (x (2 ^ n • a)) ≤ ht (A (x (2 ^ n • a))) + C' := (congrArg ht (A.symm_apply_apply _)).symm.trans_le (hC' _)
    show l * (ht (x (2 ^ n • a)) / ((2 ^ n : ℕ) : ℝ) ^ 2) ≤ _
    rw [p, ← mul_div_assoc, add_div' _ _ _ (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith [h n, mul_le_mul_of_nonneg_left u analyticAtInProof]) (by positivity)
  · have q := (ql T _ fderivGt.2).1 (2 ^ n : ℕ) a
    rw [natCast_zsmul, Int.cast_natCast, p] at q
    have u : ht (A (x (2 ^ n • a))) ≤ ((4 : ℕ) : ℝ) ^ n * subringMonomial (ht ∘ x) a + U + C := (hC _).trans (add_le_add ((up _).trans_eq (by rw [q])) le_rfl)
    linarith [mul_le_mul_of_nonneg_left u analyticAtInProof, mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ) ^ n by positivity)]

omit [AddCommGroup T] in
theorem pNeNatDegree_2 (hk : YPairCondition) [DecidableEq σ] (ε : ι ≃ σ) {u : Matrix σ σ Q} (h : u.det ≠ 0) : ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q, ∀ v (c : Q), c ≠ 0 → ht (g' v) = ht (u *ᵥ (c • A v)) :=
  ⟨A.trans ((Matrix.toLinearEquiv' u (invertibleOfIsUnitDet u h.isUnit)).trans (LinearEquiv.funCongrLeft Q Q ε)), fun v c c0 =>
    (existsEncArr hk ε (u *ᵥ A v)).trans ((hk σ σ _ 0).2.1 _ ⟨c, c0, mulVec_smul _ _ _⟩).symm⟩
theorem ackMembership (K : Type) [Field K] [NumberField K] {ω : ℝ} (h : Module.finrank ℚ K + Real.log |(NumberField.discr K : ℝ)| ≤ ω) : 1 ≤ ω := by
  have a : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have b : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  linarith

end CanonicalHeights.P.IsLeAddDivTheory
