import P.PureShimuraVarieties.RootsAndWeights.ProductSubmodules

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L
variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {D F : Dt} {U W : CoeffConstantZeroCondition D.n}

theorem subringInProof_5.subringLinearMap (i : MatrixMvPolynomialCondition m ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n ℚ) (p : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition m ℚ) (a : ∀ x, p (i x) = x)
    (b : ∀ x y, ad L ℚ (i x) *ᵥ y = i (ad L' ℚ x *ᵥ p y)) (c : ∀ x y, p (ad L ℚ x *ᵥ y) = ad L' ℚ (p x) *ᵥ p y) :
    subringInProof_5 L L' (LinearMap.toMatrix' i) (LinearMap.toMatrix' p) := by
  refine ⟨ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, a, b, c, one_mulVec]
theorem subringInProof_5.hom {ι π} (s : subringInProof_5 D.L F.L ι π) (e : matrixInProof_4 π *ᵥ D.y₀ = F.y₀) : D.Hom F π := ⟨s.continuousLinearMapProj, fun y a => by
  have := hyConnectedComponentInMem (fun _ => (s.ofRealIdentity_3 ℝ).mvPolynomialEqAeval) a
  rwa [show mvPolynomialInProof_5 ℝ π *ᵥ D.y₀ = F.y₀ from e] at this⟩

variable (D) in
def IsComplToBilinCondition (U : CoeffConstantZeroCondition D.n) : Prop := ∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem IsComplToBilinCondition.tendstoGtCompletion (h : IsComplToBilinCondition D U) : ∃ W, IsComplToBilinCondition D W ∧ IsCompl U W := by
  have o : ∀ x, x ∈ (toBilin' (isKillingDistinct D.L ℚ)).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0 := fun x =>
    forall₂_congr fun u _ => by rw [← toBilin'_apply']
  refine ⟨(toBilin' (isKillingDistinct D.L ℚ)).orthogonal U, fun x y a => (o _).2 fun u b => ?_,
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y a => ?_).2 (Submodule.disjoint_def.2 fun x a b => ?_)⟩
  · exact neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq x u y).symm.trans ((o y).1 a _ (h x u b)))
  · rwa [toBilin'_apply', traceIdentityTraceMulCommEq, ← toBilin'_apply'] at a
  · by_contra z
    have i := submoduleMembership_3 (L := D.L) (U := ⊤) (V := U) (W := submoduleInProof_2 U) (fun x _ y a => submoduleMembership (h x y a)) D.y₀ yMemSubmodule
    have t : matrixInProof_21 D.L D.y₀ *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U := by
      rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem (submoduleMembership a) (Submodule.smul_mem _ _ (i _ (i _ (submoduleMembership a))))
    have k := submoduleIff (W := LinearMap.ker (toBilin' (isKillingDistinct D.L ℝ) (isAdicCompleteIdeal x))).2 (fun u c => by
      have : (((u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x : ℚ)) : ℝ) = 0 := by rw [(o x).1 b u c, Rat.cast_zero]
      rw [LinearMap.mem_ker, toBilin'_apply', traceIdentityTraceMulCommEq, ← this]
      simp [isKillingDistinct, isAdicCompleteIdeal, dotProduct, mulVec]) t
    have := D.mem.2.dotProduct_mulVec_pos (x := isAdicCompleteIdeal x) fun e => z (funext fun i => Rat.cast_eq_zero.1 (congrFun e i))
    rw [LinearMap.mem_ker, toBilin'_apply', mulVec_mulVec] at k
    rw [star_trivial, neg_mulVec, dotProduct_neg] at this
    exact this.ne' (neg_eq_zero.2 k)
theorem IsComplToBilinCondition.existsMvPolynomialIdeal (h : IsComplToBilinCondition D U) (h' : IsComplToBilinCondition D W) (c : IsCompl U W) : ∃ (F : Dt) (ι : Matrix (Fin D.n) (Fin F.n) ℚ), ∃ π,
    subringInProof_5 D.L F.L ι π ∧ matrixInProof_4 π *ᵥ D.y₀ = F.y₀ ∧ F.n = finrank ℚ U ∧ (∀ x ∈ U, ι *ᵥ π *ᵥ x = x) ∧ (∀ x ∈ W, π *ᵥ x = 0) ∧
      ∀ x, ι *ᵥ x ∈ U := by
  obtain ⟨L', e, he⟩ := existsFinrank (V := U) (LinearMap.mk₂ ℚ (fun x y : U => ⟨ad D.L ℚ x *ᵥ y, h _ _ y.2⟩)
    (fun x y z => Subtype.ext (by simp [addIdentity_2, add_mulVec])) (fun x y z => Subtype.ext (by simp [matrixMapSmulEq, smul_mulVec]))
    (fun x y z => Subtype.ext (by simp [mulVec_add])) fun x y z => Subtype.ext (by simp [mulVec_smul]))
    (fun x y => Subtype.ext (mulVecDotProductEq _ _)) fun x y z => Subtype.ext (sub_eq_of_eq_add (arithmeticEqMvPolynomial _ _ _))
  let q := U.projectionOnto W c
  have q1Impl : ∀ x : U, q x = x := Submodule.projectionOnto_apply_left c
  have q2Impl : ∀ x ∈ W, q x = 0 := fun x a => Submodule.projectionOnto_apply_right c ⟨x, a⟩
  have d : ∀ x, ∃ u : U, ∃ w ∈ W, u + w = x := fun x =>
    let ⟨u, a, w, b, e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    ⟨⟨u, a⟩, w, b, e⟩
  have z : ∀ u : U, ∀ y, ad D.L ℚ u *ᵥ y = ad D.L ℚ u *ᵥ q y := fun u y => by
    obtain ⟨v, w, a, rfl⟩ := d y
    rw [map_add, q1Impl, q2Impl w a, add_zero, mulVec_add, Submodule.disjoint_def.1 c.disjoint _
      (by rw [mulVecDotProductEq]; exact neg_mem (h _ _ u.2)) (h' u w a), add_zero]
  have s : subringInProof_5 D.L L' _ _ := subringInProof_5.subringLinearMap (U.subtype ∘ₗ e.symm.toLinearMap) (e.toLinearMap ∘ₗ q) (fun x => by simp [q1Impl]) (fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [← he, ← z]) fun x y => by
      obtain ⟨u, w, a, rfl⟩ := d x
      have : q (ad D.L ℚ w *ᵥ y) = 0 := q2Impl _ (by rw [mulVecDotProductEq]; exact neg_mem (h' _ _ a))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, map_add q, q1Impl, q2Impl w a, add_zero, addIdentity_2, add_mulVec, this]
      rw [z]
      exact congrArg e (q1Impl ⟨_, h _ _ (q y).2⟩)
  refine ⟨⟨_, L', _, (s.ofRealIdentity_3 ℝ).mvPolynomialEqAeval D.mem⟩, _, _, s, rfl, rfl, fun x a => ?_, fun x a => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp [q1Impl ⟨x, a⟩]
  · simp [q2Impl x a]
  · exact (e.symm x).2

theorem yEqZero_6 (hc : Lie.PtsBijOnCondition) (h : D.y₀ = 0) {y} (a : y ∈ D.X) : y = 0 := by
  obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y a
  rw [h, mulVec_zero]
theorem valueEqZero_660 (hc : Lie.PtsBijOnCondition) (N : ℕ) : ∀ D : Dt, D.n = N → ∃ S : Set (Σ F : Dt, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
    (∀ p ∈ S, Lie.SubmoduleColIdentityCondition p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
    ∀ x, (∀ p ∈ S, p.2 *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0 := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro D rfl
  by_cases z : D.y₀ = 0
  · exact ⟨∅, Set.finite_empty, fun _ a => a.elim, fun x _ y a => by rw [yEqZero_6 hc z a, valueEqZero, zero_mulVec]⟩
  by_cases s : Lie.SubmoduleColIdentityCondition D.L
  · refine ⟨{⟨D, 1⟩}, Set.finite_singleton _, ?_, fun x a y _ => ?_⟩
    · rintro _ rfl
      exact ⟨s, z, ⟨by simp, fun y a => by rwa [show (1 : FlipCondition D.n ℚ).map _ = _ from matrixEqOne, one_mulVec]⟩, fun x => ⟨x, one_mulVec x⟩⟩
    · rw [← one_mulVec x, a _ rfl, show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  have p : 0 < D.n := Nat.pos_of_ne_zero fun e => z (funext fun i => (Fin.cast e i).elim0)
  obtain ⟨U, hU⟩ := not_forall.1 fun a => s ⟨p, a⟩
  obtain ⟨i : IsComplToBilinCondition D U, hU⟩ := Classical.not_imp.1 hU
  obtain ⟨W, i', c⟩ := i.tendstoGtCompletion
  have key : ∀ U W, IsComplToBilinCondition D U → IsComplToBilinCondition D W → IsCompl U W → U ≠ ⊤ → ∃ S : Set (Σ F : Dt, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
      (∀ p ∈ S, Lie.SubmoduleColIdentityCondition p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
      ∀ u ∈ U, ∀ w ∈ W, (∀ p ∈ S, p.2 *ᵥ (u + w) = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal u = 0 := fun U W i i' c t => by
    obtain ⟨F, ι, π, s, e, f, a, b, -⟩ := i.existsMvPolynomialIdeal i' c
    obtain ⟨S, x1, x2Impl, powBoundInProof_2⟩ := ih F.n (f ▸ (Submodule.finrank_lt t).trans_eq (finrank_fin_fun ℚ)) F rfl
    refine ⟨(fun p => ⟨p.1, p.2 * π⟩) '' S, x1.image _, ?_, fun u hu w hw k y hy => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨y1Impl, y2, hRLeY, maxInProof⟩ := x2Impl p hp
      refine ⟨y1Impl, y2, ⟨s.continuousLinearMapProj.mul hRLeY.1, fun y hy => ?_⟩, fun x => ?_⟩
      · change matrixInProof_4 (p.2 * π) *ᵥ y ∈ _
        rw [mulIdentity_4, ← mulVec_mulVec]
        exact hRLeY.2 _ ((s.hom e).2 y hy)
      · obtain ⟨v, rfl⟩ := maxInProof x
        exact ⟨ι *ᵥ v, by rw [← mulVec_mulVec, s.productSubmodules]⟩
    · have := powBoundInProof_2 (π *ᵥ u) (fun p hp => by
        have := k _ ⟨p, hp, rfl⟩
        rwa [← mulVec_mulVec, mulVec_add π, b w hw, add_zero] at this) _ ((s.hom e).2 y hy)
      have t : ad D.L ℝ y * matrixInProof_4 ι = matrixInProof_4 ι * ad F.L ℝ (matrixInProof_4 π *ᵥ y) := (s.ofRealIdentity_3 ℝ).algebraicIndependentElim y
      rw [← a u hu, ← matrixIdentity_8, mulVec_mulVec, t, ← mulVec_mulVec]
      exact (congrArg _ this).trans (mulVec_zero _)
  obtain ⟨S, x1, x2Impl, powBoundInProof_2⟩ := key U W i i' c (not_or.1 hU).2
  obtain ⟨S', y1Impl, y2, hRLeY⟩ := key W U i' i c.symm fun e => (not_or.1 hU).1 (eq_bot_of_isCompl_top (e ▸ c))
  refine ⟨S ∪ S', x1.union y1Impl, fun p a => a.elim (x2Impl p) (y2 p), fun x a y b => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [addIdentity_26, mulVec_add, powBoundInProof_2 u hu w hw (fun p k => a p (.inl k)) y b,
    hRLeY w hw u hu (fun p k => add_comm u w ▸ a p (.inr k)) y b, add_zero]
theorem mulEqSubring (hc : Lie.PtsBijOnCondition) : MatrixLieCondition := fun D => by
  obtain ⟨S, a, b, c⟩ := valueEqZero_660 hc _ D rfl
  obtain ⟨m, f, -, rfl⟩ := a.fin_param
  refine ⟨m, fun j => (f j).1, fun j => (f j).2, fun j => ?_, fun x h => c x (Set.forall_mem_range.2 h)⟩
  obtain ⟨x, y, z, w⟩ := b _ ⟨j, rfl⟩
  exact ⟨x, y, z, by rw [Matrix.rank, LinearMap.range_eq_top (f := (f j).2.mulVecLin).2 w, finrank_top, finrank_fin_fun]⟩

structure DsImpl (D : Dt) (F : Fin m → Dt) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ) :
    Prop where
  smImpl : ∀ j, subringInProof_5 D.L (F j).L (ι j) (π j)
  sum : ∑ j, ι j * π j = 1
  killingFormEqZero : ∀ i j, j ≠ i → π i * ι j = 0
  y0Impl : ∀ j, matrixInProof_4 (π j) *ᵥ D.y₀ = (F j).y₀
section
variable {R : Type} [Field R] {k : Fin m → ℕ} {ι : ∀ j, Matrix (Fin n) (Fin (k j)) R} {π : ∀ j, Matrix (Fin (k j)) (Fin n) R}
theorem sumIdentity_131 (a : ∀ j, π j * ι j = 1) (b : ∀ i j, j ≠ i → π i * ι j = 0) (y : ∀ j, MatrixMvPolynomialCondition (k j) R) (i) :
    π i *ᵥ ∑ j, ι j *ᵥ y j = y i := by
  rw [mulVec_sum, Finset.sum_eq_single i (fun j _ d => by rw [mulVec_mulVec, b i j d, zero_mulVec]) (by simp),
    mulVec_mulVec, a, one_mulVec]
theorem supportEqOne (e : ∑ j, ι j * π j = 1) (y : MatrixMvPolynomialCondition n R) : ∑ j, ι j *ᵥ π j *ᵥ y = y := by
  simp only [mulVec_mulVec, ← sum_mulVec, e, one_mulVec]
theorem xEqY_27 (e : ∑ j, ι j * π j = 1) {x y : MatrixMvPolynomialCondition n R} (h : ∀ j, π j *ᵥ x = π j *ᵥ y) : x = y := by
  rw [← supportEqOne e x, ← supportEqOne e y]; simp only [h]
theorem xEqY_50 (e : ∑ j, ι j * π j = 1) {c : ℕ} {x y : Matrix (Fin n) (Fin c) R} (h : ∀ j, π j * x = π j * y) : x = y :=
  ext_of_mulVec_single fun _ => xEqY_27 e fun j => by rw [mulVec_mulVec, h, mulVec_mulVec]
end
theorem existsLinearMapAddIdentity (F : Fin m → Dt) : ∃ D ι π, DsImpl D F ι π := by
  obtain ⟨L, e, he⟩ := existsFinrank (V := ∀ j, MatrixMvPolynomialCondition (F j).n ℚ) (LinearMap.mk₂ ℚ (fun x y j => ad (F j).L ℚ (x j) *ᵥ y j)
    (fun x y z => funext fun j => by simp [addIdentity_2, add_mulVec]) (fun x y z => funext fun j => by simp [matrixMapSmulEq, smul_mulVec])
    (fun x y z => funext fun j => mulVec_add _ _ _) fun x y z => funext fun j => by simp [mulVec_smul])
    (fun x y => funext fun j => mulVecDotProductEq _ _) fun x y z => funext fun j => sub_eq_of_eq_add (arithmeticEqMvPolynomial _ _ _)
  let ι := fun j => LinearMap.toMatrix' (e.toLinearMap ∘ₗ LinearMap.single ℚ (fun j => MatrixMvPolynomialCondition (F j).n ℚ) j)
  let π := fun j => LinearMap.toMatrix' (LinearMap.proj (R := ℚ) (φ := fun j => MatrixMvPolynomialCondition (F j).n ℚ) j ∘ₗ e.symm.toLinearMap)
  have s : ∀ j, subringInProof_5 L (F j).L (ι j) (π j) := fun j => subringInProof_5.subringLinearMap _ _ (fun x => by simp) (fun x y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine (he _ _).symm.trans (congrArg e (funext fun i => ?_))
    by_cases d : i = j
    · subst d; simp
    · simp [Pi.single_eq_of_ne d, valueEqZero]) fun x y => by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [← he]
  have t : ∑ j, ι j * π j = 1 := ext_of_mulVec_single fun l => by
    obtain ⟨x, hx⟩ := e.surjective (Pi.single l 1)
    rw [← hx, one_mulVec, sum_mulVec]
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [← map_sum, Finset.univ_sum_single]
  have o : ∀ i j, j ≠ i → π i * ι j = 0 := fun i j d => ext_of_mulVec_single fun l => by
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    simp [Pi.single_eq_of_ne d.symm]
  have y := sumIdentity_131 (fun j => ((s j).ofRealIdentity_3 ℝ).one) (fun i j d => by rw [← mvPolynomialIdentity_15, o i j d, mvPolynomialEqZero_4]) fun j => (F j).y₀
  exact ⟨⟨_, L, _, yMemPts_3 (fun j => (s j).ofRealIdentity_3 ℝ) (by simp only [← mvPolynomialIdentity_15, ← mvPolynomialIdentity_51, t, mvPolynomialEqOne]) fun j => (y j).symm ▸ (F j).mem⟩,
    ι, π, s, t, o, y⟩
end PureShimura.Top.U
