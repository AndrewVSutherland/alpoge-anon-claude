import P.PureShimuraVarieties.GeneralPosition.DecSmulEqZeroOfRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : LieLattice n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def HsImpl (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • fderivEqZero L y (e i)
variable (L) in
def y0Impl (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + matrixInProof_21 L y *ᵥ e j)
theorem MatrixDecData.coeffEqConstantCoeff (o : MatrixDecData L y e) (i : ι) : ad L ℝ (fderivEqZero L y (e i)) *ᵥ e i = e i := by
  rw [fderivEqZero, matrixMapSmulEq, smul_mulVec, o.sl2]; module
theorem MatrixDecData.coeffIdentity_3 (o : MatrixDecData L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (fderivEqZero L y (e i)) *ᵥ e j = 0 := by
  rw [fderivEqZero, matrixMapSmulEq, smul_mulVec, mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.mvPolynomialNeAeval i j).1, mulVecDotProductEq _ (e j),
    (o.mvPolynomialNeAeval j i).2 d.symm]
  simp
theorem MatrixDecData.hasDerivAtGtMul (o : MatrixDecData L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (HsImpl L y e τ) *ᵥ e j = τ j • e j := by
  rw [HsImpl, sumIdentity_2, sum_mulVec, sum_eq_single j (fun i _ d => by rw [matrixMapSmulEq, smul_mulVec, o.coeffIdentity_3 d, smul_zero]) (by simp), matrixMapSmulEq,
    smul_mulVec, o.coeffEqConstantCoeff]
variable (h : y ∈ pts L)
include h
theorem mulVecSumSumNegDistrib (τ : ι → ℝ) : PpImpl L y (HsImpl L y e τ) := by
  rw [PpImpl, HsImpl, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, mulVecSmulColIdentity h, smul_neg]
theorem matrixIdentity_1218 : matrixInProof_21 L y *ᵥ y0Impl L y e = y0Impl L y e := by
  simp only [y0Impl, mulVec_sub, matrixEqY, mulVec_sum, mulVec_add, sumIffAeval h, add_comm]
namespace MatrixDecData
variable (o : MatrixDecData L y e) (τ : ι → ℝ)
include o
theorem relIndexIdentity (j : ι) : ad L ℝ (HsImpl L y e τ) *ᵥ matrixInProof_21 L y *ᵥ e j = -τ j • matrixInProof_21 L y *ᵥ e j := (mulVecSumSumNegDistrib h τ).mulEqDiagonal_2 h (o.hasDerivAtGtMul τ j)
theorem rangeInclusionGen (i : ι) : ad L ℝ (y0Impl L y e) *ᵥ matrixInProof_21 L y *ᵥ e i = 0 := by
  rw [← matrixIdentity_1218 h, ← (matrixInProof_71 h.1).colIdentity, show ad L ℝ (y0Impl L y e) *ᵥ e i = 0 from o.sumMemSubmodule_2 i, mulVec_zero]
theorem canonicalHeights_2 : ad L ℝ (HsImpl L y e τ) *ᵥ y0Impl L y e = (0 : ℝ) • y0Impl L y e := by
  rw [mulVecDotProductEq, HsImpl, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [fderivEqZero, mulVec_smul, mulVec_smul, arithmeticEqMvPolynomial, o.rangeInclusionGen h, show ad L ℝ (y0Impl L y e) *ᵥ e i = 0 from o.sumMemSubmodule_2 i, valueEqZero]
  simp
theorem prodMemF (τ' : ι → ℝ) : ad L ℝ (HsImpl L y e τ) *ᵥ HsImpl L y e τ' = 0 := by
  nth_rw 2 [HsImpl]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [fderivEqZero, mulVec_smul, mulVec_smul, addIdentity_325 (o.hasDerivAtGtMul τ i) (o.relIndexIdentity h τ i)]; simp
theorem eNNRealIdentity (c : subalgebraValuationSubring (matrixInProof_17 L y) (ad L ℝ (HsImpl L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • y0Impl L y e + ∑ i, (f (τ i) • e i + f (-τ i) • matrixInProof_21 L y *ᵥ e i) := by
  rw [← c.eNNRealIdentity (o.canonicalHeights_2 h τ), y0Impl, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.eNNRealIdentity (o.hasDerivAtGtMul τ _), c.eNNRealIdentity (o.relIndexIdentity h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (HsImpl L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (mulVecSumSumNegDistrib h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.canonicalHeights_2 h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.hasDerivAtGtMul τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.relIndexIdentity h τ i⟩)))) k d
theorem oneLeFinrank (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (HsImpl L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((mulVecSumSumNegDistrib h τ).mulEqDiagonal_2 h k) fun q => d (by rw [← sumIffAeval h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (HsImpl L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) ((mulVecSumSumNegDistrib (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (addIdentity_325 k (addIdentity_325 k (addIdentity_325 k q))) d,
    o.oneLeFinrank h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem aevalEqZero_2 (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, matrixInProof_21 L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.hasDerivAtGtMul, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.relIndexIdentity h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem matrixPosDef_10 (t : ∀ i, |τ i| < 1) : (matrixInProof_17 L y * (1 - ad L ℝ (HsImpl L y e τ))).PosDef := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) ((mulVecSumSumNegDistrib (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.mulEqDiagonal_2 a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end MatrixDecData
omit h in
theorem expIdentity_7 {Q : Matrix (Fin n) (Fin n) ℝ} (c : subalgebraValuationSubring Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem expEqOne_4 (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem MatrixDecData.centerInvariant (o : MatrixDecData L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (HsImpl L y e τ)) *ᵥ exp (ad L ℝ (HsImpl L y e l)) *ᵥ y = (1 + ad L ℝ (HsImpl L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) ((mulVecSumSumNegDistrib (e := e) h l).sym h)
  have := o.eNNRealIdentity h l c 1
  rw [map_one, one_mulVec] at this
  rw [(expIdentity_7 c).1, o.eNNRealIdentity h, congrArg (1 + ad L ℝ (HsImpl L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.hasDerivAtGtMul, o.relIndexIdentity h, o.canonicalHeights_2 h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • matrixInProof_21 L y *ᵥ e i
theorem PpImpl.ex (p : PpImpl L y Y) : MvPolynomialIsHomogeneousCondition L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * matrixInProof_21 L y = matrixInProof_21 L y * exp (-ad L ℝ Y) ∧
    (matrixInProof_17 L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  rw [(expIdentity_7 c).1, (expIdentity_7 c).2]
  refine ⟨c.adjoinEqTop (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (matrixInProof_14 L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (matrixInProof_14 L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.mapDomainEqDegree c (fun _ _ _ k => p.mulEqDiagonal_2 h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.eNNRealIdentity (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.mapDomainEqDegree c (φ := (a + ·)) fun _ _ _ k' => addIdentity_325 k k', c.eNNRealIdentity k, matrixMapSmulEq, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem PpImpl.expMemPts (p : PpImpl L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ pts L := (p.ex h).1.pts (expEqOne_4 _) h
theorem aevalIff_3 (h' : y' ∈ pts L) : ∃ Y, PpImpl L y Y ∧ ∃ z ∈ pts L, matrixInProof_21 L z = matrixInProof_21 L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (matrixInProof_17 L y * (matrixInProof_21 L y' * matrixInProof_21 L y)).PosDef := by
    have := (matrixPosDef h').conjTranspose_mul_mul_same (B := matrixInProof_21 L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (matrixEqOne_6 h.1)))
    change ((matrixInProof_21 L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [matrixInProof_17]
    linear_combination (norm := noncomm_ring) matrixIdentity_114 h * matrixInProof_21 L y' * matrixInProof_21 L y
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (T := matrixInProof_21 L y' * matrixInProof_21 L y) (by
    have : (matrixInProof_17 L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (matrixInProof_17 L y)ᵀ = _ from (matrixPosDef h).1] at this)
  have psImpl : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.mulEqDiagonal_2 a m; aPosInProof (matrixPosDef h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := existsIsUnitTraceLinearMap h (δ := c.F f) (c.adjoinEqTop (f := (matrixInProof_14 L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ matrixInProof_14 L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.mapDomainEqDegree c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((matrixInProof_71 h'.1).mul (matrixInProof_71 h.1)).colIdentity, k, k', matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul],
        c.eNNRealIdentity k, matrixMapSmulEq, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (psImpl a m).ne' (psImpl x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : PpImpl L y Y := injectiveLieAlgebra h (by
    have := c.mapDomainEqDegree c (M := matrixInProof_21 L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, sumIffAeval h, eq_inv_smul_iff₀ (psImpl a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, sumIffAeval h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(matrixInProof_71 h.1).singleIdentity_3 (matrixEqOne_6 h.1), matrixMapNegEq, mul_assoc, this, ← mul_assoc, matrixEqOne_6 h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = matrixInProof_21 L y' * matrixInProof_21 L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (psImpl x w))).trans c.id
  have i := expEqOne_4 (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.fderivIdentity i).pts i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.fderivIdentity i).matrixInProof_21 i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * matrixInProof_21 L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    matrixInProof_21 L y * i' - exp (-ad L ℝ Y) * g * matrixInProof_21 L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * matrixInProof_21 L y' * matrixEqOne_6 h.1 * exp (ad L ℝ Y)
theorem PpImpl.sNeMass (p : PpImpl L y Y) (t : matrixInProof_21 L z = matrixInProof_21 L y) : matrixInProof_21 L y * matrixInProof_21 L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.matrixInProof_21 (expEqOne_4 _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, matrixEqOne_6 h.1, one_mul]
theorem zEqY (p : PpImpl L y Y) (p' : PpImpl L y Y') (t : matrixInProof_21 L z = matrixInProof_21 L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have s := (p.sNeMass h rfl).symm.trans (k ▸ p'.sNeMass h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.eNNRealIdentity w (Real.exp ∘ Neg.neg)
    rw [← (expIdentity_7 c).2] at w'
    refine (aPosInProof (matrixPosDef h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (expEqOne_4 (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (expEqOne_4 _), one_mulVec]

end PureShimura.L
