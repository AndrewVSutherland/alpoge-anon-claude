import P.InvariantKernelsAndNorms.RootOfUnityAverages.PowLeMatrix
import P.InvariantKernelsAndNorms.RootOfUnityAverages.IsHermitianConjTransposeEq
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.E
open Matrix Complex PureShimura.L Metric Filter Topology
open NormedSpace (exp)
open GaloisActionOnPoints.PosSemidefTraceSmulTheory (aMemIntermediateField oneLeFinrank eeImpl atTopElim)
variable {n : ℕ} {D : Dt} {y b Y : MatrixMvPolynomialCondition D.n ℝ} {U : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)}
theorem expIdentity_154 {A : FlipCondition n ℝ} {v : MatrixMvPolynomialCondition n ℝ} (h : A *ᵥ A *ᵥ v = -v) : exp ((Real.pi / 2) • A) *ᵥ v = A *ᵥ v := by
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => (((Real.hasDerivAt_sin t).fun_mul (AutomorphicForms.G.hasDerivAtGtNormedSpace A u v t)).fun_add ((Real.hasDerivAt_cos t).fun_mul
    (AutomorphicForms.G.hasDerivAtGtNormedSpace A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [h, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) (Real.pi / 2) 0
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u]
  linarith
def intermediateFieldAlgebraicClosure (U : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)) (A : FlipCondition n ℝ) : Prop := ∀ x ∈ U, A *ᵥ x ∈ U
variable (D) in
def mulEqDiagonal (U : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) where
  carrier := {u | intermediateFieldAlgebraicClosure U (ad D.L ℝ u)}
  add_mem' a b x m := by rw [addIdentity_2, add_mulVec]; exact add_mem (a x m) (b x m)
  zero_mem' x _ := by rw [valueEqZero, zero_mulVec]; exact zero_mem _
  smul_mem' c _ a x m := by rw [matrixMapSmulEq, smul_mulVec]; exact U.smul_mem c (a x m)
variable (h : y ∈ pts D.L)
include h
theorem yMembership_33 (p : PpImpl D.L y Y) (k : intermediateFieldAlgebraicClosure U (matrixInProof_21 D.L y * matrixInProof_21 D.L (oneLeFinrank D.L y Y))) : Y ∈ mulEqDiagonal D U := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have := aMemIntermediateField h p c 1
  rw [one_smul] at this
  rw [this, ← mul_assoc, matrixEqOne_6 h.1, one_mul] at k
  obtain ⟨d⟩ := mulEqOneCommMatrix (matrixPosDef h) (c.sym (eeImpl 1))
  have e : d.F (fun a => Real.log a / -2) = ad D.L ℝ Y := c.ext' fun a _ v hvImpl => by
    rw [d.eNNRealIdentity (c.eNNRealIdentity hvImpl _), eeImpl, Real.log_exp, hvImpl]
    congr 1
    ring
  exact fun x m => e ▸ d.adjoinLeSubmodule k _ x m
theorem starIdentity (gp : ∀ x, N.IsUnitCondition D (exp (ad D.L ℝ x))) (m : b ∈ fromBlocksIdentity D.L y) (m' : ad D.L ℝ y *ᵥ b ∈ fromBlocksIdentity D.L y)
    (k : intermediateFieldAlgebraicClosure U (matrixInProof_21 D.L y * matrixInProof_21 D.L (primrecGtUnpair_2 D.L y b))) (k' : intermediateFieldAlgebraicClosure U (matrixInProof_21 D.L y * matrixInProof_21 D.L (primrecGtUnpair_2 D.L y (ad D.L ℝ y *ᵥ b)))) :
    ad D.L ℝ y *ᵥ b ∈ mulEqDiagonal D U := by
  obtain ⟨Y, p, e, z⟩ := expIdentity_27 h m
  obtain ⟨u, a⟩ := gp ((Real.pi / 2) • y)
  have r1 : ∀ v, PpImpl D.L y v → exp (ad D.L ℝ ((Real.pi / 2) • y)) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v q => by
    rw [matrixMapSmulEq, expIdentity_154 (iffMatrixAddMulVec.1 q)]
  have tendstoGtAtTop : exp (ad D.L ℝ ((Real.pi / 2) • y)) *ᵥ y = y := by
    have : ad D.L ℝ ((Real.pi / 2) • y) *ᵥ y = 0 := by rw [matrixMapSmulEq, smul_mulVec, valueEqZero_5, smul_zero]
    rw [AutomorphicForms.G.cardGtSum (by rw [this, mulVec_zero]), this, add_zero]
  generalize exp (ad D.L ℝ ((Real.pi / 2) • y)) = R at u a r1 tendstoGtAtTop
  have i := mul_nonsing_inv R u
  have i' := nonsing_inv_mul R u
  have submatrixInProof : R *ᵥ primrecGtUnpair_2 D.L y b = primrecGtUnpair_2 D.L y (ad D.L ℝ y *ᵥ b) := (evalIff_5 m').2 (by
    have := congrArg (R *ᵥ ·) ((evalIff_5 m).1 (rfl : primrecGtUnpair_2 D.L y b = _))
    simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, MvPolynomialIsHomogeneousCondition.colIdentity a, tendstoGtAtTop, r1 b m.1] using this)
  have s1 := yMembership_33 h p (show intermediateFieldAlgebraicClosure U (_ * matrixInProof_21 D.L (exp _ *ᵥ y)) from e ▸ k)
  have s2 := yMembership_33 (U := U.comap R.mulVecLin) h p fun x w => by
    have := k' _ w
    rw [← submatrixInProof, MvPolynomialIsHomogeneousCondition.matrixInProof_21 a i, show matrixInProof_21 D.L y = R * matrixInProof_21 D.L y * R⁻¹ from (congrArg _ tendstoGtAtTop.symm).trans (MvPolynomialIsHomogeneousCondition.matrixInProof_21 a i), mulVecLin_apply, e] at this
    simpa only [← mulVec_mulVec, mulVec_mulVec _ R⁻¹ R, i', one_mulVec, Submodule.mem_comap, mulVecLin_apply, oneLeFinrank] using this
  have s3Impl : ad D.L ℝ y *ᵥ Y ∈ mulEqDiagonal D U := fun x w => by
    have := s2 (R⁻¹ *ᵥ x) (show R *ᵥ _ ∈ U by rwa [mulVec_mulVec, i, one_mulVec])
    rwa [Submodule.mem_comap, mulVecLin_apply, MvPolynomialIsHomogeneousCondition.colIdentity a, r1 Y p, mulVec_mulVec _ R, i, one_mulVec] at this
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have g := (gp Y).2
  have t := (evalIff_5 m).1 e.symm
  rw [← c.id, c.exp, Function.comp_id] at t g
  have t' : c.F (Real.exp + 1) *ᵥ ad D.L ℝ b *ᵥ y = c.F (Real.exp - 1) *ᵥ y := by
    rw [map_add, map_sub, map_one, add_mulVec, MvPolynomialIsHomogeneousCondition.colIdentity g, c.eNNRealIdentity (a := 0) (by rw [z, zero_smul]), Real.exp_zero, one_smul]
    simp only [sub_mulVec, add_mulVec, one_mulVec] at t ⊢
    linear_combination -t
  have := c.adjoinLeSubmodule (U := mulEqDiagonal D U) (fun u w x o => by
    rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (s1 _ (w x o)) (w _ (s1 x o)))
      (fun a => (Real.exp a + 1)⁻¹ * ((Real.exp a - 1) / a)) _ s3Impl
  rwa [mulVecDotProductEq y Y, mulVec_neg, ← congrArg (· *ᵥ y) c.id, mulVec_mulVec, ← map_mul, show _ * id = (fun a => (Real.exp a + 1)⁻¹) *
    (Real.exp - 1) from funext fun a => by by_cases o : a = 0 <;> simp [o, mul_assoc], map_mul, ← mulVec_mulVec, ← t', mulVec_mulVec,
    ← map_mul, show (fun a => (Real.exp a + 1)⁻¹) * (Real.exp + 1) = 1 from
      funext fun a => inv_mul_cancel₀ (add_pos (Real.exp_pos a) one_pos).ne', map_one, one_mulVec, ← mulVecDotProductEq] at this
omit h
theorem sumBound_174 {X ι : Type} [TopologicalSpace X] [Fintype ι] {K : Set X} (c : IsCompact K) {l : ι → X → ℝ}
    (h : ∀ p, ContinuousOn (l p) K) (s : ∀ x ∈ K, 0 < ∑ p, l p x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, δ ≤ ∑ p, l p x ∧ ∀ p, δ * |l p x| ≤ 1 := by
  obtain ⟨a, a0, ha⟩ := c.exists_forall_le' (continuousOn_finset_sum _ fun p _ => h p) s
  obtain ⟨b, b0Impl, hb⟩ := c.exists_forall_le' (f := fun x => (1 + ∑ p, |l p x|)⁻¹) (a := 0) ((continuousOn_const.add
    (continuousOn_finset_sum _ fun p _ => (h p).abs)).inv₀ fun x _ => (by positivity : 0 < 1 + ∑ p, |l p x|).ne') fun x _ => by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min a0 b0Impl)] with δ m x k
  refine ⟨(m.2.le.trans (min_le_left _ _)).trans (ha x k), fun p => (mul_le_mul ((m.2.le.trans (min_le_right _ _)).trans (hb x k))
    ((Finset.single_le_sum (f := fun p => |l p x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans (le_add_of_nonneg_left
      zero_le_one)) (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))⟩
theorem ackBound {ι : Type} [Fintype ι] {l : ι → ℝ} {δ N : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (c : (Fintype.card ι : ℝ) = N) (s : δ ≤ ∑ p, l p)
    (b : ∀ p, δ * |l p| ≤ 1) : ∑ p, Real.exp (l p * -(δ ^ 3 / (2 * (N + 1)))) ≤ (1 - δ ^ 4 / (2 * (N + 1)) ^ 2) * N := by
  have inlInr_2 : 0 ≤ N := c ▸ Nat.cast_nonneg _
  obtain ⟨ε, e0, e1, e⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * (N + 1) * ε = 1 ∧ ε = (2 * (N + 1))⁻¹ := ⟨_, by positivity, mul_inv_cancel₀ (by positivity), rfl⟩
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← e]
  have k : ∀ p, |l p * -(δ ^ 3 * ε)| ≤ δ ^ 2 * ε := fun p => by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < δ ^ 3 * ε)]
    nlinarith [mul_le_mul_of_nonneg_right (b p) (by positivity : 0 ≤ δ ^ 2 * ε)]
  have t := Finset.sum_le_sum (s := Finset.univ) fun p _ => ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ((k p).trans
    (mul_le_one₀ (pow_le_one₀ d0.le d1) e0.le (by nlinarith))))).trans (sq_abs (l p * _) ▸ pow_le_pow_left₀ (abs_nonneg _) (k p) 2)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c] at t
  have u : δ ^ 4 * ε * (2 * (N + 1) * ε) = δ ^ 4 * ε := by rw [e1, mul_one]
  nlinarith [mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ δ ^ 3 * ε), (by positivity : 0 ≤ δ ^ 4 * ε ^ 2)]
theorem posDefInProof_7 {j : ℕ} {Q : FlipCondition n ℝ} (q : Q.PosDef) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) : (Bᵀ * Q * B).PosDef :=
  q.conjTranspose_mul_mul_same (injectiveMulVec_4 B r)
theorem isMaximalIffAlgebraMap : IsFieldAdjoinCondition_2 := fun gp rowIdentity D t P hI hW hP pc c d β χ ch => by
  have h := D.mem
  have auImpl := fun x => ((gp D).2.2.1 _ ((gp D).2.1 x)).1.1
  let ρ : (Fin d → ℂ) →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ fromBlocksIdentity D.L D.y₀ ∧ χ a = primrecGtUnpair_2 D.L D.y₀ (ρ a) ∧ ρ (I • a) = -(ad D.L ℝ D.y₀ *ᵥ ρ a) := fun a m => by
    obtain ⟨b, k, e⟩ := (isClosedIdentity h).1.le (ch.pt a m).1.1
    have t := (ch.pt a m).2.1
    rw [← e, lieIdentity h k] at t
    have r : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (lieEqB _ b)
    refine ⟨r ▸ k, r ▸ e.symm, funext fun i => ?_⟩
    rw [r, show ρ (I • a) i = re ((I • β a) i) from congrArg (fun v => re (v i)) (β.map_smul I a), ← t]
    simp [Lie.xiImpl, comapIdentity, Lie.colIdentity]
  have pXImpl := fun a m => matrixPosDef (yMemPts (ch.pt a m).1.1)
  have ms : ∀ (i : Fin d) (m : ℕ) (ζ : ℂ), ‖ζ‖ = 2⁻¹ → Pi.single i (I ^ m * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i m ζ e => by
    rw [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e]; norm_num
  let K := fun j => {z : ℂ × Matrix (Fin j) (Fin D.n) ℝ | ‖z.1‖ = 2⁻¹ ∧ z.2 * D.summableGtExp D.y₀ * z.2ᵀ = 1 ∧ z.2 * isKillingDistinct D.L ℝ * z.2ᵀ = 0 ∧
    P * z.2ᵀ = z.2ᵀ * (z.2 * D.summableGtExp D.y₀ * (P * z.2ᵀ)) ∧ (1 - z.2 * D.summableGtExp D.y₀ * (P * z.2ᵀ)).det = 0}
  have rk : ∀ j, ∀ z ∈ K j, z.2ᵀ.rank = j := fun j z k => (rank_le_width _).antisymm
    (by simpa [k.2.1] using rank_mul_le_right (z.2 * D.summableGtExp D.y₀) z.2ᵀ)
  have toXInProof : ∀ j, IsCompact (K j) := fun j => ((isCompact_sphere (0 : ℂ) 2⁻¹).prod (show IsCompact (_ : Set (Matrix (Fin j) (Fin D.n) ℝ))
    from isCompact_univ_pi fun _ => existsValuationSubringAlgebraMap (matrixPosDef h) 1 (S := {x | x ⬝ᵥ D.summableGtExp D.y₀ *ᵥ x = 1}) (isClosed_eq (by fun_prop) continuous_const)
      fun _ => Eq.le)).of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop)
        continuous_const).inter ((isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_eq (by fun_prop) continuous_const))))) fun z k => ⟨mem_sphere_zero_iff_norm.2 k.1, fun i _ =>
            (dotProduct_mulVec _ _ _).trans ((congrFun₂ k.2.1 i i).trans (one_apply_eq i))⟩
  let l := fun j (p : Fin d × Fin 4) (z : ℂ × Matrix (Fin j) (Fin D.n) ℝ) =>
    Real.log (valuationLtOne (D.summableGtExp (χ (Pi.single p.1 (I ^ p.2.1 * z.1)))) z.2ᵀ)
  have hContinuousOnIdentity_13 : ContinuousOn χ (ball 0 1) := ContinuousOn.congr (fun a m => ((continuousAtInProof_3 (hb a m).1).comp
    ρ.continuous_of_finiteDimensional.continuousAt).continuousWithinAt) fun a m => (hb a m).2.1
  have cg : ∀ j, Continuous fun w : MatrixMvPolynomialCondition D.n ℝ × Matrix (Fin j) (Fin D.n) ℝ => valuationLtOne (D.summableGtExp w.1) w.2ᵀ := fun j => by
    unfold valuationLtOne Dt.summableGtExp; fun_prop
  have cl : ∀ j p, ContinuousOn (l j p) (K j) := fun j p => ((cg j).comp_continuousOn ((hContinuousOnIdentity_13.comp
    ((continuous_single p.1).comp (continuous_const.mul continuous_fst)).continuousOn fun z k => ms _ _ _ k.1).prodMk
      continuousOn_snd)).log fun z k => (posDefInProof_7 (pXImpl _ (ms _ _ _ k.1)) (rk j z k)).det_pos.ne'
  have psImpl : ∀ j, ∀ z ∈ K j, 0 < ∑ p, l j p z := fun j z k => not_le.1 fun le => by
    have r := rk j z k
    obtain ⟨ζ, B⟩ := z
    obtain ⟨k1Impl, k2Impl, k3, k4, k5⟩ := k
    let ℓ := fun a => Real.log (valuationLtOne (D.summableGtExp (χ a)) Bᵀ)
    let U := LinearMap.range Bᵀ.mulVecLin
    have pr : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) ∧ (ℓ a + ℓ (-a) ≤ 0 → intermediateFieldAlgebraicClosure U (matrixInProof_21 D.L D.y₀ * matrixInProof_21 D.L (primrecGtUnpair_2 D.L D.y₀ (ρ a)))) := fun a m => by
      have m' : -a ∈ ball 0 1 := by simpa using m
      have o := powLeMatrix_30 rowIdentity D _ (ch.pt a m).1.1 (ch.topInProof a m ▸ (ch.pt _ m').1.1) j _ r
      have g1 := (posDefInProof_7 (pXImpl a m) r).det_pos
      have g2 := (posDefInProof_7 (pXImpl _ m') r).det_pos
      rw [← ch.topInProof a m, show valuationLtOne (D.summableGtExp D.y₀) Bᵀ = 1 from (congrArg det k2Impl).trans det_one, one_pow] at o
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul g1.ne' g2.ne').symm, ← (hb a m).2.1]
      refine ⟨Real.log_nonneg o.1, fun w => ?_⟩
      obtain ⟨A, e⟩ := o.2 ((Real.log_nonpos_iff (mul_pos g1 g2).le).1 w)
      rintro _ ⟨u, rfl⟩
      exact ⟨A *ᵥ u, by simp only [mulVecLin_apply, mulVec_mulVec, e]⟩
    have e1 : ∀ (i : Fin d) (m : ℕ), (Pi.single i (I ^ (m + 1) * ζ) : Fin d → ℂ) = I • Pi.single i (I ^ m * ζ) := fun i m => by
      rw [← Pi.single_smul', smul_eq_mul, pow_succ', mul_assoc]
    have e2 : ∀ (i : Fin d) (m : ℕ), (Pi.single i (I ^ (m + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ m * ζ) := fun i m => by
      rw [e1, e1, smul_smul, I_mul_I, neg_smul, one_smul]
    have mapDomainEqDegree : ∀ i m, (∀ m' ≤ 2, intermediateFieldAlgebraicClosure U (matrixInProof_21 D.L D.y₀ * matrixInProof_21 D.L (primrecGtUnpair_2 D.L D.y₀ (ρ (Pi.single i (I ^ m' * ζ)))))) → m ≤ 1 →
        ρ (Pi.single i (I ^ m * ζ)) ∈ mulEqDiagonal D U := fun i m s o => by
      have u := (hb _ (ms i (m + 1) ζ k1Impl)).2.2
      rw [← e1, e2, map_neg, neg_inj] at u
      rw [u]
      exact starIdentity h auImpl (hb _ (ms i _ ζ k1Impl)).1 (u ▸ (hb _ (ms i m ζ k1Impl)).1) (s _ (by omega)) (u ▸ s m (by omega))
    have p0 := fun i m => pr _ (ms i m ζ k1Impl)
    have smImpl : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) ≤ 0 := le_of_eq_of_le (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) le
    have al : ∀ a, ρ a ∈ mulEqDiagonal D U := fun a => by
      rw [← Finset.univ_sum_single a, map_sum]
      refine sum_mem fun i _ => ?_
      have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 i 0).1 (p0 i 1).1) (Finset.mem_univ i)).trans smImpl
      have s' : ∀ m' ≤ 2, _ := fun m' o => (p0 i m').2 (by
        interval_cases m'
        · linarith [(p0 i 1).1]
        · linarith [(p0 i 0).1]
        · rw [e2 i 0, neg_neg]; linarith [(p0 i 1).1])
      have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (k1Impl.trans_ne (by norm_num))
      rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
        rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
        Pi.single_add, Pi.single_smul', Pi.single_smul', map_add, map_smul, map_smul]
      exact add_mem (Submodule.smul_mem _ _ (mapDomainEqDegree i 0 s' zero_le_one)) (Submodule.smul_mem _ _ (mapDomainEqDegree i 1 s' le_rfl))
    have := hW (LinearMap.range (P * Bᵀ).mulVecLin) (by
      rintro _ ⟨u, rfl⟩
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, hP], by
        rw [k4, ← mulVec_mulVec, mulIdentity_442, transpose_transpose, k3, zero_mulVec, dotProduct_zero], fun v m f => ?_⟩
      obtain ⟨a, e⟩ := (ch.mulMemLinearMap (Lie.xiImpl D.L D.y₀ v)).2 ⟨wIdentity_4 (lieIdentity_2 ((iffMulVecLinApplyMulVecNeg h).1 m)), by
        rw [Lie.xiImpl, mulVec_add, mulVec_smul, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, f, Lie.colIdentity, MvPolynomialIsHomogeneousCondition.colIdentity hI.1.1.2, f, hI.2.2.1]⟩
      obtain ⟨w, e'⟩ := al a _ ⟨u, rfl⟩
      rw [show ρ a = v from (congrArg (fun v i => re (v i)) e).trans (lieEqB _ v), mulVecLin_apply, mulVecLin_apply] at e'
      exact ⟨w, by rw [mulVecLin_apply, ← mulVec_mulVec, e', ← mulVec_mulVec, mulVec_mulVec _ P, pc, ← mulVec_mulVec]⟩)
    rw [show P * Bᵀ = 0 from mulVec_injective (funext fun u => (this.le ⟨u, rfl⟩).trans (zero_mulVec u).symm)] at k5
    simp at k5
  obtain ⟨δ, hδ, d0, d1⟩ := ((eventually_all.2 fun j : Fin (D.n + 1) => sumBound_174 (toXInProof j) (cl j) (psImpl j)).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨2⁻¹, δ ^ 3 / (2 * (4 * d + 1)), δ ^ 4 / (2 * (4 * d + 1)) ^ 2, by norm_num, by norm_num, by positivity, by positivity,
    fun ζ hζ j B r iso ⟨A, hA⟩ ne => ?_⟩
  have q := posDefInProof_7 (matrixPosDef h) r
  obtain ⟨C, C', _, i, e, -⟩ := mulEqDiagonal_3 q (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have cjImpl : ∀ Q : FlipCondition D.n ℝ, (B * C)ᵀ * Q * (B * C) = Cᵀ * (Bᵀ * Q * B) * C := fun Q => by simp only [transpose_mul, Matrix.mul_assoc]
  have o : (B * C)ᵀ * D.summableGtExp D.y₀ * (B * C) = 1 := by
    rw [cjImpl, show Bᵀ * D.summableGtExp D.y₀ * B = _ from e, mul_assoc, mul_assoc, i', mul_one, ← transpose_mul, i', transpose_one]
  have a1 : P * (B * C) = B * C * (C' * A * C) := by
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_assoc C, ← mul_assoc C, i, one_mul]
  have a0 : P * (B * C) ≠ 0 := fun z => ne (by rw [← Matrix.mul_one B, ← i, ← Matrix.mul_assoc B, ← Matrix.mul_assoc, z, Matrix.zero_mul])
  have g : ∀ Q, valuationLtOne Q B = valuationLtOne Q (B * C) * valuationLtOne (D.summableGtExp D.y₀) B := fun Q => by
    have := congrArg det i
    rw [valuationLtOne, valuationLtOne, valuationLtOne, cjImpl, show Bᵀ * D.summableGtExp D.y₀ * B = _ from e]
    simp only [det_mul C, det_mul _ C, det_mul Cᵀ, det_mul C'ᵀ, det_transpose, det_one] at this ⊢
    linear_combination -(Bᵀ * Q * B).det * (C.det * C'.det + 1) * this
  have io : (B * C)ᵀ * isKillingDistinct D.L ℝ * (B * C) = 0 := by rw [cjImpl, iso, mul_zero, zero_mul]
  generalize C' * A * C = A' at a1
  generalize B * C = B' at o a1 a0 g io
  have a2 : B'ᵀ * D.summableGtExp D.y₀ * (P * B') = A' := by rw [a1, ← Matrix.mul_assoc, o, one_mul]
  have k : (ζ, B'ᵀ) ∈ K j := ⟨hζ, o, io, a1.trans (congrArg (B' * ·) a2.symm), (congrArg (fun M => (1 - M).det) a2).trans
    (by_contra fun z => a0 (by
      rw [← Matrix.mul_one (P * B'), ← mul_nonsing_inv _ (Ne.isUnit z), ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc P, ← a1, ← Matrix.mul_assoc, hP, sub_self, Matrix.zero_mul]))⟩
  obtain ⟨s1, s2⟩ := hδ ⟨j, Nat.lt_succ_of_le (r.ge.trans (rank_le_height B))⟩ _ k
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (ackBound d0 d1.le (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg q.det_pos.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u : 0 < valuationLtOne _ B' := (posDefInProof_7 (pXImpl _ (ms p.1 p.2 ζ hζ)) (rk j _ k)).det_pos
  exact (congrArg (· ^ _) (g _)).trans ((Real.mul_rpow u.le q.det_pos.le).trans (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end PureShimura.InvariantKernel.E
