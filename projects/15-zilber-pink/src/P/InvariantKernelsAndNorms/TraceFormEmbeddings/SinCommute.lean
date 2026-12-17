import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.EFromBlocks
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialIdentity
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.VecMulVecTraceSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.TraceFormEmbeddings
open Matrix Finset NormedSpace Filter Topology
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition SecNilIsNilpotentSecData PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (instValuationSubringMax isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition AevalIffSubgroupCondition)
open InvariantKernel.A
variable {D : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z A B : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {g h : FlipCondition D.n ℝ} {x y : MatrixMvPolynomialCondition D.n ℝ}

variable (ρ) in
def continuousLinearMapProj_2 : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] FlipCondition m ℝ := Fintype.linearCombination ℝ fun k => matrixInProof_6 (ρ k)
theorem castInProof_3 : elimCard_3 ρ x = continuousLinearMapProj_2 ρ x := rfl
theorem matrixIdentity_81 (c : FlipCondition m ℚ) : matrixInProof_6 c = matrixInProof_82 c := rfl
theorem matrixEqElimCard (x : MatrixMvPolynomialCondition D.n ℚ) : matrixInProof_6 (∑ k, x k • ρ k) = elimCard_3 ρ (isAdicCompleteIdeal x) :=
  (map_sum matrixInProof_82 _ _).trans (sum_congr rfl fun _ _ => (map_smul matrixInProof_82 _ _).trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm)
theorem elimCardEqMatrix (k : Fin D.n) : elimCard_3 ρ (Pi.single k 1) = matrixInProof_6 (ρ k) := by simp [castInProof_3, continuousLinearMapProj_2]
theorem elimCardMemW {W : Submodule ℝ (FlipCondition m ℝ)} (h : ∀ k, matrixInProof_6 (ρ k) ∈ W) (x) : elimCard_3 ρ x ∈ W := sum_mem fun k _ => W.smul_mem _ (h k)
theorem liftEqOne : Lift ρ ψ a 1 1 := ⟨by simp, by simp, by simp⟩
theorem liftIdentity_2 (u : Lift ρ ψ a g A) (v : Lift ρ ψ a h B) : Lift ρ ψ a (g * h) (A * B) :=
  ⟨by rw [transpose_mul, mul_assoc Bᵀ, mul_assoc Bᵀ, ← mul_assoc _ A, u.1, ← mul_assoc, v.1], Commute.mul_left u.2.1 v.2.1,
    fun x => by rw [mul_assoc, v.2.2, ← mul_assoc, u.2.2, mulVec_mulVec, mul_assoc]⟩
theorem mulIdentity_34 {R : Type} [CommRing R] {c α b : FlipCondition m R} (h : c * α = α * c) (k : b ∈ Algebra.adjoin R {α}) : c * b = b * c :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute k h
theorem vMemW {S : Set (FlipCondition D.n ℝ)} (c : IsPreconnected S) (l : S ⊆ subgroupInProof_4 D) (o : 1 ∈ S) {O : Set (MatrixMvPolynomialCondition D.n ℝ)} (hO : O ∈ 𝓝 0)
    {P : FlipCondition D.n ℝ → Prop} (k : ∀ g ∈ S, ∀ x ∈ O, exp (ad D.L ℝ x) * g ∈ S → (P g ↔ P (exp (ad D.L ℝ x) * g))) (p : P 1) :
    ∀ g ∈ S, P g := fun g u => (c.induction₂ (fun g h => P g ↔ P h) (fun g u => by
  have i := (connectedComponentInSubsetIsClosed (l u)).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((Continuous.tendsto' (f := (· * g⁻¹))
    (continuous_id.mul continuous_const) g 1 (mul_nonsing_inv g i)).eventually (isOpenMemTarget hO))] with h v w
  obtain ⟨x, a, b⟩ := w (connectedComponentInSubsetIsClosed (mulMemSubgroup (l v) (subgroupMembership (l u)))).1
  obtain rfl : h = exp (ad D.L ℝ x) * g := by rw [b, nonsing_inv_mul_cancel_right _ _ i]
  exact k g u x a v) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) o u).1 p

variable (p : Pair D m ρ ψ a z t e)
include p
theorem elimCardIdentity (x y : MatrixMvPolynomialCondition D.n ℝ) : elimCard_3 ρ (ad D.L ℝ x *ᵥ y) = elimCard_3 ρ x * elimCard_3 ρ y - elimCard_3 ρ y * elimCard_3 ρ x := by
  have h : ∀ i j, matrixInProof_6 (ρ i) * matrixInProof_6 (ρ j) - matrixInProof_6 (ρ j) * matrixInProof_6 (ρ i) = ∑ k, (D.L.c i k j : ℝ) • matrixInProof_6 (ρ k) := fun i j => by
    simpa only [matrixIdentity_81, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg matrixInProof_82 (p.lie i j).1
  simp only [elimCard_3, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [← sum_sub_distrib, mul_comm (y _), ← smul_sub, h, smul_sum, smul_smul, ad, mulVec, dotProduct, Matrix.sum_apply,
    sum_mul, sum_smul]
  refine (sum_congr rfl fun k _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans
    (sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg (· • _) (mul_right_comm _ _ _))))
theorem addEqZero_20 : ∀ s ∈ insert a (Set.range ρ), sᵀ * ψ + ψ * s = 0 := by
  rintro _ (rfl | ⟨k, rfl⟩)
  exacts [p.cm.2.2.1, (p.lie k k).2.1]
theorem matrixIdentity_128 : (matrixInProof_6 a)ᵀ * matrixInProof_6 ψ = -(matrixInProof_6 ψ * matrixInProof_6 a) := eq_neg_of_add_eq_zero_left (by
  simpa only [map_add, map_mul, map_zero, matrixIdentity_248, matrixIdentity_81] using congrArg matrixInProof_82 p.cm.2.2.1)
theorem diagonalEqZero_2 (x : MatrixMvPolynomialCondition D.n ℝ) : (elimCard_3 ρ x)ᵀ * matrixInProof_6 ψ = -(matrixInProof_6 ψ * elimCard_3 ρ x) := by
  simp only [elimCard_3, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg]
  exact sum_congr rfl fun k _ => congrArg _ (eq_neg_of_add_eq_zero_left (by
    simpa only [map_add, map_mul, map_zero, matrixIdentity_248, matrixIdentity_81] using congrArg matrixInProof_82 (p.lie k k).2.1))
theorem commuteElimCard (x : MatrixMvPolynomialCondition D.n ℝ) : Commute (elimCard_3 ρ x) (matrixInProof_6 a) := Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm matrixInProof_82) _
theorem isUnitMatrix_6 : IsUnit (matrixInProof_6 ψ) := ((isUnit_iff_isUnit_det ψ).2 p.cm.2.1.isUnit).map matrixInProof_82
theorem mulEqDet (u : Lift ρ ψ a g A) : A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧ |A⁻¹.det| = 1 := by
  have d := congrArg det u.1
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ ((isUnit_iff_isUnit_det _).1 (isUnitMatrix_6 p)).ne_zero] at d
  have i := (left_ne_zero_of_mul_eq_one d).isUnit
  exact ⟨nonsing_inv_mul A i, mul_nonsing_inv A i, by rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]⟩
theorem commuteInProof_7 {c : FlipCondition m ℝ} (u : Commute c (matrixInProof_6 a)) (v : Commute c (elimCard_3 ρ y)) : Commute c (Jy ρ z y) :=
  (v.smul_right _).add_right (mulIdentity_34 u p.cm.2.2.2.2.2.1)
theorem mulIdentity_211 (u : Lift ρ ψ a g A) (y : MatrixMvPolynomialCondition D.n ℝ) : A * Jy ρ z y = Jy ρ z (g *ᵥ y) * A := by
  simp only [Jy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u.2.2, mulIdentity_34 u.2.1 p.cm.2.2.2.2.2.1]
theorem liftExp (x : MatrixMvPolynomialCondition D.n ℝ) : Lift ρ ψ a (exp (ad D.L ℝ x)) (exp (elimCard_3 ρ x)) := by
  have i := L.expEqOne_2 (elimCard_3 ρ x)
  refine ⟨?_, (commuteElimCard p x).exp_left, fun v => ?_⟩
  · rw [← exp_transpose, show (elimCard_3 ρ x)ᵀ = matrixInProof_6 ψ * -elimCard_3 ρ x * (matrixInProof_6 ψ)⁻¹ by
      rw [mul_neg, ← diagonalEqZero_2 p, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (isUnitMatrix_6 p))], Matrix.exp_conj _ _ (isUnitMatrix_6 p),
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (isUnitMatrix_6 p)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  have : exp (-elimCard_3 ρ x) * elimCard_3 ρ (exp ((1 : ℝ) • ad D.L ℝ x) *ᵥ v) * exp (elimCard_3 ρ x) = elimCard_3 ρ (exp ((0 : ℝ) • ad D.L ℝ x) *ᵥ v) := by
    open scoped Matrix.Norms.Operator in
    exact L.expIdentity_11 (elimCard_3 ρ x) (φ := fun s : ℝ => elimCard_3 ρ (exp (s • ad D.L ℝ x) *ᵥ v)) fun s => ((LinearMap.toContinuousLinearMap
      (continuousLinearMapProj_2 ρ ∘ₗ (mulVecBilin ℝ ℝ).flip v)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (ad D.L ℝ x) s)).congr_deriv
        ((congrArg (elimCard_3 ρ) (mulVec_mulVec v (ad D.L ℝ x) (exp (s • ad D.L ℝ x))).symm).trans (elimCardIdentity p x _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem isAlgebraicLeN : ∀ h ∈ subgroupInProof_4 D, ∃ A, Lift ρ ψ a h A := vMemW isPreconnected_connectedComponentIn subset_rfl oneMemSubgroup univ_mem
  (fun g _ x _ _ => ⟨fun ⟨_, u⟩ => ⟨_, liftIdentity_2 (liftExp p x) u⟩, fun ⟨_, u⟩ => ⟨_, by
    simpa only [← mul_assoc, L.matrixMapNegEq, mul_eq_one_comm.1 (L.expEqOne_2 (ad D.L ℝ x)), one_mul] using liftIdentity_2 (liftExp p (-x)) u⟩⟩) ⟨1, liftEqOne⟩
variable (ρ z) in
omit p in
abbrev wyImpl (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition m ℝ := exp ((Real.pi / 2) • Jy ρ z y)
theorem vIdentityLiftExp (hy : y ∈ D.X) (k : ElimInrCondition_2 ρ ψ z y) (hx : x ∈ D.X) : ElimInrCondition_2 ρ ψ z x := by
  obtain ⟨v, -, rfl, -⟩ := vIdentity_3 hx hy
  have u := liftExp p v
  obtain ⟨i, j, -⟩ := mulEqDet p u
  generalize exp (elimCard_3 ρ v) = A at u i j
  have := PosDef.conjTranspose_mul_mul_same (B := A) (show (matrixInProof_6 ψ * wyImpl ρ z _).PosDef from k)
    (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j))
  rwa [wyImpl, ← mul_one (Jy ρ z _), ← j, ← mul_assoc (Jy ρ z _), ← mulIdentity_211 p u, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _
    (.of_mul_eq_one _ j), conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc, u.1, mul_assoc, i,
    mul_one] at this
theorem commuteInProof_3 {c : FlipCondition m ℝ} (u : Commute c (matrixInProof_6 a)) (v : Commute c (elimCard_3 ρ y)) : Commute c (wyImpl ρ z y) :=
  ((commuteInProof_7 p u v).smul_right _).exp_right
theorem elimCardIdentity_2 (hy : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : elimCard_3 ρ v * wyImpl ρ z y = wyImpl ρ z y * elimCard_3 ρ (L.matrixInProof_21 D.L y *ᵥ v) := by
  have c : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = -(ad D.L ℝ y *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', (L.yMemPts hy).1, neg_mulVec]
  have b : ∀ u, (Real.pi / 2) • Jy ρ z y * continuousLinearMapProj_2 ρ u - continuousLinearMapProj_2 ρ u * (Real.pi / 2) • Jy ρ z y = Real.pi • continuousLinearMapProj_2 ρ (ad D.L ℝ y *ᵥ u) := fun u => by
    simp only [← castInProof_3, Jy, elimCardIdentity p, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mulIdentity_34 (commuteElimCard p u) p.cm.2.2.2.2.2.1]
    module
  let φ := fun s : ℝ => continuousLinearMapProj_2 ρ v + (1 + Real.cos (Real.pi * s)) • continuousLinearMapProj_2 ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) -
    Real.sin (Real.pi * s) • continuousLinearMapProj_2 ρ (ad D.L ℝ y *ᵥ v)
  have d : ∀ s, (-Real.sin (Real.pi * s) * (Real.pi * 1)) • continuousLinearMapProj_2 ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) - (Real.cos (Real.pi * s) *
      (Real.pi * 1)) • continuousLinearMapProj_2 ρ (ad D.L ℝ y *ᵥ v) = (Real.pi / 2) • Jy ρ z y * φ s - φ s * (Real.pi / 2) • Jy ρ z y := fun s => by
    simp only [φ]
    rw [← map_smul _ (1 + _), ← map_smul _ (Real.sin _), ← map_add, ← map_sub (continuousLinearMapProj_2 ρ) (v + _), b]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, c, map_add, map_sub, map_smul, map_neg]
    module
  have : exp (-((Real.pi / 2) • Jy ρ z y)) * φ 1 * exp ((Real.pi / 2) • Jy ρ z y) = φ 0 := by
    open scoped Matrix.Norms.Operator in
    exact L.expIdentity_11 _ fun s => ((((((hasDerivAt_id s).const_mul Real.pi).cos.const_add 1).smul_const _).const_add _).fun_sub
      (((hasDerivAt_id s).const_mul Real.pi).sin.smul_const _)).congr_deriv (d s)
  simp only [φ, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, add_neg_cancel, zero_smul, add_zero,
    sub_zero, one_add_one_eq_two] at this
  rw [L.matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, castInProof_3, castInProof_3, map_add, map_smul, ← this,
    ← mul_assoc, ← mul_assoc, L.expEqOne_2, one_mul]
theorem adjoinMembership_16 : wyImpl ρ z y ∈ Algebra.adjoin ℝ (matrixInProof_82 '' insert a (Set.range ρ)) := by
  have k : matrixInProof_82 '' insert a (Set.range ρ) ⊆ Algebra.adjoin ℝ (matrixInProof_82 '' insert a (Set.range ρ)) := Algebra.subset_adjoin
  generalize Algebra.adjoin ℝ (matrixInProof_82 '' insert a (Set.range ρ)) = S at k
  exact exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional (S.smul_mem (add_mem (S.smul_mem
    (elimCardMemW (W := S.toSubmodule) (fun i => k ⟨_, .inr ⟨i, rfl⟩, rfl⟩) y) _)
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (k ⟨_, .inl rfl, rfl⟩)) p.cm.2.2.2.2.2.1)) _)
variable (k : ElimInrCondition_2 ρ ψ z y) (s : ∀ c : FlipCondition m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a})
include k s
theorem wEqBot (W : Submodule ℚ (MatrixMvPolynomialCondition m ℚ)) (u : ∀ v ∈ W, a *ᵥ v ∈ W) (v : ∀ i, ∀ v ∈ W, ρ i *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  aevalIdentity_17 (addEqZero_20 p) p.cm.1 (adjoinMembership_16 p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) W
    (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 v⟩)
theorem aMemAdjoin_2 (h : A * matrixInProof_6 a = matrixInProof_6 a * A) : A ∈ Algebra.adjoin ℝ (matrixInProof_82 '' insert a (Set.range ρ)) :=
  xMemAdjoin_2 (addEqZero_20 p) p.cm.1 (adjoinMembership_16 p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) h
omit p k in
theorem aMemAdjoin (u : A * matrixInProof_6 a = matrixInProof_6 a * A) (v : ∀ x, A * elimCard_3 ρ x = elimCard_3 ρ x * A) : A ∈ Algebra.adjoin ℝ {matrixInProof_6 a} :=
  xMemW_2 (W := (Algebra.adjoin ℝ {matrixInProof_6 a}).toSubmodule) (S := (fun b => (b, b)) '' insert a (Set.range ρ)) (fun c h =>
    Algebra.adjoin_le (S := ((Algebra.adjoin ℝ {matrixInProof_6 a}).restrictScalars ℚ).comap matrixInProof_82) (Set.singleton_subset_iff.2
      (Algebra.self_mem_adjoin_singleton ℝ _)) (s c (h _ ⟨_, .inl rfl, rfl⟩) fun i => h _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩))
    (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 fun i => by simpa only [elimCardEqMatrix, matrixIdentity_81] using v (Pi.single i 1)⟩))

end PureShimura.FixedLocusForms.TraceFormEmbeddings
