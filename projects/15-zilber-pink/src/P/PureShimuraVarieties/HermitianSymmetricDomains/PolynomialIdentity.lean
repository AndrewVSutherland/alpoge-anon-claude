import P.PureShimuraVarieties.SiegelSets.Matrix
set_option autoImplicit false

noncomputable section
namespace PureShimura.R
open Matrix PureShimura.L
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice n} {y z : MatrixMvPolynomialCondition n ℝ}

theorem polynomialIdentity (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (aevalIff_3 : LieSubmonoidCondition) : SubmoduleIsHomogeneousCondition := fun D => by
  obtain ⟨c, hc, H⟩ := castRingHomIdentity fractionRingAlgebraMap l2Impl D.n
  choose P χ w using fun y : D.X => H _ (TorCondition.posDefInProof y.2)
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  let β := fun y => (P y)⁻¹.1 * matrixInProof_20 D.L ℤ * ((P y).1 ⊗ₖ (P y).1)
  have hm : ∀ a b, β a = β b → MvPolynomialIsHomogeneousCondition D.L (P a * (P b)⁻¹).1 := fun a b e => mapMatrixIff.2 (by
    have := congrArg (fun X => (P a).1 * X * ((P b)⁻¹.1 ⊗ₖ (P b)⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 := fun y => mapMatrixInProof (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z z1Impl z2Impl powMemAddSubmonoid using fun y => aevalIff_3 _ _ _ D.mem _ ((h1 y).pts (idealIdentityIdentity _).1 D.mem)
  have finCasesExacts := fun y => (powMemAddSubmonoid y).symm ▸ expMembership (Y y) (mem_connectedComponentIn (z1Impl y))
  let f := fun y => (β y, z y, (P y).1.map (Int.cast : ℤ → ZMod 3))
  have fin : (Set.range f).Finite := ((matrixIdentity_828 s3Impl cardGt D hc).prod ((existsRangeAtTop D.mem).prod Set.finite_univ)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨_, _, ⟨y.2, _, w y⟩, rfl⟩, ⟨z1Impl y, z2Impl y⟩, trivial⟩)
  refine ⟨c, (fin.image fun t => P (Function.invFun f t)).toFinset, hc, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f ⟨y, hy⟩) := ⟨_, rfl⟩
  obtain ⟨e1, e2, e3Impl⟩ : β x = β ⟨y, hy⟩ ∧ z x = z ⟨y, hy⟩ ∧ _ := by
    simpa only [f, Prod.mk.injEq] using (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f ⟨y, hy⟩)
  have a := hm _ _ e1
  have i := (idealIdentityIdentity (R := ℝ) (P x * (P ⟨y, hy⟩)⁻¹)).1
  have m : idealIdentity ℝ (P x * (P ⟨y, hy⟩)⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := fderivIdentityMulEqOneCommMem (h1 x) (idealIdentityIdentity _).1 D.mem (finCasesExacts x) (e2 ▸ finCasesExacts ⟨y, hy⟩)
    rwa [mulVec_mulVec, matrixInProof_33, ← idealIdentityIdentity_2, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have auImpl : ArithmeticActionCondition_2 D.L D.y₀ (P x * (P ⟨y, hy⟩)⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => connectedComponentInEqMulVecMem (mapMatrixInProof a) i D.mem m h) fun v h =>
      ⟨_, fderivIdentityMulEqOneCommMem (mapMatrixInProof a) i D.mem m h, by rw [arithmeticAction, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine ⟨_, Subgroup.subset_closure ⟨auImpl, fun p q => ?_⟩, P x, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨_, rfl⟩, congrArg P hx.symm⟩,
    TorCondition.aevalMemO auImpl hy, χ ⟨y, hy⟩, ?_⟩
  · rw [Units.val_mul, ← (P ⟨y, hy⟩).mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun e3Impl p) k).symm) _
  · have e : idealIdentity ℝ (P x) = idealIdentity ℝ (P x * (P ⟨y, hy⟩)⁻¹) * idealIdentity ℝ (P ⟨y, hy⟩) := by rw [← idealIdentityIdentity_2, inv_mul_cancel_right]
    have k := (mapMatrixInProof a).isKillingDistinct i
    have t := (mapMatrixInProof a).matrixInProof_21 (y := y) i
    convert w ⟨y, hy⟩ using 1
    change (idealIdentity ℝ (P x))ᵀ * -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L (matrixInProof_33 _ *ᵥ y)) * idealIdentity ℝ (P x) = (idealIdentity ℝ _)ᵀ * -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) * idealIdentity ℝ _
    rw [t, e]
    nth_rewrite 2 [← k]
    simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, matrixInProof_33]
    rw [← mul_assoc (idealIdentity ℝ _⁻¹), (idealIdentityIdentity _).2, one_mul]

end PureShimura.R
