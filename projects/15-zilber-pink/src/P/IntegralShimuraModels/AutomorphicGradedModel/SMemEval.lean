import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open Matrix Module PureShimura.L PureShimura.Dt
variable {D D' E : Dt} {α : PrimrecConstCondition D'.n D.n ℚ} {U : CoeffConstantZeroCondition D.n}

theorem matrixIdentity_623 (h : SubalgebraMatrixCondition_2 D D' α) (x : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_4 α * ad D.L ℝ x = ad D'.L ℝ (matrixInProof_4 α *ᵥ x) * matrixInProof_4 α := by
  induction (yMemSubmodule : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, h, mulIdentity_4]
  | zero => simp [valueEqZero]
  | add x z _ _ a b => rw [mulVec_add, addIdentity_2, addIdentity_2, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, a]
theorem mulVecMulVecMatrixEq (h : SubalgebraMatrixCondition_2 D D' α) (x x' : MatrixMvPolynomialCondition D.n ℚ) : α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem matrixIdentity_1192 (h : SubalgebraMatrixCondition_2 D D' α) (y : MatrixMvPolynomialCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℚ) :
    ad D'.L ℝ (matrixInProof_4 α *ᵥ y) *ᵥ isAdicCompleteIdeal (α *ᵥ x) = matrixInProof_4 α *ᵥ ad D.L ℝ y *ᵥ isAdicCompleteIdeal x := by
  rw [← matrixIdentity_8, mulVec_mulVec, ← matrixIdentity_623 h, mulVec_mulVec]
theorem matrixInProof_395 (h : SubalgebraMatrixCondition_2 D D' α) {y : MatrixMvPolynomialCondition D.n ℝ} {x : MatrixMvPolynomialCondition D.n ℚ} (a : HdImpl D y x) : HdImpl D' (matrixInProof_4 α *ᵥ y) (α *ᵥ x) := by
  rw [HdImpl, matrixIdentity_1192 h, show _ *ᵥ isAdicCompleteIdeal x = 0 from a, mulVec_zero]
theorem mulLeAdd_4 {β : PrimrecConstCondition E.n D'.n ℚ} (h : SubalgebraMatrixCondition_2 D D' α) (h' : SubalgebraMatrixCondition_2 D' E β) : SubalgebraMatrixCondition_2 D E (β * α) := fun x => by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', mulVec_mulVec, Matrix.mul_assoc]
theorem mulVecMulVecOneMulVec {β : PrimrecConstCondition D.n D'.n ℚ} (h : SubalgebraMatrixCondition_2 D D' α) (i : α * β = 1) (i' : β * α = 1) : SubalgebraMatrixCondition_2 D' D β := fun x => by
  have := congrArg (fun A => β * A * β) (h (β *ᵥ x))
  simp only [mulVec_mulVec, i, one_mulVec] at this
  rw [← Matrix.mul_assoc, i', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one] at this
  exact this.symm
theorem mulVecLinIdentity_2 (h : SubalgebraMatrixCondition_2 D D' α) (d : D.aevalEqPolynomial U = U) : D'.aevalEqPolynomial (U.map α.mulVecLin) = U.map α.mulVecLin := by
  refine .trans ?_ (congrArg _ d)
  rw [Dt.aevalEqPolynomial, Dt.aevalEqPolynomial, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, x', b, rfl⟩, mulVecMulVecMatrixEq h x x'⟩
  · rintro ⟨_, ⟨x, a, x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, mulVecMulVecMatrixEq h x x'⟩
theorem subsemiringDepEqMul {n n' : ℕ} {β : PrimrecConstCondition n' n ℚ} (h : β.rank = n) (e : n = n') : ∃ β' : PrimrecConstCondition n n' ℚ, β * β' = 1 ∧ β' * β = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_fin_fun ℚ).symm)))
  exact ⟨_, u.mul_inv, u.inv_mul⟩

variable {T : ExpSymYData D} {T' : ExpSymYData D'} {σ : ℂ ≃+* ℂ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {y'' : MatrixMvPolynomialCondition D'.n ℝ} {u : ℕ → FlipCondition D.n ℤ} {v : ℕ → FlipCondition D'.n ℤ}
theorem mulVecSmulSmulZero (m : T.SrcTgtCoreConditionToRData σ y y' u) {a : MatrixMvPolynomialCondition D.n ℚ} (h : ∀ x ∈ D.X, HdImpl D x a) : SubmoduleParSubalgebraMatrixBindData u a a := by
  obtain ⟨d, A, -, p, e, -⟩ := existsElimInl a a
  refine ⟨d, A, A, p, e, e, fun N q => ((T.wf _ _ _ _ m).2.2.2.2 N q A).2 fun x s => ?_⟩
  rw [e, show isAdicCompleteIdeal ((d : ℚ) • a) = (d : ℝ) • isAdicCompleteIdeal a from funext fun i => by simp [isAdicCompleteIdeal], mulVec_smul, show _ *ᵥ isAdicCompleteIdeal a = 0 from h x s,
    smul_zero]
theorem sMemEval (m0 : modelInProof_2) (traceDivisibility_2 : RankMulVecLinCondition) (hx : SubalgebraSubmoduleSubmodule) (grImpl : PairSubalgebraCondition) (pa : Pair T T') (h : D.Hom D' α) (m : T.SrcTgtCoreConditionToRData σ y y' u)
    (m' : T'.SrcTgtCoreConditionToRData σ (matrixInProof_4 α *ᵥ y) y'' v) (c : IsCompl U (D.cenImpl U)) (c' : ∀ a, a ∈ D.cenImpl U ↔ ∀ x ∈ D.X, HdImpl D x a)
    (t : ∀ y ∈ D.X, D.valuationPrimes U y ∧ y ∈ submoduleInProof_2 U ∧ ∀ V, D.valuationPrimes V y → V ≤ U) (s : ∀ a ∈ D.cenImpl U, ∃ b, SubmoduleParSubalgebraMatrixBindData v (α *ᵥ a) b) :
    ∃ β, SubalgebraMatrixCondition_2 D D' β ∧ β.rank = α.rank ∧ SrcSubMembershipConstSrcData u v α β ∧ SupportMonomialCondition u U U ∧ (∀ x ∈ U, HdImpl D' (y'' - matrixInProof_4 β *ᵥ y') (β *ᵥ x)) ∧
      (y'' = matrixInProof_4 β *ᵥ y' → D.Hom D' β ∧ ∀ N, 0 < N → ∀ x ∈ D.X, ∃ x', T.CoreConditionGeneralPosition σ u N x x' ∧ T'.CoreConditionGeneralPosition σ v N (matrixInProof_4 α *ᵥ x) (matrixInProof_4 β *ᵥ x')) := by
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ _ _ v m').1
  obtain ⟨a, a', -⟩ := T.wf _ _ _ _ m
  obtain ⟨U', β, r, k, f, l, q⟩ := grImpl D D' T T' σ U α y y' u (matrixInProof_4 α *ᵥ y) _ v pa
    ⟨(t y a).1, h.2 y a, fun x _ => ⟨fun x' _ => mulVecMulVecMatrixEq h.1 x x', matrixIdentity_1192 h.1 y x⟩⟩ m m'
  obtain rfl := Submodule.eq_of_le_of_finrank_eq ((t y' a').2.2 U' r.1) f
  obtain ⟨β₁, li, b⟩ := ((traceDivisibility_2 D D' u u' v v' α w w').2 _ _ β l k).2 _ c c fun a p => ⟨mulVecSmulSmulZero m ((c' a).1 p), s a p⟩
  obtain ⟨rk, varLocalHeight⟩ := (traceDivisibility_2 D D' u u' v v' α w w').1 β₁ li
  have b' : ∀ x ∈ submoduleInProof_2 U', matrixInProof_4 β *ᵥ x = matrixInProof_4 β₁ *ᵥ x := (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 β).mulVecLin (matrixInProof_4 β₁).mulVecLin)).2
    fun x p => show matrixInProof_4 β *ᵥ isAdicCompleteIdeal x = matrixInProof_4 β₁ *ᵥ isAdicCompleteIdeal x by rw [matrixIdentity_8, matrixIdentity_8, b x p]
  have ws : ∀ x ∈ D.X, ∀ z ∈ D.X, x ∈ D.submoduleSubmodule U' z := fun x p z p' => ⟨p, sub_mem (t x p).2.1 (t z p').2.1⟩
  refine ⟨β₁, varLocalHeight h.1, rk, li, k, fun x p => ?_, fun e => ?_⟩
  · rw [HdImpl, subIdentity, sub_mulVec, matrixIdentity_1192 (varLocalHeight h.1), b x p, (r.2.2 x p).2, b' _ (r.1.1.2.2 x p), sub_self]
  · have e' : ∀ x ∈ D.submoduleSubmodule U' y', y'' + matrixInProof_4 β *ᵥ (x - y') = matrixInProof_4 β₁ *ᵥ x := fun x p => by
      rw [b' _ p.2, e, mulVec_sub, add_sub_cancel]
    refine ⟨⟨varLocalHeight h.1, fun x p => ?_⟩, fun N p x b => ?_⟩
    · have := hx D D' U' β y' y'' r x (ws x p _ a')
      rwa [e' x (ws x p _ a')] at this
    · obtain ⟨x', i, j⟩ := q N p x (ws x b _ a)
      rw [e' x' i, mulVec_sub, add_sub_cancel] at j
      exact ⟨x', j⟩

end PureShimura.AdelicGaloisAction.ShimuraDatumOperations
