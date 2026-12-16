import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.hMulEqZero_9
open Matrix PureShimura.L
open NormedSpace (exp)
section
variable {n n' : ℕ} {V : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} {A : FlipCondition n ℝ} {y : MatrixMvPolynomialCondition n ℝ}
open scoped Matrix.Norms.Operator in
theorem hasSumGtFactorial (A : FlipCondition n ℝ) (y : MatrixMvPolynomialCondition n ℝ) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • A ^ k *ᵥ A *ᵥ y) (exp A *ᵥ y - y) := by
  have := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (mulVec.addMonoidHomLeft y)
    (continuous_id.matrix_mulVec continuous_const))
  simp [pow_succ, smul_mulVec, mulVec.addMonoidHomLeft] at this ⊢
  exact this
variable (h : ∀ v ∈ V, A *ᵥ v ∈ V) (e : A *ᵥ y ∈ V)
include h e
theorem powMemSubmodule (k : ℕ) : A ^ k *ᵥ A *ᵥ y ∈ V := by
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ', ← mulVec_mulVec]; exact h _ i
theorem mulMemBall : exp A *ᵥ y - y ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (hasSumGtFactorial A y).tendsto_sum_nat
  (.of_forall fun _ => sum_mem fun k _ => V.smul_mem _ (powMemSubmodule h e k))
theorem expIdentity_6 {α : Matrix (Fin n') (Fin n) ℝ} {A' : FlipCondition n' ℝ} {y' : MatrixMvPolynomialCondition n' ℝ} (a : ∀ v ∈ V, α *ᵥ A *ᵥ v = A' *ᵥ α *ᵥ v)
    (b : α *ᵥ A *ᵥ y = A' *ᵥ y') : α *ᵥ (exp A *ᵥ y - y) = exp A' *ᵥ y' - y' := by
  have k : ∀ k : ℕ, α *ᵥ A ^ k *ᵥ A *ᵥ y = A' ^ k *ᵥ A' *ᵥ y' := fun k => by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ k i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, a _ (powMemSubmodule h e k), i]
  refine ((hasSumGtFactorial A y).map α.mulVecLin (continuous_const.matrix_mulVec continuous_id)).unique ?_
  simpa only [Function.comp_def, mulVecLin_apply, mulVec_smul, k] using hasSumGtFactorial A' y'
end
variable {D : Dt} {x y Y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
theorem expIdentity_45 {V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (hV : ∀ x ∈ V, ad D.L ℝ y *ᵥ x ∈ V)
    (a : x ∈ D.X) (m : x - y ∈ V) : ∃ Y ∈ V, PpImpl D.L y Y ∧ x = exp (ad D.L ℝ Y) *ᵥ y := by
  have hp := yMemPts h
  rw [← connectedComponentInEqPtsEq h, (isClosedIdentity hp).1] at a
  obtain ⟨b, submoduleInProof_8, rfl⟩ := a
  replace m := (subIff_25 hp submoduleInProof_8 s hV).1 m
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef hp) (submoduleInProof_8.1.sym hp)
  obtain ⟨t, t1, o, k⟩ := spec hp submoduleInProof_8.1 c
  replace k : b = HsImpl D.L y (fun a : t => c.E a *ᵥ y) Subtype.val := k
  have := o.centerInvariant hp Subtype.val (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := aPosInProof (matrixPosDef hp) submoduleInProof_8.2 (a := 1 - a.1) (by
      rw [sub_mulVec, one_mulVec, c.mulVecMulVecSmulMulVecEq, sub_smul, one_smul]) (t1 _ a.2).2
    rw [Real.exp_log (div_pos (add_pos one_pos (t1 _ a.2).1) this), mul_div_cancel₀ _ this.ne']
  rw [← k] at this
  refine ⟨_, sum_mem fun a _ => V.smul_mem _ ?_, mulVecSumSumNegDistrib hp _, ((evalIff_5 submoduleInProof_8).2 this).symm⟩
  have cm : c.E a * ad D.L ℝ b = ad D.L ℝ b * c.E a := by
    have := (Commute.all (fun x => by classical exact if x = a.1 then (1 : ℝ) else 0) id).map c.F
    rwa [c.id] at this
  have e1 : c.E a *ᵥ y ∈ V := by
    rw [← V.smul_mem_iff (t1 _ a.2).1.ne', ← c.mulVecMulVecSmulMulVecEq, mulVec_mulVec, ← cm, ← mulVec_mulVec, mulVecDotProductEq]
    exact c.adjoinLeSubmodule (s b m) _ _ (neg_mem (hV b m))
  refine V.smul_mem _ (s _ e1 _ ?_)
  rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem e1 (V.smul_mem _ (hV _ (hV _ e1)))
theorem submoduleMembership_53 (h : D.SubSubmoduleCondition U y) (m : Y ∈ submoduleInProof_2 U) : ad D.L ℝ Y *ᵥ y ∈ submoduleInProof_2 U := by
  rw [mulVecDotProductEq]; exact neg_mem (wMembership h.2.2 Y m)
theorem expMemSubmoduleSubmodule (h : D.SubSubmoduleCondition U y) (m : Y ∈ submoduleInProof_2 U) : exp (ad D.L ℝ Y) *ᵥ y ∈ D.submoduleSubmodule U y :=
  ⟨expMembership Y h.1, mulMemBall (lieSub_2 h.2.1 Y m) (submoduleMembership_53 h m)⟩
theorem expIdentityLieSub : SubmoduleSubmoduleSubmoduleCondition := fun _ _ _ h _ => ⟨fun m => let ⟨Y, a, _, b⟩ := expIdentity_45 h.1 (lieSub_2 h.2.1) (wMembership h.2.2) m.1 m.2; ⟨Y, a, b⟩,
  fun ⟨_, a, b⟩ => b ▸ expMemSubmoduleSubmodule h a⟩
theorem submoduleInProof_344 {n n' : ℕ} {U : CoeffConstantZeroCondition n} {A B : Matrix (Fin n') (Fin n) ℝ} (h : ∀ x ∈ U, A *ᵥ isAdicCompleteIdeal x = B *ᵥ isAdicCompleteIdeal x) :
    ∀ x ∈ submoduleInProof_2 U, A *ᵥ x = B *ᵥ x := (submoduleIff (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem subringSubtype : SubalgebraSubmoduleSubmodule := by
  intro D D' U α y y₁ ⟨h, h₁, r⟩ x m
  obtain ⟨Y, a, rfl⟩ := (expIdentityLieSub D U y h.1 x).1 m
  rw [expIdentity_6 (A' := ad D'.L ℝ (matrixInProof_4 α *ᵥ Y)) (y' := y₁) (lieSub_2 h.1.2.1 Y a) (submoduleMembership_53 h.1 a) (fun v c => ?_) ?_, add_sub_cancel]
  · exact expMembership _ h₁
  · rw [mulVecDotProductEq, mulVecDotProductEq (matrixInProof_4 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (submoduleInProof_344 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrixIdentity_8, (r w d).2]
  · rw [mulVec_mulVec, mulVec_mulVec]
    refine submoduleInProof_344 (fun z c => ?_) v c
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq, mulVecDotProductEq (matrixInProof_4 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (submoduleInProof_344 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrixIdentityMapNegEq_2, matrixIdentity_8, matrixIdentity_8, matrixIdentity_8, matrixIdentityMapNegEq_2, (r z c).1 w d]

end PureShimura.AdelicGaloisAction.hMulEqZero_9
