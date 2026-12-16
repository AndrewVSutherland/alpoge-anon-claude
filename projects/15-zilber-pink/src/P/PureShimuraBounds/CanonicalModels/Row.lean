import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.PureShimuraBounds.CanonicalModels.Count
import P.PureShimuraBounds.CanonicalModels.EvalRenameContinuousOnPi

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura Matrix MvPolynomial Filter Topology AlgebraicCoordinates.K
open W (existsFderivContDiff aevalIff_2 pderivEqTotalDegree)
open GaloisActionOnPoints (AnalyticAtCondition_2)
variable {D : Dt} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
  {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ}
theorem subringGtMvPolynomial (h : ∀ o, D.subringInProof_4 M w (u · o)) (p : P.IsHomogeneous j) : D.subringInProof_4 M (w * j) fun y => eval (u y) P :=
  subringGtEval (wt := 1) (fun o => (mul_one w).symm ▸ h o) p
theorem subringGtSub (h : D.subringInProof_4 M k f) (h' : D.subringInProof_4 M k g) : D.subringInProof_4 M k fun y => f y - g y :=
  subringInProof_61 (sumIdentity_26 Finset.univ (F := ![f, fun y => -1 * g y]) fun i _ => (Fin.forall_fin_two
    (p := fun i => D.subringInProof_4 M k (![f, fun y => -1 * g y] i))).2 ⟨h, subringGtMul_2 _ h'⟩ i) fun y _ => by simp [sub_eq_add_neg]
theorem subringGt_2 (h : mvPolynomialInProof_2.submoduleInProof_3 D M η w) (i) : D.subringInProof_4 M w (η · i) := mul_one w ▸ (h.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
theorem mulGtPow_2 [Fintype κ] {v : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : TrdegOverCondition D w v) (p : 0 < k) : TrdegOverCondition D (w * k) fun y i => v y i ^ k :=
  ⟨mul_pos h.1 p, fun j f a => let ⟨C, c⟩ := h.2 (k * j) f (mul_assoc w k j ▸ a); ⟨|C|, fun y m => (c y m).trans (by
    rw [pow_mul]; exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (powLeTotalDegree _ p) j) (by positivity) (abs_nonneg C))⟩⟩
variable (β) in
def row (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Fin (existsFderivContDiff D + 1) → ℂ := Fin.cons (f y) fun i => pderivEqTotalDegree D (β i) f y
variable (c : subalgebraInProof_5 D β cd)
include c
theorem evalEqCons [Fintype σ] (h : ∀ o, D.OpensDifferentiableAtToMulData (u · o)) (p : P.IsHomogeneous d) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = Fin.cons (d * eval (u y) P) fun i => pderivEqTotalDegree D (β i) (fun x => eval (u x) P) y :=
  funext (Fin.cases ((Finset.sum_apply _ _ _).trans (by simpa [row, mul_comm] using congrArg (eval (u y)) p.sum_X_mul_pderiv))
    fun i => (Finset.sum_apply _ _ _).trans (c.evalIdentity_75 h P m i).symm)
theorem mvPolynomialDistinct_3 [Fintype σ] (h : ∀ o, D.OpensDifferentiableAtToMulData (u · o)) (p : P.IsHomogeneous d) (z : ∀ x ∈ D.X, eval (u x) P = 0) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = 0 := (evalEqCons c h p m).trans (funext (Fin.cases (mul_eq_zero_of_right _ (z y m))
      fun i => (c.derivIdentityEventuallyEqEq (g := fun _ => 0) z m i).trans (by simp [pderivEqTotalDegree])))
theorem evalNeZero_24 {u : MatrixMvPolynomialCondition D.n ℝ → Option (Fin (existsFderivContDiff D + 1)) → ℂ} {P} (h : ∀ o, D.OpensDifferentiableAtToMulData (u · o)) (p : P.IsHomogeneous d) (n : P ≠ 0)
    (z : ∀ x ∈ D.X, eval (u x) P = 0) (l : ∀ j < d, ∀ Q, Q.IsHomogeneous j → (∀ x ∈ D.X, eval (u x) Q = 0) → Q = 0) (m : y ∈ D.X)
    (finsuppStrictBound : W.pderivDivisibility D β (fun x i => u x (some i)) y ≠ 0) : ∃ x ∈ D.X, eval (u x) (pderiv none P) ≠ 0 := by
  by_contra! b
  refine n (rangeIdentity_7 p (z y m) fun d0 o => l _ (Nat.sub_one_lt d0.ne') _ p.pderiv (o.rec b fun i => ?_))
  refine (c.vanishingIdealEqIdeal_2 (analyticOnNhdGtEval (RingHom.id ℂ) h _) (c.pderivDivisibility_3 fun i => h (some i)) fun x q => detEqZero_2 (ρ := fun i => row β (u · (some i)) x)
    (a := fun i => eval (u x) (pderiv (some i) P)) ?_ i).resolve_right fun t => finsuppStrictBound (t y m)
  simpa only [Fintype.sum_option, b x q, zero_smul, zero_add] using mvPolynomialDistinct_3 c h p z q
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
