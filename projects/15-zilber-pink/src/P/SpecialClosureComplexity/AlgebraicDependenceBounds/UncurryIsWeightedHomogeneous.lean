import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ValuationIdentity
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.EqZeroIffMemDifferentiable

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.K
open Matrix MvPolynomial W W.LtPowSelfAddOneLeExpTheory A Filter Topology

variable {D : Dt} {M w r Δ Y : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ}
  {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} {ι : Fin r → σ}
  {A A' : Fin (existsFderivContDiff D + 1) → Fin r → ℂ}
def isHomogeneousMemAlgebraMap (ι : Fin r → σ) (a : Fin r → ℂ) : MvPolynomial σ ℂ := ∑ i, C (a i) * X (ι i)
abbrev sAImpl (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) (j : Fin (existsFderivContDiff D + 1)) : ℂ := ∑ i, A j i * z x i
def AddSubgroupEncardCondition (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ) : Prop := ∀ i, Int D.X Set.univ 1 (z · i) (sAImpl z A)
theorem evalIdentity_69 (a : Fin r → ℂ) (v : σ → ℂ) : eval v (isHomogeneousMemAlgebraMap ι a) = ∑ i, a i * v (ι i) := by
  simp [isHomogeneousMemAlgebraMap]
theorem isHomogeneousInProof_49 (ι : Fin r → σ) (a : Fin r → ℂ) : (isHomogeneousMemAlgebraMap ι a).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X ℂ _).C_mul _
theorem IsSymmSubCondition.x (S : IsSymmSubCondition M w z wt u ι) (i : Fin r) : IsWeightedHomogeneous wt (X (ι i) : MvPolynomial σ ℂ) 1 := by
  exact S.one i ▸ isWeightedHomogeneous_X ℂ wt (ι i)
theorem IsSymmSubCondition.isHomogeneousMemAlgebraMap (S : IsSymmSubCondition M w z wt u ι) (a : Fin r → ℂ) : IsWeightedHomogeneous wt (isHomogeneousMemAlgebraMap ι a) 1 := by
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => (S.x i).C_mul _
theorem mulOneSubring (E : RankMatrixCondition D M w z Δ) : IsSymmSubCondition M w z 1 z id := by
  exact ⟨fun i => (mul_one w).symm ▸ E.isHomogeneousIdentity i, fun _ => rfl, fun _ _ => rfl⟩
theorem subringInProof_104 (E : RankMatrixCondition D M w z Δ) (A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ) (j : Fin (existsFderivContDiff D + 1)) : D.subringInProof_4 M w (sAImpl z A · j) := by
  exact sumIdentity_26 _ fun i _ => subringGtMul_2 _ (E.isHomogeneousIdentity i)
theorem subringPderivDivisibility_2 (pr : InvariantKernel.ClosureRangeCondition) (E : RankMatrixCondition D M w z Δ) (hβ : BsImpl D β) (A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ) :
    D.subringInProof_4 M (w * (existsFderivContDiff D + 1) + 1) (pderivDivisibility D β (sAImpl z A)) := by
  exact (pr D M w _ (sAImpl z A) β id E.pos.2.1 E.pos.2.2.1 (subringInProof_104 E A) hβ).1
theorem xMemT_2 {M' : ℕ} (E : RankMatrixCondition D M w z Δ) (M0 : 0 < M') (S : IsSymmSubCondition M' w z wt u ι) (h : AddSubgroupEncardCondition z A) (T : Subalgebra ℂ (subringPadicAlgCl D.X wt u))
    (hT : submoduleResidueField T) (hs : ∀ j, polynomialMvPolynomial_6 D.X wt u (isHomogeneousMemAlgebraMap ι (A j)) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => tMembership_2 (a := 1) (k := wt o) S.x ((one_mul (wt o)).symm ▸ isWeightedHomogeneous_X ℂ wt o) ?_ hT fun i =>
    tMembership_2 (a := 1) (k := 1) (fun j => S.isHomogeneousMemAlgebraMap (A j)) (S.x i) ?_ hT hs
  · simpa only [eval_X, S.eq] using E.int M' _ _ M0 (S.isHomogeneousIdentity o)
  · simpa only [eval_X, S.eq, evalIdentity_69] using h i
variable (c : subalgebraInProof_5 D β cd) (E : RankMatrixCondition D M w z Δ)
include c E
theorem subalgebraInProof_5.aevalEquivEqMinpoly {M' : ℕ} (S : IsSymmSubCondition M' w z wt u ι) (hd : TotalDegreeTopCondition D.X wt u (existsFderivContDiff D) Y)
    (h : ∀ T, submoduleResidueField T → (∀ j, polynomialMvPolynomial_6 D.X wt u (isHomogeneousMemAlgebraMap ι (A j)) ∈ T) → ∀ x, x ∈ T) {f : MvPolynomial σ ℂ} {k : ℕ}
    (hf : IsWeightedHomogeneous wt f k) : ∃ n ≤ Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D, ∃ H, subringInProof_17 k n H ∧
      (∀ F, polynomialMvPolynomial_6 D.X wt u (aeval (fun o : Option _ => o.elim f fun j => isHomogeneousMemAlgebraMap ι (A j)) F) = 0 ↔ H ∣ F) ∧
      (∀ j F, IsWeightedHomogeneous (valuationSubringInProof_3 k) F j →
        ((∀ y ∈ D.X, eval (fun o : Option _ => o.elim (eval (u y) f) (sAImpl z A y)) F = 0) ↔ H ∣ F)) ∧
      ∀ p, eval p H = 0 → ∃ v ∈ ZcImpl D.X wt u, eval v f = p none ∧ ∀ j, ∑ i, A j i * v (ι i) = p (some j) := by
  have := c.mvPolynomialEqAdjoin S.isHomogeneousIdentity
  obtain ⟨J, hJImpl⟩ := E.imm β c.bs _ AutomorphicForms.P.mvPolynomialEqSum
  have hg : ∀ o : Option (Fin (existsFderivContDiff D + 1)), IsWeightedHomogeneous wt (o.elim f fun j => isHomogeneousMemAlgebraMap ι (A j)) (valuationSubringInProof_3 k o) := fun o => by
    cases o
    exacts [hf, S.isHomogeneousMemAlgebraMap _]
  obtain ⟨-, n, n1, H, h1, h2⟩ := AlgebraicCoordinates.A.aevalEquivEqMinpoly hd _ ((aEqZero_3 fun j => S.x (J j)).2 (by
    simpa only [eval_X, S.eq] using c.adjoinEqTop (fun j => (E.isHomogeneousIdentity (J j)).1.1) AutomorphicForms.P.mvPolynomialEqSum hJImpl)) k _ hg h
  refine ⟨n, n1, H, h1, h2, fun j F hF => ?_, fun p hp => ?_⟩
  · rw [← h2, evalIff_11 (NsmulLeNsmulLeftAddNsmulTheory.isWeightedHomogeneousAeval hg hF)]
    refine forall₂_congr fun y _ => Eq.congr_left ((congrArg (fun x => eval x F) (funext fun o => ?_)).trans (evalIdentity_19 _ _ F).symm)
    cases o <;> simp only [Option.elim, evalIdentity_69, S.eq]
  · obtain ⟨v, v1, v2⟩ := up _ (fun T hT hs => h T hT fun j => hs (some j)) p fun F hF => by
      obtain ⟨G, rfl⟩ := (h2 F).1 hF
      rw [map_mul, hp, zero_mul]
    exact ⟨v, v1, v2 none, fun j => (evalIdentity_69 _ _).symm.trans (v2 (some j))⟩
theorem subalgebraInProof_5.singleMembership (h : ∀ T, submoduleResidueField T → (∀ j, polynomialMvPolynomial_6 D.X 1 z (isHomogeneousMemAlgebraMap id (A j)) ∈ T) → ∀ x, x ∈ T) : AddSubgroupEncardCondition z A := by
  intro i
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.aevalEquivEqMinpoly E (mulOneSubring E) (asIdealEqP E E.pos.2.1 E.pos.2.2.2.1 (mulOneSubring E).isHomogeneousIdentity le_rfl) h ((mulOneSubring E).x i)
  exact h1.int (by simpa using (h2 _ H h1.hom).2 dvd_rfl)
theorem subalgebraInProof_5.existsProj : ∃ A, AddSubgroupEncardCondition z A := by
  have := c.mvPolynomialEqAdjoin (mulOneSubring E).isHomogeneousIdentity
  have e : ∀ (N : Fin (existsFderivContDiff D + 1) → Fin r → ℤ) j, polynomialMvPolynomial_6 D.X 1 z (isHomogeneousMemAlgebraMap id fun i => N j i) = natDegreeEqQ N (fun i => polynomialMvPolynomial_6 D.X 1 z (X i)) j :=
    fun N j => by simp [isHomogeneousMemAlgebraMap, natDegreeEqQ]
  obtain ⟨N, -, h⟩ := proj (τ := Fin (existsFderivContDiff D + 1)) (fun i => polynomialMvPolynomial_6 D.X 1 z (X i)) _ (fun N i => by
    obtain ⟨F, pairIdentity, f1, -, f2⟩ := countImpl (asIdealEqP E E.pos.2.1 E.pos.2.2.2.1 (mulOneSubring E).isHomogeneousIdentity le_rfl) 1
      (fun o => o.elim (X i) fun j => isHomogeneousMemAlgebraMap id fun i => N j i) fun o => by
        cases o
        exacts [(mulOneSubring E).x i, (mulOneSubring E).isHomogeneousMemAlgebraMap _]
    rw [show (fun o : Option (Fin (existsFderivContDiff D + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    exact ⟨F, pairIdentity, f1, by simpa only [e] using aevalEqZero_14 _ (logHeightFinrank_5.2 f2)⟩) Finset.univ
  exact ⟨fun j i => N j i, c.singleMembership E fun T hT hs => gen T fun i => h T hT (fun j => e N j ▸ hs j) i (Finset.mem_univ i)⟩
theorem subalgebraInProof_5.existsMvPolynomialEval_2 (hY : Δ * M ^ D.n ^ 2 * w ^ existsFderivContDiff D ≤ Y) (h : AddSubgroupEncardCondition z A) : ∃ q : MvPolynomial (Fin (existsFderivContDiff D + 1) × Fin r) ℂ,
    eval A.uncurry q ≠ 0 ∧ q.totalDegree ≤ Y * (r * (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D) + 1 + 1) ^ existsFderivContDiff D * 1 ∧
      ∀ A' : Fin (existsFderivContDiff D + 1) → Fin r → ℂ, eval A'.uncurry q ≠ 0 → AddSubgroupEncardCondition z A' := by
  have := c.mvPolynomialEqAdjoin (mulOneSubring E).isHomogeneousIdentity
  have hd := asIdealEqP E E.pos.2.1 E.pos.2.2.2.1 (mulOneSubring E).isHomogeneousIdentity hY
  have h1 : ∀ i, polynomialMvPolynomial_6 D.X 1 z (X i) ^ (Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D) ∈ Ideal.span (Set.range fun j => polynomialMvPolynomial_6 D.X 1 z (isHomogeneousMemAlgebraMap id (A j))) := fun i => by
    obtain ⟨n, n1, H, h1, h2, -⟩ := c.aevalEquivEqMinpoly E (mulOneSubring E) hd (xMemT_2 E E.pos.2.1 (mulOneSubring E) h) ((mulOneSubring E).x i)
    exact Ideal.pow_mem_of_pow_mem _ (h1.finrankEqSubmodule one_pos _ _ (aevalEqZero_14 _ ((h2 H).2 dvd_rfl))) n1
  generalize Y * (existsFderivContDiff D + 1) ^ existsFderivContDiff D = n at h1
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := idealMembership_2 hd (fun a j => isHomogeneousMemAlgebraMap id (a.curry j)) (fun _ => 1) (fun _ _ => (mulOneSubring E).isHomogeneousMemAlgebraMap _) 1 (fun y _ j =>
    ⟨isHomogeneousMemAlgebraMap (Prod.mk j) (z y), (isHomogeneousInProof_49 _ _).totalDegree_le, fun a => by simp [evalIdentity_69, mul_comm]⟩) (r * n + 1) (fun _ => by omega)
    A.uncurry (logPos_2 _ n _ h1 (by simp))
  exact ⟨q, q1Impl, q2Impl, fun A' h' => c.singleMembership E (integrableOnGtRel (g := fun j => isHomogeneousMemAlgebraMap id (A' j)) (fun _ => (mulOneSubring E).isHomogeneousMemAlgebraMap _) (r * n) (q3Impl A'.uncurry h'))⟩
theorem subalgebraInProof_5.consGtSub (hy : y ∈ D.X) (a : Fin r → ℂ) (ha : a ⬝ᵥ z y = 1) : ∃ l : Fin (existsFderivContDiff D) → Fin r → ℂ,
    AddSubgroupEncardCondition z (Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a) := by
  have := c.mvPolynomialEqAdjoin (mulOneSubring E).isHomogeneousIdentity
  obtain ⟨A, hA⟩ := c.existsProj E
  have h0 := xMemT_2 E E.pos.2.1 (mulOneSubring E) hA
  obtain ⟨n, -, H, h1, h2, -⟩ := c.aevalEquivEqMinpoly E (mulOneSubring E) (asIdealEqP E E.pos.2.1 E.pos.2.2.2.1 (mulOneSubring E).isHomogeneousIdentity le_rfl) h0 ((mulOneSubring E).isHomogeneousMemAlgebraMap a)
  obtain ⟨p, -, hp⟩ := normLePow _ (mul_ne_zero (X_ne_zero 0) (optionEquivLeftNeZero
    (fun e => h1.mon.ne_zero (by rw [e, map_zero])) h2 fun e => by
      have := (evalIff_11 ((mulOneSubring E).isHomogeneousMemAlgebraMap a)).1 e y hy
      rw [evalIdentity_69] at this
      exact one_ne_zero (ha.symm.trans this)))
  generalize (fun i => (p i : ℂ)) = x at hp
  rw [map_mul, eval_X, evalIdentity_120] at hp
  let L : (Fin r → ℂ) →ₗ[ℂ] subringPadicAlgCl D.X 1 z := Fintype.linearCombination ℂ fun i => polynomialMvPolynomial_6 D.X 1 z (X i)
  have hL : ∀ a, polynomialMvPolynomial_6 D.X 1 z (isHomogeneousMemAlgebraMap id a) = L a := fun a => by simp [isHomogeneousMemAlgebraMap, L, Fintype.linearCombination_apply, ← smul_eq_C_mul]
  have h3 := h1.hom
  rw [show valuationSubringInProof_3 1 = 1 from funext fun o => by cases o <;> rfl] at h3
  refine ⟨fun j => x 0 • A j.succ - x j.succ • A 0, c.singleMembership E fun T hT hs => h0 T hT ?_⟩
  simp only [hL] at hs ⊢
  have h4 : ∀ j, x 0 • L (A j) - x j • L (A 0) ∈ T := fun j => by
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using T.add_mem (hs j.succ) (T.smul_mem (hs 0) ((x 0 • A j.succ - x j.succ • A 0) ⬝ᵥ z y))
  have h5 : L (A 0) ∈ T := by
    refine ackMembership h3 _ (right_ne_zero_of_mul hp) T hT (fun o => o.elim (x 0 • L a) fun j => x 0 • L (A j) - x j • L (A 0))
      (fun o => by cases o; exacts [T.smul_mem (hs 0) _, h4 _]) _ ?_
    have h6Impl := NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (algebraMap ℂ _) h3 (algebraMap ℂ _ (x 0)) fun o : Option _ =>
      polynomialMvPolynomial_6 D.X 1 z (o.elim (isHomogeneousMemAlgebraMap id a) fun j => isHomogeneousMemAlgebraMap id (A j))
    rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (h2 H).2 dvd_rfl, mul_zero] at h6Impl
    refine Eq.trans (congrArg (fun x => aeval x H) (funext fun o => ?_)) h6Impl
    cases o <;> simp [hL, Algebra.smul_def]
  exact fun j => xMemT_4 T (c := x 0) (left_ne_zero_of_mul hp) (by simpa using T.add_mem (h4 j) (T.smul_mem h5 (x j)))
set_option maxHeartbeats 800000 in
theorem subalgebraInProof_5.pderivDivisibilityNeZero (pr : InvariantKernel.ClosureRangeCondition) (sd : IsOpenDifferentiableOnCondition_4) (hy : y ∈ D.X) : ∃ A, AddSubgroupEncardCondition z A ∧ sAImpl z A y = Fin.cons 1 0 ∧ IsCompactSubMembershipCondition M z 1 (sAImpl z A · 0) ∧
    ∀ x ∈ D.X, (∀ j : Fin (existsFderivContDiff D), sAImpl z A x j.succ = 0) → sAImpl z A x 0 ≠ 0 → pderivDivisibility D β (sAImpl z A) x ≠ 0 := by
  obtain ⟨a, ha, hd⟩ : ∃ a : Fin r → ℂ, a ⬝ᵥ z y = 1 ∧ IsCompactSubMembershipCondition M z 1 fun x => a ⬝ᵥ z x := by
    obtain ⟨a, h1, h2⟩ := E.spanBoundLeK y hy
    refine ⟨(a ⬝ᵥ z y)⁻¹ • a, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h1], fun ε ε0 => ?_⟩
    obtain ⟨K, k1Impl, k2Impl, k3⟩ := h2 _ (mul_pos (norm_pos_iff.2 h1) ε0)
    refine ⟨K, k1Impl, k2Impl, fun x hx => ?_⟩
    beta_reduce
    rw [smul_dotProduct, norm_smul, norm_inv, pow_one, inv_mul_le_iff₀ (norm_pos_iff.2 h1), ← mul_assoc]
    exact k3 x hx
  have torsionPoints_4 := fun i => (E.isHomogeneousIdentity i).1.1
  let B : (Fin (existsFderivContDiff D) → Fin r → ℂ) → Fin (existsFderivContDiff D + 1) → Fin r → ℂ := fun l => Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a
  let ζ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ := fun x => z x - (a ⬝ᵥ z x) • z y
  have e1 : ∀ l x (j : Fin (existsFderivContDiff D)), sAImpl z (B l) x j.succ = ∑ i, l j i * ζ x i := fun l x j => by
    show (l j - (l j ⬝ᵥ z y) • a) ⬝ᵥ z x = l j ⬝ᵥ (z x - (a ⬝ᵥ z x) • z y)
    rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have lamInProof_89 : ∀ i, D.OpensDifferentiableAtToMulData (ζ · i) := fun i => (submoduleInProof_44 D).sub_mem (torsionPoints_4 i) ((submoduleInProof_44 D).mul_mem (subringInProof_104 E (B 0) 0).1.1 ((submoduleInProof_44 D).algebraMap_mem _))
  have hUncurry : ζ y = 0 := by simp [ζ, ha]
  have kroneckerMapEqTrace : ∀ l, ∀ x ∈ D.X, (∀ j : Fin (existsFderivContDiff D), sAImpl z (B l) x j.succ = 0) → sAImpl z (B l) x 0 ≠ 0 →
      (∀ ξ, of l *ᵥ fderiv ℂ (fun v => ζ (mvPolynomialEqAeval D β v)) (cd x) ξ = 0 → ξ = 0) → pderivDivisibility D β (sAImpl z (B l)) x ≠ 0 := fun l x hx h1 h2 h3 => by
    refine (aIdentity_57 _ _).2 fun t ξ h => ?_
    have h4 := h3 ξ (funext fun j => by
      have := h j.succ
      simp only [h1, zero_mul, zero_add] at this
      simp only [e1, c.sumIdentity_218 lamInProof_89 _ hx, Finset.sum_mul, mul_assoc] at this
      simpa only [mulVec, dotProduct, of_apply, c.fderivEqSum lamInProof_89 hx, Finset.mul_sum, Pi.zero_apply] using Finset.sum_comm.trans this)
    exact ⟨by simpa [h4, h2] using h 0, h4⟩
  have Bd : ∀ j i, Differentiable ℂ fun l => B l j i := fun j i => by
    cases j using Fin.cases <;> simp only [B, Fin.cons_zero, Fin.cons_succ, dotProduct] <;> fun_prop
  obtain ⟨l₀, h0⟩ := c.consGtSub E hy a ha
  obtain ⟨q, q1Impl, -, q2Impl⟩ := c.existsMvPolynomialEval_2 E le_rfl h0
  obtain ⟨l₁, h1⟩ : ∃ l, pderivDivisibility D β (sAImpl z (B l)) y ≠ 0 := by
    obtain ⟨J, hJImpl⟩ := E.imm β c.bs y hy
    obtain ⟨g, hg⟩ := (fderiv ℂ (fun v => ζ (mvPolynomialEqAeval D β v)) (cd y)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun ξ h => ((aIdentity_57 _ _).1 hJImpl (-∑ i, pderivEqTotalDegree D (β i) (sAImpl z (B 0) · 0) y * ξ i) ξ fun j => by
        have h2 := (c.fderivEqSum lamInProof_89 hy ξ (J j)).symm.trans (congrFun h (J j))
        have h3 : ∀ i, pderivEqTotalDegree D (β i) (ζ · (J j)) y = pderivEqTotalDegree D (β i) (z · (J j)) y - pderivEqTotalDegree D (β i) (sAImpl z (B 0) · 0) y * z y (J j) := fun i =>
          (c.hasImpl (lamInProof_89 _) hy i).unique ((c.hasImpl (torsionPoints_4 _) hy i).sub ((c.hasImpl (subringInProof_104 E (B 0) 0).1.1 hy i).mul_const _))
        simp only [h3, sub_mul, Finset.sum_sub_distrib, mul_right_comm _ (z y (J j)), ← Finset.sum_mul] at h2
        exact Eq.trans (by simp only [Function.comp]; ring) h2).2)
    exact ⟨LinearMap.toMatrix' g, kroneckerMapEqTrace _ y hy (fun j => (e1 _ y j).trans (by simp [hUncurry])) (ha.trans_ne one_ne_zero) fun ξ h =>
      (LinearMap.congr_fun hg ξ).symm.trans ((LinearMap.toMatrix'_mulVec g _).symm.trans h)⟩
  have d1 : Differentiable ℂ fun l => eval (B l).uncurry q := by
    simp only [eval_eq', Function.uncurry]
    fun_prop
  have d2 : Differentiable ℂ fun l => pderivDivisibility D β (sAImpl z (B l)) y := by
    simp only [c.pderivDivisibilityGt torsionPoints_4 _ hy]
    fun_prop
  obtain ⟨l, l1, l2Impl, expLeNorm⟩ := (sd _ _ _ (fun v => ζ (mvPolynomialEqAeval D β v)) c.op (differentiableOn_pi.2 fun i => c.differentiableAtGtTop.1 (lamInProof_89 i))).exists_mem_open
    ((isOpen_ne_fun d1.continuous continuous_const).inter (isOpen_ne_fun d2.continuous continuous_const)) (both d1 d2 q1Impl h1)
  refine ⟨B l, q2Impl _ l2Impl, funext fun j => ?_, hd, fun x hx h2 h3 => ?_⟩
  · cases j using Fin.cases
    exacts [ha, (e1 _ y _).trans (by simp [hUncurry])]
  by_cases h4 : ζ x = 0
  · obtain ⟨γ, hγ, rfl⟩ := E.sep y hy x hx ⟨_, h3, sub_eq_zero.1 h4⟩
    rw [(subringPderivDivisibility_2 pr E c.bs _).2 γ hγ y hy]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_pow E.pos.2.2.2.1.ne' ((c.castGt E hγ).1 y hy))) expLeNorm
  · refine kroneckerMapEqTrace l x hx h2 h3 (l1 _ (c.inv x hx).1 ?_ ?_) <;> simp only [(c.inv x hx).2]
    exacts [h4, funext fun j => (e1 l x j).symm.trans (h2 j)]

end PureShimura.AlgebraicCoordinates.K
