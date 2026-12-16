import P.ArithmeticHyperbolicity.HyperbolicCones.EqnConditionIffEqn

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.HomogeneousMulVecCramerTheory

variable {k N : ℕ}

section Algebra
variable {R : Type}

private def graphJacobianMinorMatrix (g : Fin k → Fin N → R) (β : Fin k → Fin N) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun a b => g a (β b)

private theorem graphJacobianMinorMatrixIdentity (g : Fin k → Fin N → R) (β : Fin k → Fin N) (b : Fin k) (l : Fin N) :
    ((graphJacobianMinorMatrix g β).updateCol b fun a => g a l) = graphJacobianMinorMatrix g (Function.update β b l) := by
  ext a c
  by_cases h : c = b
  · subst h; simp [graphJacobianMinorMatrix]
  · simp [graphJacobianMinorMatrix, h]

variable [CommRing R]

private def graphJacobianMinorMatrixDet (g : Fin k → Fin N → R) (β : Fin k → Fin N) (l : Fin N) : Fin N → R :=
  fun m => (if m = l then (graphJacobianMinorMatrix g β).det else 0) -
    ∑ b, if β b = m then ((graphJacobianMinorMatrix g β).updateCol b fun a => g a l).det else 0

private theorem mapSubMapSumGt {S : Type} [CommRing S] (f : R →+* S) (g : Fin k → Fin N → R)
    (β : Fin k → Fin N) (l m : Fin N) :
    f (graphJacobianMinorMatrixDet g β l m) = graphJacobianMinorMatrixDet (fun a i => f (g a i)) β l m := by
  simp only [graphJacobianMinorMatrixDet, graphJacobianMinorMatrixIdentity, map_sub, map_sum, apply_ite f, map_zero, RingHom.map_det]
  rfl

private theorem valueEqZero_1113 (g : Fin k → Fin N → R) (β : Fin k → Fin N) (l : Fin N) (a : Fin k) :
    g a ⬝ᵥ graphJacobianMinorMatrixDet g β l = 0 := by
  have hc : ∀ b, ((graphJacobianMinorMatrix g β).updateCol b fun a => g a l).det =
      (graphJacobianMinorMatrix g β).cramer (fun a => g a l) b := fun b => (Matrix.cramer_apply _ _ _).symm
  have hmul : ∑ x, g a (β x) * (graphJacobianMinorMatrix g β).cramer (fun a => g a l) x = (graphJacobianMinorMatrix g β).det * g a l := by
    have := congrFun (Matrix.mulVec_cramer (graphJacobianMinorMatrix g β) (fun a => g a l)) a
    simpa [Matrix.mulVec, dotProduct, graphJacobianMinorMatrix] using this
  have hswap : ∑ m, g a m * ∑ b, (if β b = m then (graphJacobianMinorMatrix g β).cramer (fun a => g a l) b else 0) =
      ∑ b, g a (β b) * (graphJacobianMinorMatrix g β).cramer (fun a => g a l) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [mul_ite]
  simp only [dotProduct, graphJacobianMinorMatrixDet, hc, mul_sub, Finset.sum_sub_distrib, hswap, hmul]
  simp [mul_ite, mul_comm]

private theorem matrixIdentity_686 (g : Fin k → Fin N → R) (β : Fin k → Fin N) (V : Fin N → R)
    (hV : ∀ a, g a ⬝ᵥ V = 0) : ∑ l, V l • graphJacobianMinorMatrixDet g β l = (graphJacobianMinorMatrix g β).det • V := by
  have hc : ∀ l b, ((graphJacobianMinorMatrix g β).updateCol b fun a => g a l).det =
      (graphJacobianMinorMatrix g β).cramer (fun a => g a l) b := fun l b => (Matrix.cramer_apply _ _ _).symm
  have hzeroImpl : ∀ b, ∑ l, V l * (graphJacobianMinorMatrix g β).cramer (fun a => g a l) b = 0 := by
    intro b
    have : (∑ l, V l • fun a => g a l) = 0 := by
      funext a
      simpa [Finset.sum_apply, dotProduct, mul_comm] using hV a
    have h2 := congrFun (congrArg (graphJacobianMinorMatrix g β).cramer this) b
    simpa [map_sum, map_smul, Finset.sum_apply] using h2
  funext m
  have hswap : ∑ l, V l * ∑ b, (if β b = m then (graphJacobianMinorMatrix g β).cramer (fun a => g a l) b else 0) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : β b = m
    · simpa [h] using hzeroImpl b
    · simp [h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, graphJacobianMinorMatrixDet, hc, mul_sub, Finset.sum_sub_distrib, hswap]
  simp [mul_ite, mul_comm]

end Algebra


section Homogeneous
variable {σ : Type}

private theorem detIsHomogeneous_2 (A : Matrix (Fin k) (Fin k) (MvPolynomial σ ℂ)) (w : Fin k → ℕ)
    (hA : ∀ a b, (A a b).IsHomogeneous (w a)) : A.det.IsHomogeneous (∑ a, w a) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have hprodImpl : (∏ i, A (τ i) i).IsHomogeneous (∑ a, w a) := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => A (τ i) i) (fun i => w (τ i))
      (fun i _ => hA _ _)
    rwa [Equiv.sum_comp τ w] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · simpa [h] using hprodImpl
  · simpa [h, Units.smul_def] using hprodImpl.neg

private theorem isHomogeneousInProof_60 (g : Fin k → Fin N → MvPolynomial σ ℂ) (w : Fin k → ℕ)
    (hg : ∀ a i, (g a i).IsHomogeneous (w a)) (β : Fin k → Fin N) (l m : Fin N) :
    (graphJacobianMinorMatrixDet g β l m).IsHomogeneous (∑ a, w a) := by
  have hMatrixGt : ∀ β', (graphJacobianMinorMatrix g β').det.IsHomogeneous (∑ a, w a) :=
    fun β' => detIsHomogeneous_2 _ w fun a b => hg a (β' b)
  unfold graphJacobianMinorMatrixDet
  refine MvPolynomial.IsHomogeneous.sub ?_ (MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_)
  · split_ifs
    · exact hMatrixGt β
    · exact MvPolynomial.isHomogeneous_zero ..
  · split_ifs
    · rw [graphJacobianMinorMatrixIdentity]; exact hMatrixGt _
    · exact MvPolynomial.isHomogeneous_zero ..

end Homogeneous

private theorem valueEqZero_1155 (g : Fin k → Space N) (hg : ¬ LinearIndependent ℂ g) (β : Fin k → Fin N)
    (l : Fin N) : graphJacobianMinorMatrixDet g β l = 0 := by
  have h0 : ∀ β', (graphJacobianMinorMatrix g β').det = 0 := fun β' => by
    by_contra h
    exact hg (RankMatrixHcolsTheory.linearIndependentInProof_4 g β' h)
  funext m
  simp [graphJacobianMinorMatrixDet, graphJacobianMinorMatrixIdentity, h0]

variable {n : ℕ}

theorem mvPolynomialIffSubmodule_2 (C : Cone N n) : ∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ),
    (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.pts, ∀ V,
      C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l)) := by
  classical
  let d : Fin C.count → ℕ := fun j => Classical.choose (C.homogeneous j)
  have hd : ∀ j, (C.eqn j).IsHomogeneous (d j) := fun j => Classical.choose_spec (C.homogeneous j)
  let G : (Fin C.naturalInProof_8 → Fin C.count) → Fin C.naturalInProof_8 → Fin N → MvPolynomial (Fin N) ℂ :=
    fun μ a l => MvPolynomial.pderiv l (C.eqn (μ a))
  let deg : (Fin C.naturalInProof_8 → Fin C.count) → ℕ := fun μ => ∑ a, (d (μ a) - 1)
  let e := Finset.univ.sup deg
  let ι := (Fin C.naturalInProof_8 → Fin C.count) × (Fin C.naturalInProof_8 → Fin N) × Fin N × Fin N
  let τ : ι → Fin N → MvPolynomial (Fin N) ℂ := fun q m =>
    MvPolynomial.X q.2.2.2 ^ (e - deg q.1) * graphJacobianMinorMatrixDet (G q.1) q.2.1 q.2.2.1 m
  refine ⟨Fintype.card ι, e, fun r => τ ((Fintype.equivFin ι).symm r), ?_, ?_⟩
  · intro r m
    show (τ ((Fintype.equivFin ι).symm r) m).IsHomogeneous e
    generalize (Fintype.equivFin ι).symm r = q
    obtain ⟨μ, β, l, i⟩ := q
    have hle : deg μ ≤ e := Finset.le_sup (Finset.mem_univ μ)
    have := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (e - deg μ)).mul
      (isHomogeneousInProof_60 (G μ) (fun a => d (μ a) - 1) (fun a i => (hd (μ a)).pderiv) β l m)
    rwa [Nat.sub_add_cancel hle] at this
  · intro y hy V
    have hrange : (Set.range fun r l => MvPolynomial.eval y (τ ((Fintype.equivFin ι).symm r) l)) =
        Set.range fun q l => MvPolynomial.eval y (τ q l) :=
      (Fintype.equivFin ι).symm.surjective.range_comp fun q l => MvPolynomial.eval y (τ q l)
    rw [hrange]
    have periodPair : ∀ q : ι, (fun m => MvPolynomial.eval y (τ q m)) =
        (y q.2.2.2 ^ (e - deg q.1)) • graphJacobianMinorMatrixDet (fun a => evalLeUniv (C.eqn (q.1 a)) y) q.2.1 q.2.2.1 := by
      intro q
      funext m
      simp only [τ, map_mul, map_pow, MvPolynomial.eval_X, mapSubMapSumGt, Pi.smul_apply, smul_eq_mul]
      rfl
    have hT : ∀ W : Space N, C.EqnCondition y W ↔ W ∈ LinearMap.ker (Matrix.of fun j => evalLeUniv (C.eqn j) y).mulVecLin := by
      intro W
      simp [Cone.EqnCondition, funext_iff, Matrix.mulVec, dotProduct]
    constructor
    · intro hV
      obtain ⟨μ, hμ, -⟩ := RankMatrixHcolsTheory.zMemPts C hy
      obtain ⟨β, hβ⟩ := RankMatrixHcolsTheory.matrixNeSubmodule _ hμ
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra h
        exact hy.1 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
      have hsum := matrixIdentity_686 (fun a => evalLeUniv (C.eqn (μ a)) y) β V fun a => hV (μ a)
      have hc : y i ^ (e - deg μ) * (graphJacobianMinorMatrix (fun a => evalLeUniv (C.eqn (μ a)) y) β).det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hi) hβ
      have hV' : V = (y i ^ (e - deg μ) * (graphJacobianMinorMatrix (fun a => evalLeUniv (C.eqn (μ a)) y) β).det)⁻¹ •
          ∑ l, V l • fun m => MvPolynomial.eval y (τ (μ, β, l, i) m) := by
        simp_rw [periodPair, smul_comm (V _) (y i ^ _), ← Finset.smul_sum, hsum, smul_smul]
        rw [inv_mul_cancel₀ hc, one_smul]
      rw [hV']
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨(μ, β, l, i), rfl⟩
    · intro hV
      rw [hT]
      refine Submodule.span_le.2 ?_ hV
      rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, ← hT]
      show C.EqnCondition y (fun m => MvPolynomial.eval y (τ q m))
      rw [periodPair]
      intro j
      rw [dotProduct_smul]
      by_cases hq : LinearIndependent ℂ fun a => evalLeUniv (C.eqn (q.1 a)) y
      · have := (RankMatrixHcolsTheory.eqnConditionIffEqn C hy q.1 hq
          (graphJacobianMinorMatrixDet (fun a => evalLeUniv (C.eqn (q.1 a)) y) q.2.1 q.2.2.1)).2
          (fun a => valueEqZero_1113 (fun a => evalLeUniv (C.eqn (q.1 a)) y) q.2.1 q.2.2.1 a)
        rw [this j, smul_zero]
      · rw [valueEqZero_1155 _ hq, dotProduct_zero, smul_zero]

end Arithmetic.Hyperbolic.HomogeneousMulVecCramerTheory
