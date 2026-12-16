import P.MumfordTateHeights.ThetaFunctions.TraceEnv

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev isAlgClosedIsLocalRing {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem mulVecDotProductEq_15 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : isAlgClosedIsLocalRing (valuationLePow A *ᵥ x) j = A *ᵥ isAlgClosedIsLocalRing x j := by
  ext i
  simp [valuationLePow, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem subringIdentityIdentity_13 (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : subringIdentity (valuationLePow E) x y = ∑ j, subringIdentity E (isAlgClosedIsLocalRing x j) (isAlgClosedIsLocalRing y j) := by
  have : (valuationLePow E).map (Int.cast : ℤ → ℝ) = valuationLePow (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [subringIdentity, this, ← mulVecDotProductEq_15, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem detIdentityIdentity_19 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    detIdentity (valuationLePow E) (valuationLePow J) x = ∑ j, detIdentity E J (isAlgClosedIsLocalRing x j) := by simp only [detIdentity, subringIdentityIdentity_13, mulVecDotProductEq_15]

theorem subringIdentityIdentity_132 (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    eeImpl (subringIdentity (valuationLePow E) x y / 2) = ∏ j, eeImpl (subringIdentity E (isAlgClosedIsLocalRing x j) (isAlgClosedIsLocalRing y j) / 2) := by
  simp only [eeImpl, subringIdentityIdentity_13, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem traceLePow_4 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    subringInProof_7 (valuationLePow E) y (finrankEqSubmodule θ) p = ∏ j, subringInProof_7 E (isAlgClosedIsLocalRing y j) θ (isAlgClosedIsLocalRing p j) := by
  simp only [subringInProof_7, subringIdentityIdentity_132, Finset.prod_mul_distrib]
  rfl

theorem mulIdentity_562 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : valuationLePow A * valuationLePow A = -1 := by
  rw [valuationLePow, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem addSubmonoidInProof_4 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : addSubmonoidInProof E J) : addSubmonoidInProof (valuationLePow E) (valuationLePow J) where
  equivPerm_3 := by
    rw [valuationLePow, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.equivPerm_3)
  aevalIdentity := by
    rw [valuationLePow, det_blockDiagonal, Finset.prod_const]
    exact h.aevalIdentity.pow _
  sq := mulIdentity_562 h.sq
  sym x y := by simp only [subringIdentityIdentity_13, mulVecDotProductEq_15, h.sym (isAlgClosedIsLocalRing x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [detIdentityIdentity_19]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (isAlgClosedIsLocalRing x l) 0
    exacts [by simp [e, detIdentity, subringIdentity], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem prodLeExp {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem intermediateFieldInProof_30 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : intermediateFieldInProof E J θ) : intermediateFieldInProof (valuationLePow E) (valuationLePow J) (finrankEqSubmodule θ) := by
  refine ⟨addSubmonoidInProof_4 T.mNePolynomial, ⟨continuous_finset_prod _ fun j _ => T.differentiableAtGtTop.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (isAlgClosedIsLocalRing x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.differentiableAtGtTop.existsNeZeroInjective (isAlgClosedIsLocalRing q j) (isAlgClosedIsLocalRing w j) using 2 with t
    rw [traceLePow_4, detIdentityIdentity_19, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [integralBound, ← mulVecDotProductEq_15]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ subringInProof_7 E (isAlgClosedIsLocalRing (toSubmoduleInProof a) j) θ = s • θ := fun j =>
      (T.mapsToIdentity (isAlgClosedIsLocalRing a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : subringInProof_7 (valuationLePow E) (toSubmoduleInProof a) (finrankEqSubmodule θ) = (∏ j, s j) • finrankEqSubmodule θ := funext fun p => by
      simp only [traceLePow_4, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem valuationIdentity_8 : MatrixSubringIdentityCondition := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, mulIdentity_131 x y⟩, addSubmonoidInProof_4, fun h => ⟨mulIdentity_562 h.1, fun p q => ?_⟩, intermediateFieldInProof_30,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a inlInr_2 => .prod _ fun j _ => D.int N (isAlgClosedIsLocalRing a j) inlInr_2,
      fun σ N a inlInr_2 => ?_, fun x => prodLeExp fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (isAlgClosedIsLocalRing a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [subringIdentityIdentity_13, Matrix.mul_assoc]
    simp [subringIdentity, Matrix.trace, mul_apply, dotProduct, mulVec, comapIffValuation_3, matrixInProof_4, isAlgebraicIff]
  · rw [valuationLePow, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [finrankEqSubmodule, map_prod]
    exact prodLeExp fun j => D.conj σ N (isAlgClosedIsLocalRing a j) inlInr_2
  · rw [finrankEqSubmodule, map_prod, traceLePow_4, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (isAlgClosedIsLocalRing a j)).trans (by rw [← mulVecDotProductEq_15]; rfl)
  · rw [subringIdentityIdentity_132, subringIdentityIdentity_132, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (isAlgClosedIsLocalRing a j) (isAlgClosedIsLocalRing b j)).trans (by rw [← mulVecDotProductEq_15, ← mulVecDotProductEq_15]; rfl)

end ThetaFunctions
