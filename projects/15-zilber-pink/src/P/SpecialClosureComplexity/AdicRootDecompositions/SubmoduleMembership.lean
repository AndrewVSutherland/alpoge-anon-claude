import P.SpecialClosureComplexity.AdicCongruenceSubgroups.InvZpowDec
import P.PureShimuraVarieties.AdelicGaloisAction.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.MemISupOfMemInvNegOneTheory
open Matrix Finset PureShimura.L PureShimura.LT PureShimura.SpecialClosureComplexity.R ToValInvZpowTheory
open InvariantKernel (matrixInProof_8)
variable {n : ℕ} {L : LieLattice n} {T S : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (R : MemLineSpanInclData L T) {a y : MatrixMvPolynomialCondition n ℂ} {e w M : FlipCondition n ℂ}

theorem primrecGtEncode (j : Fin R.m) (y : MatrixMvPolynomialCondition n ℂ) : ∃ t : ℂ, t • R.z j = R.π j *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
theorem sumIdentityMulVecSumEq (h : a ∈ T) (j : Fin R.m) (y : MatrixMvPolynomialCondition n ℂ) : R.π j *ᵥ colIdentity L a y = R.α j a • R.π j *ᵥ y := by
  rw [colIdentity, sumIdentity_396 R h, mulVec_sum, sum_eq_single j (fun k _ d => ?_) (by simp)]
  · obtain ⟨t, e⟩ := primrecGtEncode R j y
    rw [← e, mulVec_smul, mulVec_smul, (R.continuousLinearMapProj j).2.1]
  · obtain ⟨t, e⟩ := primrecGtEncode R k y
    rw [← e, mulVec_smul, mulVec_smul, (R.continuousLinearMapProj k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem arrIdentity (j : Fin R.m) : R.α j (ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j)) = 2 := ((R.co j).2.2 j).1.trans (by rw [(R.co j).2.1]; norm_num)
theorem yMemT_2 (h : ∀ j, R.π j *ᵥ y = 0) : y ∈ T := by simpa [h] using (R.dec y).1
include R in
theorem yMemT (h : ∀ s ∈ T, colIdentity L s y = 0) : y ∈ T := yMemT_2 R fun j => by
  have := sumIdentityMulVecSumEq R (R.co j).1 j y
  rw [h _ (R.co j).1, mulVec_zero, arrIdentity] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
theorem tNotMem (j : Fin R.m) : R.z j ∉ T := fun m => (R.continuousLinearMapProj j).1 ((R.continuousLinearMapProj j).2.1.symm.trans ((R.continuousLinearMapProj j).2.2.2 _ m))
theorem aevalNeIdeal {i : Fin R.m} (h : ∀ s ∈ T, colIdentity L s y = R.α i s • y) : y = R.π i *ᵥ y := by
  have k : ∀ j, j ≠ i → R.π j *ᵥ y = 0 := fun j d => by_contra fun z => d (R.inj _ _ fun s m => smul_left_injective ℂ z
    ((sumIdentityMulVecSumEq R m j y).symm.trans (by rw [h s m, mulVec_smul])))
  have := (h _ (R.co i).1).symm.trans (sumIdentity_396 R (R.co i).1 y)
  rw [sum_eq_single i (fun j _ d => by rw [k j d, smul_zero]) (by simp), arrIdentity] at this
  exact smul_right_injective _ two_ne_zero this
theorem traceLeCard (i : M * M = M) (c : ∀ s ∈ T, ∀ x, M *ᵥ colIdentity L s x = colIdentity L s (M *ᵥ x)) (j : Fin R.m) :
    M *ᵥ R.z j = R.z j ∨ M *ᵥ R.z j = 0 := by
  obtain ⟨t, k⟩ := primrecGtEncode R j (M *ᵥ R.z j)
  rw [← aevalNeIdeal R fun s m => by rw [← c s m, colIdentity, ((R.mulEqDiagonal_2 s m).2 j).1, mulVec_smul]] at k
  have := congrArg (M *ᵥ ·) k
  simp only [mulVec_smul, mulVec_mulVec, i] at this
  by_cases z : M *ᵥ R.z j = 0
  · exact Or.inr z
  · rw [smul_left_injective ℂ z (this.trans (one_smul _ _).symm), one_smul] at k
    exact Or.inl k.symm
include R in
theorem aevalEqZero_16 (h : a ∈ T) (t : ⨆ i : ℤ, wt L a i = ⊤) : ∃ c, Zd L c a := by
  have k : ∀ j, ∃ k : ℤ, R.α j a = k := fun j => by_contra fun d => (R.continuousLinearMapProj j).1 ((R.continuousLinearMapProj j).2.1.symm.trans
    ((t.ge.trans (iSup_le fun i y m => (sumIdentityMulVecSumEq_2 R h m j).resolve_right fun e => d ⟨i, e⟩) :
      _ ≤ LinearMap.ker (R.π j).mulVecLin) trivial))
  choose k hk using k
  refine ⟨∑ j, (k j).natAbs, top_unique fun y _ => ?_⟩
  rw [← sub_add_cancel y (∑ j, R.π j *ᵥ y)]
  refine add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by constructor <;> omega) (addLeN.2 (by
    rw [(R.mulEqDiagonal_2 a h).1 _ (R.dec y).1, Int.cast_zero, zero_smul])))) (sum_mem fun j _ => Submodule.mem_iSup_of_mem (k j)
      (Submodule.mem_iSup_of_mem ?_ (addLeN.2 ?_)))
  · have := single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    constructor <;> omega
  · obtain ⟨t, e⟩ := primrecGtEncode R j y
    rw [← e, mulVec_smul, ((R.mulEqDiagonal_2 a h).2 j).1, hk, smul_comm]
theorem topUniqueMulVecMulVec (h : ad L ℂ a ^ 3 = ad L ℂ a) : Zd L 1 a := top_unique fun y _ => by
  have k : ad L ℂ a *ᵥ ad L ℂ a *ᵥ ad L ℂ a *ᵥ y = ad L ℂ a *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', h]
  have m : ∀ (i : ℤ) x, |i| ≤ 1 → ad L ℂ a *ᵥ x = (i : ℂ) • x → x ∈ ⨆ i ∈ Set.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), wt L a i := fun i x p q =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (abs_le.1 p) (addLeN.2 q))
  rw [show y = (y - ad L ℂ a *ᵥ ad L ℂ a *ᵥ y) + (2 : ℂ)⁻¹ • ((ad L ℂ a *ᵥ ad L ℂ a *ᵥ y + ad L ℂ a *ᵥ y) +
    (ad L ℂ a *ᵥ ad L ℂ a *ᵥ y - ad L ℂ a *ᵥ y)) by module]
  exact add_mem (m 0 _ (by simp) (by rw [mulVec_sub, k]; simp)) (Submodule.smul_mem _ _ (add_mem
    (m 1 _ (by simp) (by rw [mulVec_add, k, add_comm, Int.cast_one, one_smul]))
    (m (-1) _ (by simp) (by rw [mulVec_sub, k, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]))))
theorem topEqAlg {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a b : MatrixMvPolynomialCondition n ℂ) : lamNeZero_2 L (k.1 *ᵥ a) b = lamNeZero_2 L a (k⁻¹.1 *ᵥ b) := mulIff_9.1 (by
  rw [← MvPolynomialIsHomogeneousCondition.isKillingDistinct (show MvPolynomialIsHomogeneousCondition L k.1 from g.1.1) k.mul_inv, mul_assoc _ k.1, k.mul_inv, mul_one, MvPolynomialIsHomogeneousCondition.isKillingDistinct (show MvPolynomialIsHomogeneousCondition L k.1 from g.1.1) k.mul_inv]) a b
theorem mulVecAddAddCommEq (s : SubringCoeffCondition L S) (i : ∀ a, w *ᵥ w *ᵥ a = a) (o : ∀ a b, lamNeZero_2 L (w *ᵥ a) b = lamNeZero_2 L a (w *ᵥ b)) {f : MatrixMvPolynomialCondition n ℂ →+ MatrixMvPolynomialCondition n ℂ}
    {f' : MatrixMvPolynomialCondition n ℂ → MatrixMvPolynomialCondition n ℂ} (k : ∀ a b, lamNeZero_2 L a (f' b) = 0 → lamNeZero_2 L (f a) b = 0) (p : ∀ b, w *ᵥ b = b → w *ᵥ f b = f b)
    (p' : ∀ b, w *ᵥ b = b → w *ᵥ f' b = f' b) (a : MatrixMvPolynomialCondition n ℂ) : w *ᵥ f a = f (w *ᵥ a) := by
  have q : ∀ b, w *ᵥ (b + w *ᵥ b) = b + w *ᵥ b := fun b => by rw [mulVec_add, i, add_comm]
  have h1 := p _ (q a)
  have h2 : f (a - w *ᵥ a) + w *ᵥ f (a - w *ᵥ a) = 0 := s.mulEqZero fun b => by
    have := k (a - w *ᵥ a) (b + w *ᵥ b) ((sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((o a _).trans (by rw [p' _ (q b)])).symm))
    rwa [lamNeZero_2, add_dotProduct, show (w *ᵥ _) ⬝ᵥ _ = _ from o _ b, ← dotProduct_add, ← mulVec_add]
  rw [map_add, mulVec_add] at h1
  rw [map_sub, mulVec_sub] at h2
  linear_combination (norm := module) (2 : ℂ)⁻¹ • (h1 + h2)
theorem mvPolynomialIffMatrix (h : subalgebraValuationSubring L S e) (s : SubringCoeffCondition L S) {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a0 : a ≠ 0) (a1 : e *ᵥ a = a) (f : k.1 *ᵥ a = a)
    (m : ∀ x b, e *ᵥ b = b → e *ᵥ colIdentity L (k.1 *ᵥ e *ᵥ x) b = colIdentity L (k.1 *ᵥ e *ᵥ x) b) (b : MatrixMvPolynomialCondition n ℂ) :
    e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b :=
  h.min (LinearMap.eqLocus (e.mulVecLin ∘ₗ k.1.mulVecLin) k.1.mulVecLin) (fun x u b v r => by
    change e *ᵥ k.1 *ᵥ _ = k.1 *ᵥ _
    rw [h.arithmeticActionImpl s (s.sub x u) r, colIdentity, MvPolynomialIsHomogeneousCondition.colIdentity (show MvPolynomialIsHomogeneousCondition L k.1 from g.1.1)]
    exact m x _ v) a (by change e *ᵥ k.1 *ᵥ a = k.1 *ᵥ a; rw [f, a1]) a1 a0 b
theorem vMemSubmodule_5 {m m' : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin m') (Fin n) ℚ} (h : ∀ b, A *ᵥ b = 0 → B *ᵥ b = 0)
    (k : matrixInProof_8 A *ᵥ y = 0) : matrixInProof_8 B *ᵥ y = 0 :=
  integralBoundBound (W := LinearMap.ker A.mulVecLin) (V := ⊥) (fun b m => (matrixIdentity_62 B b).trans (by rw [h b m, map_zero])) y
    (toCMemIntegralBound.2 fun φ => funext fun i => by
      simpa [matrixInProof_8, mulVec, dotProduct, map_sum, ← Rat.smul_def] using congrArg φ (congrFun k i))
theorem submoduleMembership_63 {D : Dt} {ω : FlipCondition D.n ℂ} (h : ω ∈ cenImpl D.L ℂ) : ω ∈ Submodule.span ℂ (matrixInProof_8 '' W.TrdegOverCondition_2 D) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  rw [show ω = ∑ b ∈ univ.biUnion fun p : _ × _ => (B.repr (ω p.1 p.2)).support, B b • matrixInProof_8 (ω.map (B.coord b)) from ext fun i j => by
    rw [← B.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (subset_biUnion_of_mem (fun p : _ × _ => (B.repr (ω p.1 p.2)).support) (mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
    exact sum_congr rfl fun b _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun x => ext fun i j => ?_, rfl⟩)
  have := congrArg (B.coord b) (congrFun₂ (h (linearMapCompLeft _ x)) i j)
  simp only [algebraMapIdentity_14, mul_apply, map_apply, map_sum, ← Algebra.smul_def, mul_comm (ω _ _), map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (B.coord b _)] using this

end PureShimura.AdicIndexBounds.MemISupOfMemInvNegOneTheory
