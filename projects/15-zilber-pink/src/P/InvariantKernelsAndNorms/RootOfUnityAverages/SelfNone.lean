import P.InvariantKernelsAndNorms.RootOfUnityAverages.NoneAbsSub
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixSubring
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
theorem addBound_633 (w : MatrixSubringCondition_30) (ι : Type) [Fintype ι] : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 (Fintype.card ι)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c₀ : ℕ) => ∀ C : ℕ, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 (Fintype.card ι)).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (e : Fin c₀ → ℕ) => ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).instMaxInProof fun c₀ w C => (w (C + 7)).instMaxInProof fun e w u χ u1 h0 p => ?_
  have τ := Real.log_pos u1
  obtain ⟨s, a, φ, e0, n, h⟩ := w _ (fun i => -Real.log (χ i) / 2) τ
  have s1 : ∀ i : Option ι, ∑ x, |(Pi.single i 1 : Option ι → ℤ) x| = 1 := fun i => by
    simp [Pi.single_apply, apply_ite abs]
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → φ i + φ j - φ k - φ l = 0) ∧ (0 < a i + a j - a k - a l →
      (C + 7 : ℕ) * e s * Real.log u ≤ φ i + φ j - φ k - φ l) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e1 : ∀ i, φ (Function.invFun a (a i - a none + a none)) = φ i := fun i => by
    rw [sub_add_cancel]
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring)
    linarith
  have e2 : (1 : ℝ) * Real.log u ≤ e s * Real.log u := mul_le_mul_of_nonneg_right (by exact_mod_cast e0) τ.le
  have e3Impl : 0 ≤ C * (e s * Real.log u) := by positivity
  have u0 : 0 < u := by linarith
  simp only [Nat.cast_add, add_mul, mul_assoc, Nat.cast_ofNat] at h4
  replace n := fun i => abs_le.1 (n i)
  refine ⟨s, fun i => a i - a none, fun b => φ (Function.invFun a (b + a none)) - φ none, e0, sub_self _,
    sub_eq_zero.2 (by simpa only [sub_self] using e1 none), fun i => ?_, fun i j k l q => le_of_not_gt fun r => ?_,
    fun i j k q => ?_, fun i j q => ?_⟩
  · have := n none
    simp only [h0, Real.log_one] at this
    simp only [e1]
    rw [← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_log (pow_pos u0 _), Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith [n i]
  · have := Real.log_le_log (mul_pos (p k) (p l)) q
    rw [Real.log_mul (pow_pos u0 4).ne' (mul_pos (p i) (p j)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne', Real.log_pow] at this
    push_cast at this
    linarith [n i, n j, n k, n l, (h4 i j k l).2 (by linarith)]
  · simp only [e1]
    linarith [(h4 i j k none).1 (by linarith)]
  · simp only [e1]
    linarith [(h4 i none j none).2 (by linarith)]
theorem matrixSubringRelativeInequalityAt (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (w : MatrixSubringCondition_30) : MatrixSubringCondition_9 := fun n => by
  choose c toAffinePoint c0 mk using fun m => (R.matrixSubring_22 fractionRingAlgebraMap l2Impl m).ex
  obtain ⟨k, hk, bkImpl⟩ : ∃ k : ℕ → ℕ, (∀ m, (c m)⁻¹ < (2 : ℝ) ^ k m) ∧ ∀ m, PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.subringInProof_5 (k m)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 4) :=
    ⟨fun m => ⌈(c m)⁻¹⌉₊, fun m => (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self), fun m => inferInstance⟩
  choose c₀ hRelativeInequalityAtIdentity hw using fun m => (addBound_633 w (Fin m)).ex
  have smImpl : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e be he using fun m => (hw m (10 * C)).ex
  have b1Impl : ∀ m, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.subringInProof_5 (Fintype.card (Fin (c₀ m)))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 10) := fun m => inferInstance
  have b2Impl : ∀ m s, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.subringInProof_5 (e m s)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 10) := fun m s =>
    have h1 : PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) ((PureShimuraBounds.SizeBounds.subringInProof_5 (Fintype.card (Fin m))).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 (10 * C))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 1) :=
      inferInstance
    PureShimuraBounds.SizeBounds.RelativeInequalityAt.subringLinearMap (x := PureShimuraBounds.SizeBounds.Bd.evalIdentity_31 (T := PureShimuraBounds.SizeBounds.subringInProof_5 (e m)) (fun _ h => h s)
      (x := PureShimuraBounds.SizeBounds.Bd.subInProof_2 (x := be m) (y := PureShimuraBounds.SizeBounds.Bd.subInProof_2 (x := h1) (y := PureShimuraBounds.SizeBounds.Bd.self))))
  have bs : ∀ m, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.subringInProof_5 (∑ s, e m s)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 11) := fun m =>
    have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.FamImpl Finset.univ (e m)) _ :=
      PureShimuraBounds.SizeBounds.Bd.instFam (x := PureShimuraBounds.SizeBounds.Bd.subInProof_2 (x := b1Impl m) (y := PureShimuraBounds.SizeBounds.Bd.self)) (y := fun s => PureShimuraBounds.SizeBounds.Bd.subInProof_2 (x := b2Impl m s) (y := PureShimuraBounds.SizeBounds.Bd.self))
    PureShimuraBounds.SizeBounds.RelativeInequalityAt.subringLinearMap (x := PureShimuraBounds.SizeBounds.Bd.mprInProof (s := Finset.univ) (f := e m))
  obtain ⟨submoduleInProof_138, hE, cardFactorial_2⟩ : ∃ submoduleInProof_138 : ℕ → ℕ, (∀ m, submoduleInProof_138 m = ∑ s, e m s) ∧
    ∀ m, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.subringInProof_5 (submoduleInProof_138 m)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 11) := ⟨_, fun _ => rfl, bs⟩
  have factorialBoundIdentity : ∀ m, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.subringInProof_5 ((k m + m + 1) * (10 * submoduleInProof_138 m))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 12) :=
    fun m => inferInstance
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * submoduleInProof_138 m), fun D X _ _ d l =>
    ⟨Finset.univ.image fun s => ((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s),
      Finset.card_image_le.trans ((Finset.card_fin _).trans_le (smImpl c₀ _ l)), fun y m => ?_⟩⟩
  obtain ⟨P, χ, wt⟩ := mk _ _ (TorCondition.posDefInProof m)
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (X + 2) ^ (k D.n + D.n + 1) := ⟨_, rfl⟩
  have pu : ∀ i ≤ k D.n + D.n + 1, (X + 2 : ℝ) ^ i ≤ u := fun i a => hu ▸ idealBound Y a
  have primrecGtUnpair := (pow_one _).ge.trans (pu 1 (by omega))
  have u1 : 1 < u := by linarith
  obtain ⟨up, lo⟩ := elimLeMul (c0 _) ((hk _).le.trans ((pow_le_pow_left₀ zero_le_two Y _).trans (pu _ (by omega)))) m wt
  have p : ∀ i : Option _, 0 < i.elim 1 χ := fun o => o.rec one_pos wt.2.1
  obtain ⟨s, a, ψ, e0, a0, p0, h1, h2, h3, h4⟩ := he _ u _ u1 rfl p
  have C0 := addBound_2 m
  have d1 : |matrixIdentity_10 D| ≤ u := le_trans (by rw [matrixIdentity_10]; exact_mod_cast d.trans (by omega)) primrecGtUnpair
  obtain ⟨F, E⟩ := N.A.submoduleDual C0 u1.le p up lo rfl a0 h2 (fun i j => elimEqM (laurentSeriesMembership (elimMemLaurentSeries i) (elimMemLaurentSeries j)))
    (fun i j => mIdentity (elimMemLaurentSeries i) (elimMemLaurentSeries j)) (fun i => elimEqM (cardIdentityMemLaurentSeries _)) matrixIdentityIdentity_6 matrixIdentityNeZero_2 (sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2)
  obtain ⟨h, g1, g2⟩ := N.A.aevalEqPolynomial C0 F E (N.A.bMemRange C0 F E) ψ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    exact q ▸ h3 i j k q) (by
    rintro _ ⟨i, rfl⟩ ⟨j, q⟩
    have := h3 i j none (by omega)
    rw [a0, p0, q] at this
    linarith)
  have algebraMapIdentity_3 : ((((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s) : ℕ) : ℝ) = u ^ (10 * e D.n s) := by rw [hu]; norm_cast
  have S : TotalDegreeCondition (mvPolynomialIff D) (matrixGtEval D y) (elimInProof_5 P) a ψ h (C * Real.log (u ^ (10 * e D.n s))) := ⟨C0, F, E, g1, fun i => by
    obtain ⟨v, r, q⟩ := N.A.addMembership_10 C0 F E _ _ (submoduleMembership_8 i)
    convert sub_mem (N.A.comapSubgroupInProof C0 F E g2 _ _ q) (Submodule.smul_mem _ (ψ (a (some i))) q) using 1
    rw [lie_sub, g2 _ v r]
    module, ⟨a0, p0, mul_nonneg C.cast_nonneg (Real.log_nonneg (one_le_pow₀ u1.le))⟩, fun i j q =>
    le_trans (le_of_eq (by rw [Real.log_pow]; push_cast; ring)) (h4 i j q)⟩
  have t2 : X + 2 ≤ u ^ (10 * e D.n s) := primrecGtUnpair.trans (le_self_pow₀ u1.le (by omega))
  have B : MatrixEncardCondition D (inlInProof D (-h) y) P (u ^ (10 * e D.n s)) := ⟨(denProdPos D).mem _ _ m, Y.trans t2, fun i => by
    rw [← (denProdPos D).xMembership_11 h, (denProdPos D).inv]
    refine (N.A.powUnboundedOfOneLtOneLtTwo C0 u1.le p up lo S (by positivity) h1 ?_ ((denProdPos D).mulEqDiagonal_2 h) i).trans
      ((pow_add u 6 _).ge.trans (pow_le_pow_right₀ u1.le (by omega)))
    rw [Fintype.card_fin]
    exact (normLeHouse le_rfl Y).trans (pu _ (by omega))⟩
  rw [← algebraMapIdentity_3] at S t2 B
  have r : ∀ b ∈ insert 0 (Set.range (a ∘ some)), ∃ i, b = a i := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨none, a0.symm⟩, ⟨some i, rfl⟩]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), by exact_mod_cast t2, ?_, inlInProof D (-h) y, h,
    ⟨by exact_mod_cast B.2.1, B.maximalIdealIdentity le_rfl, (iffMulVecLinApplyMulVecNeg (yMemPts B.1)).2 (inlIdentity_38 g1 (by rw [neg_lie, lie_self, neg_zero])),
      ((denProdPos D).inv h y).symm⟩, P, a ∘ some, ψ, (dualIff (submoduleIdentity_40 a)).2 ⟨F, E⟩, fun i => ?_, p0, fun b q c q' => ?_⟩
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (smImpl (fun m => (k m + m + 1) * (10 * submoduleInProof_138 m)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (hE D.n).symm))
  · rw [submoduleIdentity_40, ← elimEqCardIdentity, matrixIdentity_37]
    exact ⟨B.2.2 i, S.triImpl i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.completionIdentity i j
theorem selfInProof_2 (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) : MvPolynomialTopCondition_160 := fun _ => matrixSubringRelativeInequalityAt fractionRingAlgebraMap l2Impl
end PureShimura.InvariantKernel.U
