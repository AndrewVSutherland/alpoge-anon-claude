import P.SpecialClosureComplexity.AdicCongruenceSubgroups.MatrixAevalSubalgebra
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
theorem etaleCoordinatesSubmoduleExt [PureShimuraBounds.T.Sc] (hG : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) (hE : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) (hU : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_4) (hF : PureShimura.AdicIndexBounds.T.subalgebraInProof_13) : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_2 := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  obtain ⟨etaleCoordinates, hCE⟩ := hE c
  obtain ⟨prodMapInProof, hCUImpl⟩ := hU c
  obtain ⟨submoduleExt, hCF⟩ := hF c
  refine ⟨(prodMapInProof + submoduleExt + 2) * (prodMapInProof + 1) + RangeStepCondition_2, ?_⟩
  intro n L K _ _ v b hok V h h' r s hz hh hV hDistLeMul h0 hrs hsbImpl
  have hb := oneLeB_2 L v hok
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hCLeSetoidSmul : ∀ k ≤ (prodMapInProof + submoduleExt + 2) * (prodMapInProof + 1) + RangeStepCondition_2, b ^ k * r ≤ b ^ ((prodMapInProof + submoduleExt + 2) * (prodMapInProof + 1) + RangeStepCondition_2) * r :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0
  obtain ⟨hIdealIdentityNotMem, -, -⟩ := hCE n L K v b hok
  have hz' := eqTopIffISup L hz
  have hNegMemIdentity : -h ∈ V := V.neg_mem hDistLeMul
  have hs0 : 0 ≤ s := h0.trans hrs
  have realInProof_59 : ∀ g : GL (Fin n) K, g ∈ subgroupInProof_27 L K → PureShimura.L.MvPolynomialIsHomogeneousCondition L g.1 := fun g hg =>
    ((Submonoid.mem_units_iff _ _).1 (hIdealIdentityNotMem hg).1).1
  constructor
  · intro hcf hz2 hbbInProof hs hsmImpl valuationAlgebraMap_5
    have analyticAtInProof_74 := hCF n L K v b hok V h r (fun i => V ⊓ lo L h' i) Set.univ hz hh hV hDistLeMul h0
      (lt_of_le_of_lt (hCLeSetoidSmul submoduleExt (by nlinarith)) hsmImpl) trivial
      (fun i _ => ⟨inf_le_left, fun x hx y hy => ⟨hV x hx.1 y hy.1, by simpa using addMembership_12 L hx.2 hy.2⟩,
        (valuationAlgebraMap_5 i).1, (valuationAlgebraMap_5 i).2⟩)
    obtain ⟨u, hu, hCastRingHomEqMvPolynomial⟩ := analyticAtInProof_74
    have hr1 : b ^ submoduleExt * r < 1 := lt_of_le_of_lt (hCLeSetoidSmul submoduleExt (by nlinarith)) hsmImpl
    have hB := (hCUImpl n L K v b hok V h (b ^ submoduleExt * r) hz hh hV hDistLeMul (mul_nonneg (hp0 _) h0) (by linarith)).2
    obtain ⟨huG, -, hUnitsIdentity, -, -, -⟩ := hB u hu
    obtain ⟨-, hContinuousAtDistinct, -, -, -, -⟩ := hB u⁻¹ hUnitsIdentity
    have hδ : b ^ prodMapInProof * (b ^ submoduleExt * r) = b ^ (prodMapInProof + submoduleExt) * r := by ring
    have hδ1 : b ^ prodMapInProof * (b ^ submoduleExt * r) ≤ 1 := by
      rw [hδ]; linarith [hCLeSetoidSmul (prodMapInProof + submoduleExt) (by nlinarith)]
    have hMatrixIdentity_43 : matrixInProof_25 v 1 (u⁻¹).1 := matrixInProof_346 v hContinuousAtDistinct hδ1
    have hmuImpl : PureShimura.L.MvPolynomialIsHomogeneousCondition L (u⁻¹).1 := realInProof_59 _ ((subgroupInProof_27 L K).inv_mem huG)
    have hfwdImpl : ∀ i y, y ∈ V ⊓ lo L h i → u.1 *ᵥ y ∈ V ⊓ lo L h' i := fun i y hy => by
      rw [← hCastRingHomEqMvPolynomial i trivial]; exact Submodule.mem_map_of_mem hy
    have hback : ∀ i w, w ∈ V ⊓ lo L h' i → (u⁻¹).1 *ᵥ w ∈ V ⊓ lo L h i := fun i w hw => by
      rw [← hCastRingHomEqMvPolynomial i trivial] at hw
      obtain ⟨z, hz1Impl, rfl⟩ := hw
      simpa [mulVec_mulVec] using hz1Impl
    obtain ⟨h2, hh2Impl⟩ : ∃ h2, h2 = (u⁻¹).1 *ᵥ h' := ⟨_, rfl⟩
    have hHbb : h' ∈ V ⊓ lo L h' 0 :=
      ⟨hbbInProof, leISupOfLeLe_3 L h' 0 ((iffEndMemEigenspaceIff_2 L).2 (by rw [PureShimura.L.valueEqZero_5]; simp))⟩
    have hLinearMapIdentity_2 : h2 ∈ V := by rw [hh2Impl]; exact (hback 0 h' hHbb).1
    have hCombEqSubMem : h2 - h ∈ V := V.sub_mem hLinearMapIdentity_2 hDistLeMul
    have hE1 : ∀ j y, y ∈ V → y ∈ wt L h j → ad L K (h2 - h) *ᵥ y ∈ lo L h (j - 1) := by
      intro j y hy hyw
      have huy := hfwdImpl j y ⟨hy, leISupOfLeLe_3 L h j hyw⟩
      have hw : ad L K h' *ᵥ (u.1 *ᵥ y) - (j : K) • (u.1 *ᵥ y) ∈ V ⊓ lo L h' (j - 1) :=
        ⟨V.sub_mem (hV h' hbbInProof _ huy.1) (V.smul_mem _ huy.1), subMembership_24 L huy.2⟩
      have := (hback (j - 1) _ hw).2
      have e1 : (u⁻¹).1 *ᵥ (ad L K h' *ᵥ (u.1 *ᵥ y)) = ad L K h2 *ᵥ y := by
        rw [mulVec_mulVec, hmuImpl h', ← mulVec_mulVec, mulVec_mulVec y (u⁻¹).1 u.1, hh2Impl]; simp
      have e2 : (u⁻¹).1 *ᵥ ((j : K) • (u.1 *ᵥ y)) = (j : K) • y := by
        rw [mulVec_smul, mulVec_mulVec]; simp
      rw [mulVec_sub, e1, e2] at this
      rw [PureShimura.L.subIdentity, sub_mulVec, (iffEndMemEigenspaceIff_2 L).1 hyw]
      exact this
    have hAdjoinMembership_4 := inclInProof_2 n L K v b hok h hz hh
    choose flipCondition_13 hMvPolynomial_3 hSubring_6 hContinuousEqContinuousOnUniv using fun k : ℤ => hAdjoinMembership_4 {k}
    have hHbb_2 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h hDistLeMul x hx
    have hcen : ∀ k : ℤ, 0 ≤ k → ∀ y ∈ V, ad L K (flipCondition_13 k *ᵥ (h2 - h)) *ᵥ y = 0 := by
      intro k hk y hy
      rw [← iccEqX L hContinuousEqContinuousOnUniv hz y, sumIdentity_380]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hVMembershipIdentity : flipCondition_13 j *ᵥ y ∈ V := vMembership_10 hHbb_2 (hMvPolynomial_3 j) hy
      have hHbb_3 : flipCondition_13 j *ᵥ y ∈ wt L h j := keySubmoduleMem_2 L (hContinuousEqContinuousOnUniv j) hz y
      rw [← mulVecLinKeyEq L (hContinuousEqContinuousOnUniv k) (hContinuousEqContinuousOnUniv (j + k)) hz hHbb_3]
      exact valueEqZero_643 L (hContinuousEqContinuousOnUniv (j + k)) (by omega : j - 1 < j + k) (hE1 j _ hVMembershipIdentity hHbb_3)
    have hk0Impl : ∀ k : ℤ, 0 ≤ k → flipCondition_13 k *ᵥ (h2 - h) = 0 := fun k hk =>
      hcf _ (vMembership_10 hHbb_2 (hMvPolynomial_3 k) hCombEqSubMem) (hcen k hk)
    have hCardEqBy_45 : h2 - h ∈ lo L h (-1) := by
      rw [← iccEqX L hContinuousEqContinuousOnUniv hz (h2 - h)]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : 0 ≤ k
      · rw [hk0Impl k hk]; exact Submodule.zero_mem _
      · exact iSupMonoLe_2 L h (by omega) (leISupOfLeLe_3 L h k (keySubmoduleMem_2 L (hContinuousEqContinuousOnUniv k) hz _))
    set zMod_10 := b ^ (prodMapInProof + submoduleExt + 1) * s with hrm
    have hPowEqPowNonneg_2 : 0 ≤ zMod_10 := mul_nonneg (hp0 _) hs0
    have hdb : subringInProof v zMod_10 (h2 - h) := by
      have e : h2 - h = (u⁻¹).1 *ᵥ (h' - h) + ((u⁻¹).1 - 1) *ᵥ h := by
        rw [hh2Impl, mulVec_sub, sub_mulVec, one_mulVec]; abel
      rw [e]
      refine subringInProof.add (subringInProof_126 v (hMatrixIdentity_43.inlIdentity hs zero_le_one hs0) ?_)
        (subringInProof_126 v (hContinuousAtDistinct.inlIdentity hh (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) h0)) (by linarith)) ?_)
      · rw [hrm, one_mul]; nlinarith [hp (prodMapInProof + submoduleExt + 1)]
      · rw [hδ, hrm]
        calc b ^ (prodMapInProof + submoduleExt) * r * b ≤ b ^ (prodMapInProof + submoduleExt) * s * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (hp0 _)) (by linarith)
          _ = b ^ (prodMapInProof + submoduleExt + 1) * s := by ring
    set b' := b ^ (prodMapInProof + submoduleExt + 2) with hb'
    have hbb' : b ≤ b' := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b' := pow_le_pow_right₀ hb (by omega)
    have hok' : SubringLamCondition L v c b' := ⟨hok.1, le_trans hok.2 (mul_le_mul_of_nonneg_right hbb' (v.ν.nonneg _))⟩
    have hZModEqBy_5 : zMod_10 ≤ b' := by
      rw [hrm, hb']
      calc b ^ (prodMapInProof + submoduleExt + 1) * s ≤ b ^ (prodMapInProof + submoduleExt + 1) * b := mul_le_mul_of_nonneg_left hsbImpl (hp0 _)
        _ = b ^ (prodMapInProof + submoduleExt + 2) := by ring
    have hmem : -(h2 - h) ∈ V ⊓ lo L (-(-h)) (-1) := by
      rw [neg_neg]; exact ⟨V.neg_mem hCombEqSubMem, (lo L h (-1)).neg_mem hCardEqBy_45⟩
    obtain ⟨u', hu', hHuHok⟩ := (hCUImpl n L K v b' hok' V (-h) zMod_10 hz' (subringInProof_126 v (subringInProof_153 v hh) hbb') hV hNegMemIdentity
      hPowEqPowNonneg_2 hZModEqBy_5).1 _ hmem (subringInProof_153 v hdb)
    refine ⟨u, u', subfieldInProof_63 L v hu (hCLeSetoidSmul submoduleExt (by nlinarith)), subfieldInProof_63 L v hu' ?_, ?_⟩
    · rw [hb', hrm, ← mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by nlinarith)) hs0
    · have e : u'.1 *ᵥ h = h2 := by
        have := congrArg Neg.neg hHuHok
        rw [Matrix.mulVec_neg, neg_neg] at this
        rw [this]; abel
      rw [Units.val_mul, ← mulVec_mulVec, e, hh2Impl, mulVec_mulVec]; simp
  · intro u u' hu hu' hh' i
    by_cases hbig : 1 ≤ b ^ ((prodMapInProof + submoduleExt + 2) * (prodMapInProof + 1) + RangeStepCondition_2) * r
    · have triv : ∀ P Q : Submodule K (MatrixMvPolynomialCondition n K), CondSuccCondition v (b ^ ((prodMapInProof + submoduleExt + 2) * (prodMapInProof + 1) + RangeStepCondition_2) * r) P Q :=
        fun P Q x _ t t0 ht => ⟨0, Q.zero_mem, fun k => by simpa using t0, fun k => by
          simpa using (ht k).trans (by nlinarith)⟩
      exact ⟨triv _ _, triv _ _⟩
    push_neg at hbig
    have hbasisInr := (hCUImpl n L K v b hok V h r hz hh hV hDistLeMul h0 (hrs.trans hsbImpl)).2
    have hBs := (hCUImpl n L K v b hok V (-h) s hz' (subringInProof_153 v hh) hV hNegMemIdentity hs0 hsbImpl).2
    obtain ⟨huG, hubImpl, hUnitsIdentity, -, -, -⟩ := hbasisInr u hu
    obtain ⟨-, hContinuousAtDistinct, -, -, -, -⟩ := hbasisInr u⁻¹ hUnitsIdentity
    obtain ⟨hHEIdentity_3, -, hHu_5, -, hSubmoduleMatrixEqBy_3, -⟩ := hBs u' hu'
    obtain ⟨-, -, -, -, hHbb_4, -⟩ := hBs u'⁻¹ hHu_5
    simp only [neg_neg] at hSubmoduleMatrixEqBy_3 hHbb_4
    have hcu : b ^ prodMapInProof * r ≤ b ^ ((prodMapInProof + submoduleExt + 2) * (prodMapInProof + 1) + RangeStepCondition_2) * r := hCLeSetoidSmul prodMapInProof (by nlinarith)
    have hPowEqMulNonneg_13 : 0 ≤ b ^ prodMapInProof * r := mul_nonneg (hp0 _) h0
    have hu1 : matrixInProof_25 v 1 u.1 := matrixInProof_346 v hubImpl (by linarith)
    have hPlaceIdentity_3 : matrixInProof_25 v 1 (u⁻¹).1 := matrixInProof_346 v hContinuousAtDistinct (by linarith)
    have hg : PureShimura.L.MvPolynomialIsHomogeneousCondition L (u * u').1 := realInProof_59 _ ((subgroupInProof_27 L K).mul_mem huG hHEIdentity_3)
    have hlo : lo L h' i = (lo L h i).map (u * u').1.mulVecLin := by rw [hh']; exact mulVecLinIdentity_4 L hg h i
    have keep : ∀ (w : GL (Fin n) K), (∀ i, ∀ y ∈ lo L h i, w.1 *ᵥ y - y ∈ lo L h (i - 1)) →
        ∀ y ∈ lo L h i, w.1 *ᵥ y ∈ lo L h i := fun w hw y hy => by
      have := (lo L h i).add_mem hy (iSupMonoLe_2 L h (by omega) (hw i y hy))
      simpa using this
    refine ⟨fun x hx t t0 ht => ?_, fun x hx t t0 ht => ?_⟩
    · rw [hlo] at hx
      obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨u'.1 *ᵥ z', keep u' hSubmoduleMatrixEqBy_3 z' hz', ?_, ?_⟩
      · have := hPlaceIdentity_3.inlIdentity ht zero_le_one t0
        simpa [mulVec_mulVec] using this
      · have hzt : subringInProof v t (u'.1 *ᵥ z') := by
          have := hPlaceIdentity_3.inlIdentity ht zero_le_one t0
          simpa [mulVec_mulVec] using this
        have e : (u * u').1.mulVecLin z' - u'.1 *ᵥ z' = (u.1 - 1) *ᵥ (u'.1 *ᵥ z') := by
          rw [Matrix.mulVecLin_apply, Units.val_mul, sub_mulVec, one_mulVec, mulVec_mulVec]
        rw [e]
        exact subringInProof_126 v (hubImpl.inlIdentity hzt hPowEqMulNonneg_13 t0) (mul_le_mul_of_nonneg_right hcu t0)
    · have hy : u.1 *ᵥ x ∈ lo L h' i := by
        rw [hlo]
        refine Submodule.mem_map.2 ⟨(u'⁻¹).1 *ᵥ x, keep u'⁻¹ hHbb_4 x hx, ?_⟩
        simp [mulVec_mulVec]
      refine ⟨u.1 *ᵥ x, hy, by simpa using hu1.inlIdentity ht zero_le_one t0, ?_⟩
      have e : x - u.1 *ᵥ x = -((u.1 - 1) *ᵥ x) := by rw [sub_mulVec, one_mulVec]; abel
      rw [e]
      exact subringInProof_153 v (subringInProof_126 v (hubImpl.inlIdentity ht hPowEqMulNonneg_13 t0) (mul_le_mul_of_nonneg_right hcu t0))
end PureShimura.AdicIndexBounds
