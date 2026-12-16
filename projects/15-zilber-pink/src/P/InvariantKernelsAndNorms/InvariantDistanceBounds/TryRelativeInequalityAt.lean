import P.InvariantKernelsAndNorms.WeightFiltrations.LieSkewOfIsCompl
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_12 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority := hEqInProof_47
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_4 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.e3Impl (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.e3Impl (n deltaInProof_3)) localPriority := hEqInProof_47
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_17 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_11 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.e2 n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.e2 n)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_6 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.e3Impl n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.e3Impl n)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_16 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.eeImpl n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.eeImpl n)) localPriority := hEqInProof_47
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
open N.A (submoduleInProof_323 subalgebraInProof_22 ev jMemSubmoduleMatrix addSubgroupToAffine ConstVarSaturationData SubalgebraInsertCondition recInl)
open Module (finrank)
variable {n : ℕ} {D : Dt} {x u E w h : MatrixMvPolynomialCondition D.n ℝ} {P : memPts D.n} {T : ℝ} {S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)}
theorem tryRelativeInequalityAt : MvPolynomialTopCondition_58 := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + e3Impl n) + 1 + 1 := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hδ
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g isHomogeneousIdentity => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := elimEqInl g
  have M := (denProdPos D).existsFiniteDimensionalFinrank x B.1
  have C := Z.C
  have t := B.2.1
  have g0Impl := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.endInProof.rtImpl (D := D)
  obtain ⟨_, e, b, -, O, F, -, b1Impl, b2Impl, b3Impl⟩ := (denProdPos D).fieldIdentity r Z.F Z.D
    (fun b => submoduleIdentity_40 (P := P) a b ▸ fun φ _ m => submoduleMembership (toRMemSubmodule.1 m φ)) B.1
  obtain ⟨st, finrankIdentity_2⟩ := b3Impl Finset.univ (by simp)
  have R := O.triImpl M F Finset.univ
  have submoduleInProof_59 := F.submoduleInProof_59 Finset.univ
  have e1 : ∑ i, e i ∈ submoduleInProof_29 (elimInProof_5 P) a 1 := sum_mem fun i _ => antitoneSubmodule (b1Impl i).1 (b1Impl i).2.2.1
  replace b2Impl := b2Impl.1
  rw [Finset.sum_add_distrib, ← map_sum] at b2Impl
  generalize ∑ i, e i = E, N.A.frameInProof.submoduleSubmodule e (matrixGtEval D x ∘ e) Finset.univ = w at R submoduleInProof_59 st finrankIdentity_2 e1 b2Impl
  have mvPolynomialInProof : ∀ j, matrixGtEval D x (κ j) = -κ j := fun j => lieIff_2.1 (isHomogeneousIdentity.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.vEqZero M (τ := τ) mvPolynomialInProof (fun j => by
    have := (isHomogeneousIdentity.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) isHomogeneousIdentity.killingFormEqZero
  rw [← isHomogeneousIdentity.sum] at f1 f2
  have key : ∀ g, N.IsUnitCondition D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.toPIdentity C Z.F Z.D ?_ e1 (Z.evalGt g0Impl ?_) b2Impl
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.aIdentity (by rw [← mulVec_smul, ← (f1 j).1, colIdentityVecMulTransposeEq u, q]) (isHomogeneousIdentity.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [colIdentityVecMulTransposeEq u, q, mulVec_zero, mulVec_sub, mulVec_add, ← mulVecAddMulVecSmulEq u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, matrixGtEval D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact iffMatrixAddMulVec.1 p
  have mvPolynomialIff : matrixGtEval D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, mvPolynomialInProof, Finset.sum_neg_distrib]
  have e2 : E - matrixGtEval D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have analyticAtInProof := (R.analyticAtInProof M (jMemSubmoduleMatrix.2 R.top)).2
    have l1 := congrArg (matrixGtEval D x) analyticAtInProof
    have l2Impl := sq _ mvPolynomialIff
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, analyticAtInProof, l1] at l2Impl
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • l2Impl
  have G := gen Z B l R submoduleInProof_59 st finrankIdentity_2
  have evalEqSuccAbove : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [jMemSubmoduleMatrix, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, finrankEqProd⟩ := existsBallG B.1 l t ((N.A.submoduleIdentity_81 M R submoduleInProof_59).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (jMemSubmoduleMatrix.2 R.top))
  rw [← hδ] at finrankEqProd
  have matrixLog := (negMulNegMulAssocLe (yMemPts B.1)).trans (powBoundInProof_40 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, cardIdentity_2 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (forallFinTwoSignIdentityMap t t2 (forallFinTwoSignIdentityMap t (finrankEqProd j) matrixLog (C.valueNonneg_12 _)) (mul_nonneg (C.valueNonneg_12 _) (C.valueNonneg_12 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have quantitativeInProof_4 : ∀ j, 𝐐[D, x] (cardIdentity_2 (ν j)) (cardIdentity_2 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := linearMapAddApply t (i := 2 * δ + 3 * n + 8) ((finrankEqProd j).trans (idealBound t (by omega))) ((forallFinTwoSignIdentityMap t (forallFinTwoSignIdentityMap t t2 (powBoundInProof_67 t p.le le_rfl) (sq_nonneg _))
      ((R.ofRealIdentity_5 M).trans matrixLog) (C.valueNonneg_12 _)).trans (idealBound t (by omega)))
    have := C.addIdentity_46 (cardIdentity_2 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, matrixIdentity_39, mul_pow, neg_sq] at this
    linarith [linearMapAddApply t d d]
  refine ⟨fun j => (Z.aIdentity (f1 j).1 (isHomogeneousIdentity.pos j).1).2 fun z => (isHomogeneousIdentity.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨differentiableOnIdentity_2 B.1 R Z.F Z.D st li fun j => (N.A.xDistinct_4 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (iffMulVecLinApplyMulVecNeg (yMemPts B.1)).2 mvPolynomialIff⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using isHomogeneousIdentity.subalgebraGt 1, fun v => (evalEqSuccAbove v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (matrixIdentity_37 _ _).trans_le ((quantitativeInProof_4 j).trans (idealBound t (by omega)))⟩, fun α s0 u primrecGtUnpair ⟨q, q0, q1Impl, d⟩ wittVector u4 => ?_⟩
  · rw [← sq _ (mvPolynomialInProof j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨cardIdentity_2 ⁻¹' S, fun v m => (matrixIdentity_37 _ _).trans_le ((s1 _ m).2.trans (idealBound t (by omega))), (N.A.submoduleIdentity_94 submoduleInProof_59 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := cardIdentity_2) fun v m => (s1 v m).1]
  · have k1Impl := (evalEqSuccAbove E).1 (jMemSubmoduleMatrix.2 R.top)
    have k2Impl := C.lieNegLieEq mvPolynomialIff (k1Impl.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, k1Impl, k2Impl, neg_one_smul, lie_neg, neg_neg]
  replace wittVector : matrixInProof_6 α *ᵥ x = x := wittVector
  have a1 := key _ u.1 wittVector u4
  have a2 : ∀ v, 𝐐[D, x] (v + matrixInProof_6 α *ᵥ v) (v + matrixInProof_6 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := idealIdentityMulVecMulVecEq u.1 x v v
    rw [wittVector] at this
    linarith [C.addIdentity_46 v (matrixInProof_6 α *ᵥ v)]
  have a3 : matrixInProof_6 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, colIdentityVecMulTransposeEq u.1, ← mulVecAddMulVecSmulEq u.1, wittVector, a1]
  have subalgebraInProof_4 : E ≠ 0 := fun z => (isHomogeneousIdentity.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have k1Impl := (isHomogeneousIdentity.pos ⟨0, s0⟩).2.2.2
    have k2Impl := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at k2Impl
    replace k2Impl := k2Impl.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (isHomogeneousIdentity.killingFormEqZero ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at k1Impl
    rw [← sq _ (mvPolynomialInProof _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from k1Impl, ← k2Impl, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => subalgebraInProof_4 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (jMemSubmoduleMatrix.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (laurentSeriesMembership_2 (c := q) ⟨q, rfl⟩ (cardIdentityMemLaurentSeries (ν j))) (matrixMemLaurentSeries d (cardIdentityMemLaurentSeries (ν j)))
  replace hV : cardIdentity_2 V = (q : ℝ) • (cardIdentity_2 (ν j) + matrixInProof_6 α *ᵥ cardIdentity_2 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : cardIdentity_2 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (jMemSubmoduleMatrix.2 (by
    rw [← mulVec_smul, ← jMemSubmoduleMatrix.1 (nm j), colIdentityVecMulTransposeEq u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.xDistinct_4 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = cardIdentity_2 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show cardIdentity_2 V - _ = (q : ℝ) • (z + matrixInProof_6 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, matrixIdentity_39]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.valueNonneg_12 x)) (sq_nonneg (q : ℝ))])
  refine ⟨differentiableOnIdentity_2 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 subalgebraInProof_4
    ((congrArg cardIdentity_2 z).trans (map_zero (mkCardIdentity _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show matrixInProof_6 α *ᵥ cardIdentity_2 V = cardIdentity_2 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← matrixIdentity_125, primrecGtUnpair, show matrixInProof_6 1 = 1 from matrixEqOne, one_mulVec, add_comm]
  have gLePow : cardIdentity_2 V ∈ submoduleInProof_29 (elimInProof_5 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.submoduleDual_2 M R submoduleInProof_59).2 0 z).1
    ((N.A.submoduleIff_38 M R submoduleInProof_59).2 (st z k)) _ (N.A.xMemSubmodule_6 (by norm_num) (jMemSubmoduleMatrix.1 v1)))
  have isDedekindDomainHeightOneSpectrum := totalDegreeIffEval Z gLePow fun i k => (Z.completionIdentity i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (cardIdentity_2 V) (cardIdentity_2 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, matrixIdentity_39]
    exact (forallFinTwoSignIdentityMap t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 q1Impl) 2) ((a2 _).trans (forallFinTwoSignIdentityMap t (i := 2) (by linarith) (quantitativeInProof_4 j) (C.valueNonneg_12 _)))
      (C.valueNonneg_12 _)).trans (idealBound t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at isDedekindDomainHeightOneSpectrum
  refine le_trans ?_ (isDedekindDomainHeightOneSpectrum.trans v6)
  rw [matrixIdentity_37]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((addBound_2 ((denProdPos D).mem _ _ B.1)).valueNonneg_12 _)
end PureShimura.InvariantKernel.U
