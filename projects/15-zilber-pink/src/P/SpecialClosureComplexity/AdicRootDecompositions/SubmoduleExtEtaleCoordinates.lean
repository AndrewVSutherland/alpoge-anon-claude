import P.SpecialClosureComplexity.AdicRootDecompositions.SubmoduleExtEtaleCoordinates2
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)
section sigmaInProof_10
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]
variable [CharZero K]
end sigmaInProof_10
section valMul_6
variable {R : Type} [Ring R]
end valMul_6
section valMul_5
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end valMul_5
section sigmaInProof_9
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K}
end sigmaInProof_9
section valMul_4
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end valMul_4
section valMul_10
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]
end valMul_10
section valMul
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end valMul
section valMul_2
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end valMul_2
section valMul_7
variable {R : Type} [Ring R]
end valMul_7
section valMul_9
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end valMul_9
section valMul_3
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end valMul_3
section valMul_8
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)
end valMul_8
theorem submoduleExtEtaleCoordinates_2 [PureShimuraBounds.T.Sc] (distCone : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_2) (hU : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_4) (hE : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) (hG : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) : PureShimura.AdicIndexBounds.T.MatrixLieCondition := by
  intro c
  obtain ⟨submoduleExt, hCF⟩ := distCone c
  obtain ⟨prodMapInProof, hCUImpl⟩ := hU c
  obtain ⟨etaleCoordinates, hCE⟩ := hE c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  refine ⟨2 * (etaleCoordinates + RangeStepCondition_2 + submoduleExt + prodMapInProof + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hU' := hCUImpl n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hEImpl := hCE n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hg : SubringAdjoinCondition L l β RangeStepCondition_2 c := inclInProof_2 n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  intro k hk
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hLogEqLogNonneg_7 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := powBoundInProof_255 β
  have hb0Impl : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hUnderIdentity : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos hAlgebraMapNeZero _
  obtain ⟨hMulNonneg, hMemUnitsIff_3, -, hValMul, hValMul_5⟩ := kMemMvPolynomial d hk
  obtain ⟨hKMembership_2, hk1Impl, hki⟩ := gMemMatrix hMulNonneg
  obtain ⟨hPowEqBy_40, hMatrix_36⟩ := matrixInProof_668 hMulNonneg
  obtain ⟨⟨hLinearMapEqInfEqRight, hCenIdentity⟩, realInProof_40, hCenIdentity_2⟩ := cenIdentity_3 hKMembership_2
  have hce := mulIdentity_404 hMemUnitsIff_3
  have hMulEqCommute : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have complexInProof_8 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have tendstoInProof_16 : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) d.h := d.valuationLePow.1 d.h (by simp)
  have hDistLeMul : d.h ∈ LinearMap.range d.e.mulVecLin := (linearMapIff_4 d).2 d.ty.1.mem.1
  have hz := d.ty.1.cardIdentityEqZero.1
  have hFinrankEqIsIntegralClosure : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 hUnderIdentity)
  have hz2 : Zd L c (k⁻¹.1 *ᵥ d.h) := unfoldEqTopIff_3 (g := k⁻¹) hCenIdentity hz
  have hLinearMapIdentity_2 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (linearMapIff_4 d).2 (by
    rw [mulVec_mulVec, hMulEqCommute, ← mulVec_mulVec, d.ty.1.mem.1])
  have hkkImpl : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have basisInProof_18 : subringInProof (subIffIdeal l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := hMatrix_36.inlIdentity tendstoInProof_16 (abs_nonneg _) hb0Impl
    rw [hFinrankEqIsIntegralClosure, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ hUnderIdentity (pow_le_pow_right₀ lBound_9 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have hsbImpl : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left hb0Impl (inv_le_one_of_one_le₀ (one_le_pow₀ lBound_9))
  have hSubmoduleExtEqBy : ((l : ℝ) ^ β) ^ submoduleExt ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ lBound_9 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have hbrImpl : ((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos hAlgebraMapNeZero _), one_mul]
    exact hSubmoduleExtEqBy.trans_lt (pow_lt_pow_right₀ hLogEqLogNonneg_7 (by have := d.ok.2; omega))
  have argumentInProof_6 : ∀ i, CondSuccCondition (subIffIdeal l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := comapMulVecLinMem_4 hLinearMapEqInfEqRight (Submodule.mem_inf.1 hx).2; rwa [hkkImpl] at this
      obtain ⟨y, hy, hysImpl, hyeImpl⟩ := subringInProof_182 (inv_mem hValMul) i _ hkx s hs (by simpa using hk1Impl.inlIdentity hxs zero_le_one hs)
      refine ⟨y, hy, hysImpl, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at hyeImpl; exact hyeImpl
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(linearMapIff_4 d).2 ?_, comapMulVecLinMem_4 hCenIdentity hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, hMulEqCommute, ← mulVec_mulVec, (linearMapIff_4 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', hh2Impl⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz tendstoInProof_16 (lieSub_11 d) hDistLeMul hr0 hrs hsbImpl).1
    (aEqZero_23 d) hz2 hLinearMapIdentity_2 basisInProof_18 hbrImpl argumentInProof_6

  have hSubmoduleExtIdentity_2 : ((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := hbrImpl.le.trans hb1
  have hCoeffIdentity_12 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hLamEqBy_5 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have hSubIdentity_15 : ((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hb0Impl (by rw [mul_inv_le_iff₀ hUnderIdentity, one_mul]; exact hSubmoduleExtEqBy)
  have hSubringIdentity_15 : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using tendstoInProof_16 i
  have hUuImpl := (hU' _ d.h _ hz tendstoInProof_16 (lieSub_11 d) hDistLeMul hCoeffIdentity_12 hSubmoduleExtIdentity_2).2 u hu
  have hHUIdentity_2 := (hU' _ (-d.h) _ (unfoldEqTopIff_2 hz) hSubringIdentity_15 (lieSub_11 d) (neg_mem hDistLeMul) hLamEqBy_5 hSubIdentity_15).2 u' hu'
  have hHUIdentity_4 := (hU' _ d.h _ hz tendstoInProof_16 (lieSub_11 d) hDistLeMul hCoeffIdentity_12 hSubmoduleExtIdentity_2).2 u⁻¹ hUuImpl.2.2.1
  have hHUIdentity_3 := (hU' _ (-d.h) _ (unfoldEqTopIff_2 hz) hSubringIdentity_15 (lieSub_11 d) (neg_mem hDistLeMul) hLamEqBy_5 hSubIdentity_15).2 u'⁻¹ hHUIdentity_2.2.2.1
  have huG : u ∈ G L ℚ_[l] := hEImpl.1 hUuImpl.1
  have hHEIdentity_3 : u' ∈ G L ℚ_[l] := hEImpl.1 hHUIdentity_2.1
  have hDerivativeIdentity_2 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem hKMembership_2 huG) hHEIdentity_3
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← hh2Impl, hkkImpl]
  have hwk : w * k = k * w := Units.ext (by simpa using complexInProof_8)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [mulIdentity_518 d hEImpl.2.1 hu]; group
  have e3Impl : k * u * (w * u') = k * u * u' * w := by rw [mulIdentity_518 d hEImpl.2.1 hu']; group
  have hEvalEqZero : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans e3Impl)
  have hPowStrictBound_2 : ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := powLeNorm_2 d (prodMapInProof + submoduleExt + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have hIsCoprimeIffSupEq : ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (hPowStrictBound_2.trans (normBoundInProof_95 (l := l)).2)
  have hSubMemPow : ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ hUnderIdentity (pow_le_pow_right₀ lBound_9 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have hPowEqMinLeRight : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [hFinrankEqIsIntegralClosure]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matrixInProof_382 hUuImpl.2.1 hSubMemPow
  have hPlaceIdentity_3 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := hHUIdentity_2.2.1; rw [hε2] at this; exact this
  have hk1' := matrixInProof_382 hPowEqBy_40 hPowEqMinLeRight
  have hku : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using matrixMax hk1Impl hu1 hk1' hε0 hε0
  have hg1 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using matrixMax (matrixInProof_667 hku hIsCoprimeIffSupEq) hPlaceIdentity_3 hku hε0 hε0
  have hv1 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := hHUIdentity_3.2.1; rw [hε2] at this; exact this
  have hv2Impl := matrixInProof_382 hHUIdentity_4.2.1 hSubMemPow
  have hOneIdentity_14 := matrixInProof_382 hMatrix_36 hPowEqMinLeRight
  have hvu : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using matrixMax (matrixInProof_667 hv1 hIsCoprimeIffSupEq) hv2Impl hv1 hε0 hε0
  have hDir_3 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using matrixMax (matrixInProof_667 hvu hIsCoprimeIffSupEq) hOneIdentity_14 hvu hε0 hε0
  obtain ⟨m₁, hm₁, hValMul_6⟩ := subgroupEqAdd d hDerivativeIdentity_2 hgh hEvalEqZero hε0 hg1 hDir_3 hPowStrictBound_2
  have hSubmoduleExtEqBy_2 : ((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (submoduleExt + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (submoduleExt + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ lBound_9 (by
        calc C / 2 * β + β * (submoduleExt + 1) = (C / 2 + (submoduleExt + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ hUnderIdentity, le_inv_mul_iff₀ (pow_pos hAlgebraMapNeZero _)]; exact key
  have hUn := subfieldInProof_90 hHUIdentity_2.2.2.1 hSubmoduleExtEqBy_2

  obtain ⟨realInProof_49, -⟩ := subgroupMemInfMem d
  have hgcImpl := (cenIdentity_3 hDerivativeIdentity_2).2.1
  have hAddLeLog : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, realInProof_40 _ d.cut.1]
  have hMulEqSubMul : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, hCenIdentity_2 _ d.cut.1]
  have squarefreeInProof_10 := (mulIdentity_824 d hu).2
  have hScIdentity_7 := mulIdentity_824 d hu'
  have naturalInProof_39 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, hAddLeLog, mul_assoc k.1, squarefreeInProof_10, mul_assoc, hScIdentity_7.2]
  obtain ⟨k₂, hValMul_3, hValMul_2⟩ : ∃ k₂ : SubsemiringDepSubringCondition n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, addEqOne_9 (Units.mul_inv k) (realInProof_40 _ d.cut.1) d.cut.2.1, addEqOne_9 (Units.inv_mul k) (hCenIdentity_2 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have hMulEqUnits_2 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, hValMul_6, hValMul_3]; exact addIdentity_380 (Units.inv_mul _) (hgcImpl _ d.cut.1) naturalInProof_39)
  have hMulEqUnits_5 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, hValMul_3]
    exact addIdentity_501 ((cenIdentity_3 hHEIdentity_3).2.1 _ d.cut.1) hAddLeLog hScIdentity_7.2 hScIdentity_7.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [hMulEqUnits_2, ← hMulEqUnits_5, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have filterMembership_4 := (commuteInProof_28 d (d.cut.1 d.x)).1
  have zeroRe := (mulIdentity_407 d).1
  have hIndepGt_2 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left filterMembership_4.symm).eq.trans zeroRe
  have hMulIdentity_180 : ∀ κ : FlipCondition n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ algebraMapK => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, filterMembership_4.eq, zeroRe]
    have l2Impl : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, algebraMapK, mul_assoc, hIndepGt_2]
    have hAddIdentity_154 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, l2Impl, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [hAddIdentity_154]
  have hvImpl : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, hValMul_3]; exact hMulIdentity_180 _ hAddLeLog
  have hviImpl : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, hValMul_2]
    exact hMulIdentity_180 _ hMulEqSubMul
  have A1 := matrixSubring_16 d (C := C) (by omega) hValMul_5 hPowEqBy_40 hvImpl
  have A2 := matrixSubring_16 d (C := C) (by omega) (κ := k⁻¹) (inv_mem hValMul_5) hMatrix_36 hviImpl
  have hSubgroupIdentity_4 : m₁ ∈ G L ℚ_[l] := (gMemMatrix (Subgroup.mem_inf.1 hm₁).1).1
  have hMulMemIdentity_5 : k₂ ∈ G L ℚ_[l] := hMulEqUnits_2 ▸ mul_mem (inv_mem hSubgroupIdentity_4) hDerivativeIdentity_2
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖ from
      gMemMvPolynomial_6 (mul_mem (mul_mem (inv_mem realInProof_49) hMulMemIdentity_5) realInProof_49) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     gMembership_17 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, hEquivIdentity⟩ := hUuImpl.2.2.1
    rw [hs, prodIdentity_71]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := hEquivIdentity q hq
    exact mulMembership_23 d (by omega) hg hEImpl.1 hEImpl.2.1 hEImpl.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, hUn, ?_⟩
  rw [hX]; exact mul_mem hA hB
end PureShimura.AdicIndexBounds
