module
public import P.GaloisPrimeEstimates.ModulusChanges.DistLeSc
public import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem PairMemDomUpperData.distLeSqrt_2 (sc sc₁ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Lp : ℕ} (finiteTypeEqSpec : κ → TowerConstantsImpl g Lp) (iA tA : κ → ℕ) {m0 v₁ q : ℕ} {M v' adjoinMembership : κ → ℕ} [NeZero m0]
    [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (adjoinMembership k)] [NeZero q]
    (hA : ∀ k, adjoinMembership k = m0 * M k * v₁) (hq : ∀ k, q = adjoinMembership k * v' k)
    (adjoinMembership_3 : ∀ k, w.AtTopMeasureCondition sc₁ 1 (adjoinMembership k) (g.icoIndicator (iA k) (tA k))) (JB : ∀ k, w.AtTopMeasureCondition sc σ q ((finiteTypeEqSpec k).rangeCardBound (iA k)))
    (J : ∀ k, w.MulSemiringActionCarrier sc (M k) (fun τ' => (leRfl_2 σ (g.leRfl (iA k) (tA k)) ((finiteTypeEqSpec k).cardBoundLeRfl (iA k)) τ').of_applyInProof))
    {ρ : ℝ}
    (submoduleZMod_127 : ∀ k (Y : MixedSampleSpace → expIdentity w.D q), IsUniformLocal Y →
      dist (((adjoinMembership_3 k).Y (fun o => zModQ (adjoinMembership k) (Y o)) ⊞₂ ((JB k).Y Y ⊞₂ entropyFiltration w.W (fun o => zMod_18 (adjoinMembership k) (v' k) (Y o)))) ⊞₂
          entropyFiltration w.W (fun o => zModExpIdentity_2 m0 (M k) v₁ (adjoinMembership k) (Y o)))
        (w.pderivIdentity (J k) (fun o => expIdentity_13 m0 (M k) (Y o)) ⊞₂ entropyFiltration w.W (fun o => zModExpIdentity m0 (M k) (v₁ * v' k) (Y o))) ≤ ρ)
    (X : κ → MixedSampleSpace → expIdentity w.D q) (hX : IsUniformLocal fun o k => X k o) :
    dist ((w.spanUniv_2 adjoinMembership_3 (fun k o => zModQ (adjoinMembership k) (X k o)) ⊞₂
          (w.spanUniv_2 JB X ⊞₂ entropyFiltration w.W (fun o k => zMod_18 (adjoinMembership k) (v' k) (X k o)))) ⊞₂
        entropyFiltration w.W (fun o k => zModExpIdentity_2 m0 (M k) v₁ (adjoinMembership k) (X k o)))
      (w.spanUniv_8 J (fun k o => expIdentity_13 m0 (M k) (X k o)) ⊞₂ entropyFiltration w.W (fun o k => zModExpIdentity m0 (M k) (v₁ * v' k) (X k o))) ≤
      ρ * Real.sqrt (Fintype.card κ) := by
  classical
  obtain ⟨hXLeExp, singleInProof_50⟩ := iffCardSubmoduleIndep.1 hX
  have hcone : ∀ k, SmulBoxSpanDisjointUnionRightData (submoduleMatrix_14 w.toSubmoduleMaskElimMaskData (X k)) := fun k => submoduleMatrix_19 w.toSubmoduleMaskElimMaskData (X k)
  have hlowImpl : ∀ k, IsUniformLocal (fun o => zModQ (adjoinMembership k) (X k o)) := fun k =>
    ExportDependsOnTheory.submoduleSubmoduleHA (adjoinMembershipGt (hA k) (hq k) (hXLeExp k))
  have hmid : ∀ k, IsUniformLocal (fun o => expIdentity_13 m0 (M k) (X k o)) := fun k =>
    ExportDependsOnTheory.submoduleSubmoduleHA (expIdentityGt_5 (hA k) (hq k) (hXLeExp k))
  have hfaImpl : ∀ k, (adjoinMembership_3 k).Y (fun o => zModQ (adjoinMembership k) (X k o)) ∈ submoduleMatrix_14 w.toSubmoduleMaskElimMaskData (X k) := fun k =>
    ⟨((adjoinMembership_3 k).fix _ (hlowImpl k)).mono (fun o o' h => congrArg (zModQ (adjoinMembership k)) h), (adjoinMembership_3 k).topInProof_2 _ (hlowImpl k)⟩
  have hfb : ∀ k, (JB k).Y (X k) ∈ submoduleMatrix_14 w.toSubmoduleMaskElimMaskData (X k) := fun k =>
    ⟨(JB k).fix _ (hXLeExp k), (JB k).topInProof_2 _ (hXLeExp k)⟩
  have logHeightInProof_10 : ∀ k {Δ : Type} (f : expIdentity w.D q → Δ), entropyFiltration w.W (fun o => f (X k o)) ∈ submoduleMatrix_14 w.toSubmoduleMaskElimMaskData (X k) :=
    fun k Δ f => ⟨(submoduleMatrix_3 (W := w.W) ((singleInProof_50.1 k).comp f)).mono (fun o o' h => congrArg f h),
      matrixCondition (W := w.W) ((singleInProof_50.1 k).comp f)⟩
  have hfm : ∀ k, w.pderivIdentity (J k) (fun o => expIdentity_13 m0 (M k) (X k o)) ∈ submoduleMatrix_14 w.toSubmoduleMaskElimMaskData (X k) := fun k =>
    (hcone k).spanInProof (s := Finset.univ) (u := fun τ' => (J k τ').Y (fun o => expIdentity_13 m0 (M k) (X k o)))
      (fun τ' _ => ⟨((J k τ').fix _ (hmid k)).mono (fun o o' h => congrArg (expIdentity_13 m0 (M k)) h), (J k τ').topInProof_2 _ (hmid k)⟩)
  have hind : ∀ {Δ : κ → Type} (f : ∀ k, expIdentity w.D q → Δ k), MutuallyIndependent (fun k o => f k (X k o)) := fun f =>
    _root_.ZeroFreeHalfPlane.LocSubmoduleCondition.locLoc singleInProof_50 (fun k o o' h => congrArg (f k) h)
  have prodMulDistribHprod : ∀ {Δ : κ → Type} (f : ∀ k, expIdentity w.D q → Δ k),
      entropyFiltration w.W (fun o k => f k (X k o)) = boxSum Finset.univ (fun k => entropyFiltration w.W (fun o => f k (X k o))) := fun f =>
    (spanIdentity_11 w.toSubmoduleMaskElimMaskData (V := fun k o => f k (X k o)) (hind f) (fun k => (singleInProof_50.1 k).comp (f k))).symm
  rw [prodMulDistribHprod (fun k x => zMod_18 (adjoinMembership k) (v' k) x), prodMulDistribHprod (fun k x => zModExpIdentity_2 m0 (M k) v₁ (adjoinMembership k) x),
    prodMulDistribHprod (fun k x => zModExpIdentity m0 (M k) (v₁ * v' k) x)]
  unfold PairMemDomUpperData.spanUniv_2 PairMemDomUpperData.spanUniv_8
  have hT := fun k => logHeightInProof_10 k (zMod_18 (adjoinMembership k) (v' k))
  have hC := fun k => logHeightInProof_10 k (zModExpIdentity_2 m0 (M k) v₁ (adjoinMembership k))
  have hR := fun k => logHeightInProof_10 k (zModExpIdentity m0 (M k) (v₁ * v' k))
  have hMulLeT_2 := fun k => (hcone k).box _ (hfb k) _ (hT k)
  have hHconeIdentity := fun k => (hcone k).box _ (hfaImpl k) _ (hMulLeT_2 k)
  rw [spanIdentity_54 w.toSubmoduleMaskElimMaskData singleInProof_50 _ _ hfb hT, spanIdentity_54 w.toSubmoduleMaskElimMaskData singleInProof_50 _ _ hfaImpl hMulLeT_2,
    spanIdentity_54 w.toSubmoduleMaskElimMaskData singleInProof_50 _ _ hHconeIdentity hC, spanIdentity_54 w.toSubmoduleMaskElimMaskData singleInProof_50 _ _ hfm hR]
  have hsq := distIdentity_25 w.toSubmoduleMaskElimMaskData singleInProof_50 _ _ (fun k => (hcone k).box _ (hHconeIdentity k) _ (hC k))
    (fun k => (hcone k).box _ (hfm k) _ (hR k))
  have hk := fun k => submoduleZMod_127 k (X k) (hXLeExp k)
  rcases isEmpty_or_nonempty κ with he | hNeInProof
  · have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq.trans (by simp))
    rw [h0]; simp
  · obtain ⟨k₀⟩ := hNeInProof
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle := hsq.le.trans (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card κ * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card κ) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
