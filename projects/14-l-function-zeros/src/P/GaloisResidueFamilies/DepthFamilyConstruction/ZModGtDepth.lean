module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ZModLePow
public import P.GaloisResidueFamilies.DepthFamilyConstruction.SubmoduleGt
public import P.ResidueConePoints.ProfileSpans.MatrixEqZero
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ExpIdentityLeCard
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ZModLeMul
public import P.GaloisResidueFamilies.DepthFamilyConstruction.MatrixDist
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistGt3
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisReductionEstimates.LiftingModels.PosEqTop
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixBound
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsPrimesTowerConstants
public import P.ResidueBoxProfiles.SqrtDistanceBounds.AddLeMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.CompHmnTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HZSqrtPosTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem zModGtDepth {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → MeasurableBddAboveCarrier L)
    (hc : 1 ≤ c) (hS : ∀ k, lamInProof w sc c B m (S k)) (hsum : lamInProof w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → rangeIoi_5 m (S k) (S l) = 0) (h01Impl : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hCardBound_13 : 2 ≤ Fintype.card κ) (hq : IntegralIdentityLogCondition w sc m q)
    (hq' : IntegralIdentityLogCondition w sc m q') (hqqImpl : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : MixedSampleSpace → expIdentity w.D q')
    (submoduleExpIdentity_31 : κ → MixedSampleSpace → expIdentity w.D q) (hU : IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_31 k o)) :
    ∀ P ∈ sc.ω.S, ∃ (E : κ × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n))
      (E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n)),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n sc.τ E (fun k => w.submoduleInProof_5 1 (submoduleExpIdentity_31 k)) ∧
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n sc.τ E' (fun _ => w.submoduleInProof_5 1 X) ∧
      dist ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (S i.1 i.2) (E i)) ⊞₂
          w.polynomialIdentity P (entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)))
        ((boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) =>
            w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n ((∑ k, S k) p.2) (E' p)) ⊞₂ w.polynomialIdentity P (entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o))) ≤
        sc.e * sc.T ^ 2 ∧
      |conePairing (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (S i.1 i.2) (E i))
               (w.polynomialIdentity P (entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)))| ≤ sc.e * sc.T ^ 2 := by
  classical
  intro P hP
  obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hm1, hmn, g, invLeInv, -, -⟩ := hS k₀
  have hMvPolynomialEqZero_2 : P ∈ w.submoduleAddSubmonoid := invLeInv.2.2.1.2.1 hP
  rw [UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn]
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have inlInProof_57 := sc.valuePos_2
  have he0 := sc.valuePos
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := invLeInv.2.2.2
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hLogIdentity_13 : (sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPowLeT_2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by positivity) hcard 4).trans hLogIdentity_13.le
  have hk1Impl : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
  have hkT : (Fintype.card κ : ℝ) ≤ sc.T := (le_self_pow₀ hk1Impl (by norm_num)).trans hPowLeT_2
  have h8Impl : 8 * (Fintype.card κ : ℝ) * Fintype.card w.D ≤ sc.T := orderLeAbcStatement hT hk1Impl hPowLeT_2 hd1Impl hdc hAlgebraMapLeT
  have hPowEqLeCeil_3 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / sc.T := powBoundInProof_804 w hc (hS k₀) hq' hP
  have hLogBound_45 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / sc.T := powBoundInProof_804 w hc (hS k₀) hq hP
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; linarith)
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hT0Impl).2 (by linarith))
    linarith [sc.hPowBound_2]
  have hMulBound_29 : sc.τ / sc.T ≤ sc.τ / 100 := div_le_div_of_nonneg_left inlInProof_57.le (by norm_num) hT
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have inlInr : 0 < ((P : ℕ) ^ m) := pow_pos P.2.pos m
  have coreInProof_93 : 2 * ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q := by
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ 1 / 100 := hLogBound_45.trans (hMulBound_29.trans (by linarith))
    rw [div_le_iff₀ hq0Impl] at this
    linarith
  have hPowIdentity_743 : ((P : ℕ) ^ m) ≤ q := by exact_mod_cast (show ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q by linarith)
  have hPowEqMulDivLe : ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) ≤ q := Nat.mul_div_le q ((P : ℕ) ^ m)
  have hPowEqBy_672 : q < ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) + ((P : ℕ) ^ m) := by
    have h1 := Nat.div_add_mod q ((P : ℕ) ^ m)
    have h2 := Nat.mod_lt q inlInr
    omega
  have hPowEqBy_423 : (q : ℝ) ≤ 2 * (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by
    have : (q : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) + (((P : ℕ) ^ m) : ℕ) := by exact_mod_cast hPowEqBy_672
    linarith
  have hCastPosIdentity_6 : (0 : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by linarith
  haveI : NeZero ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) := ⟨by exact_mod_cast hCastPosIdentity_6.ne'⟩
  obtain ⟨submoduleExpIdentity_34, hU', hagImpl⟩ := FunUniqueModAddDivTheory.expIdentityLeCard_12 w hPowIdentity_743 X submoduleExpIdentity_31 hU
  have hDepthIdentity : (P : ℕ) ^ m ≤ q' := by
    have hCastPosIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ 1 := hPowEqLeCeil_3.trans (hMulBound_29.trans (by linarith))
    rw [div_le_one hCastPosIdentity_2] at this
    exact_mod_cast this
  obtain ⟨E', hZModConditionEqBy, hind, hJImpl, idealSpan_49⟩ := PushNegIndepTheory.zModLePow_3 w hMvPolynomialEqZero_2 (n := m) (q := ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)))
    (q' := q') (Or.inl (Dvd.intro _ rfl)) hDepthIdentity X submoduleExpIdentity_34 hU'
  have hCardEqBy_65 : 8 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_right hk1Impl (show (0 : ℝ) ≤ 8 * Fintype.card w.D by positivity)]
  have t1 : (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / 8 := by
    calc (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q'
        = (Fintype.card w.D : ℝ) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q') := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (sc.τ / sc.T) := mul_le_mul_of_nonneg_left hPowEqLeCeil_3 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hT0Impl (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left hCardEqBy_65 inlInProof_57.le]
  have t2 : (Fintype.card w.D : ℝ) * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ hCastPosIdentity_6]
    have := mul_le_mul_of_nonneg_left hPowEqBy_423 inlInProof_57.le
    linarith
  have t3Impl : (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / 8 := by
    calc (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q
        = ((Fintype.card κ : ℝ) * Fintype.card w.D) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q) := by ring
      _ ≤ ((Fintype.card κ : ℝ) * Fintype.card w.D) * (sc.τ / sc.T) :=
          mul_le_mul_of_nonneg_left hLogBound_45 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hT0Impl (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h8Impl inlInProof_57.le]
  have hLocIdentity_28 : Loc (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) :=
    Loc.comp' hU.1 (fun p k => expIdentity_3 (w.linearIndependentMemSubmodule 1) (p.2 k) (-ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) p.1))
  have hLocIdentity_24 : Loc (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 k) (fun o' => -w.submoduleInProof_5 1 X o') o) :=
    Loc.comp' hU'.1 (fun p k => expIdentity_3 (w.linearIndependentMemSubmodule 1) (p.2 k) (-ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) p.1))
  have hembImpl : Function.Injective (fun (z : κ → expIdentity w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) (k : κ) (j : w.D) => (((z k j).val : ℕ) : ZMod q)) := by
    intro z z' h
    funext k j
    have h1 := congrFun (congrFun h k) j
    simp only at h1
    apply ZMod.val_injective
    have a1 : (((z k j).val : ℕ) : ZMod q).val = (z k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le hPowEqMulDivLe)
    have a2 : (((z' k j).val : ℕ) : ZMod q).val = (z' k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le hPowEqMulDivLe)
    rw [← a1, ← a2, h1]
  have hΓ : Real.log (Fintype.card (κ → expIdentity w.D q)) ≤ sc.T ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h1 := mul_le_mul hkT hq.2 (by positivity) hT0Impl.le
    have h2 : sc.T * sc.T = sc.T ^ 2 := by ring
    linarith
  have hδ : eventProbability (fun o => (fun k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) ≠
      fun k j => (((w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 k) (fun o' => -w.submoduleInProof_5 1 X o') o j).val : ℕ) : ZMod q)) ≤ sc.T * sc.τ := by
    refine (ValNatCastCoeFilterTheory.zModLeMul w hPowEqMulDivLe X submoduleExpIdentity_31 submoduleExpIdentity_34 hU').trans ?_
    have univPiFinset : (Fintype.card κ : ℝ) * Fintype.card w.D * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ Fintype.card κ * (sc.τ / 4) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have : (Fintype.card κ : ℝ) * (sc.τ / 4) ≤ sc.T * (sc.τ / 4) := mul_le_mul_of_nonneg_right hkT (by positivity)
    have h5 := hagImpl.trans t3Impl
    have h6Impl : sc.τ ≤ sc.T * sc.τ := le_mul_of_one_le_left inlInProof_57.le (by linarith)
    linarith
  have hdy : dist (w.polynomialIdentity P (entropyFiltration w.W fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o))
      (w.polynomialIdentity P (entropyFiltration w.W fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ≤ 4 * sc.e / Real.sqrt sc.T := by
    refine (w.distBound_24 P _ _).trans ?_
    rw [← FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.OfSurjectiveKerLiftMkTheory.eqIffGt w.W _ hembImpl (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 k) (fun o' => -w.submoduleInProof_5 1 X o') o)]
    exact distLeSqrt_7 w sc hLocIdentity_28 (Loc.comp' hLocIdentity_24 fun z k j => (((z k j).val : ℕ) : ZMod q)) hδ le_rfl hΓ
  have hSqrtEqOneLeSqrt_2 : 1 ≤ Real.sqrt sc.T := Real.one_le_sqrt.2 (by linarith)
  have finsuppSingle_53 : 4 * sc.e / Real.sqrt sc.T ≤ 4 * sc.e := div_le_self (by positivity) hSqrtEqOneLeSqrt_2
  have hIsSaturatedIdentity : ∀ i : κ × (L ≃ₐ[ℚ] L), MeasurableCondition m (S i.1 i.2) := fun i => by
    obtain ⟨-, -, g', -, -, hBoxConditionGtAlgebraMap⟩ := hS i.1
    exact (hBoxConditionGtAlgebraMap i.2).1
  have hle1 : ∀ (i : κ × (L ≃ₐ[ℚ] L)) j μ, S i.1 i.2 j μ ≤ 1 := fun i j μ => by
    obtain ⟨-, -, g', -, -, hBoxConditionGtAlgebraMap⟩ := hS i.1
    exact (hBoxConditionGtAlgebraMap i.2).2.2 j μ
  have hYIdentity_2 : ∀ k l τ, k ≠ l → rangeIoi m (S k τ) (S l τ) = 0 := by
    intro k l τ existsDenCast
    have h0 := hdisj k l existsDenCast
    unfold rangeIoi_5 at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => valueNonneg_60 _ _ _)).1 h0 τ (Finset.mem_univ _)
  have hConeIdentity_15 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT (P : ℕ) m (S k τ) (S l τ) = 0 := fun k l τ existsDenCast => by
    rw [ZeroFreeHalfPlane.coneIdentity_8 w.fueterPolyaConjectureStatement (le_refl _) 
      (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.DepthLeSqrtOfSqLeTheory.oneStrictBound_22 hc (hS k) hP τ)
      (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.DepthLeSqrtOfSqLeTheory.oneStrictBound_22 hc (hS l) hP τ)]
    exact hYIdentity_2 k l τ existsDenCast
  have hInfinitePlaceIdentity : IsUniformLocal (fun o i => E' i o) := by convert hZModConditionEqBy.1
  have hclosedInProof_3 := AuxInsertEraseTheory.distIdentity_11 w hMvPolynomialEqZero_2 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) hIsSaturatedIdentity hle1 (fun i => h01Impl i.1 i.2) hConeIdentity_15 (ExportDependsOnTheory.submoduleHASubmodule (MulSemiringActionRightInvTheory.submoduleGt_31 w X submoduleExpIdentity_34 hU')) E' hInfinitePlaceIdentity hind
    (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → expIdentity w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.fractionRingAlgebraMap P m (i.2 • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (z i.1))) hJImpl
  have hIp := AuxInsertEraseTheory.matrixEqZero_41 w hMvPolynomialEqZero_2 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) hIsSaturatedIdentity hle1 (fun i => h01Impl i.1 i.2) hConeIdentity_15 (ExportDependsOnTheory.submoduleHASubmodule (MulSemiringActionRightInvTheory.submoduleGt_31 w X submoduleExpIdentity_34 hU')) E' hInfinitePlaceIdentity
    hind (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → expIdentity w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.fractionRingAlgebraMap P m (i.2 • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (z i.1))) hJImpl
  refine ⟨fun i o => E' ((), i.2) o + w.fractionRingAlgebraMap P m (i.2 • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 i.1) (fun o' => -w.submoduleInProof_5 1 X o') o)),
    E', ?_, ?_, ?_, ?_⟩
  · have h := addGtSubmodule_2 w idealSpan_49 hagImpl
    exact ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith)⟩
  · exact ⟨hZModConditionEqBy.1, fun α τ' => (hZModConditionEqBy.2 α τ').trans (by linarith)⟩
  · refine (distBound_202 _ _ _
      (w.polynomialIdentity P (entropyFiltration w.W fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ?_).trans ?_
    · simp only [Finset.sum_apply]
      exact hclosedInProof_3
    · have hEquivIdentity_4 : (8 : ℝ) ≤ sc.T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
      linarith [mul_le_mul_of_nonneg_left hEquivIdentity_4 he0.le]
  · refine (matrixDist_3 _ _ _ hIp).trans ?_
    have hnb := spanLeCard w P (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) hIsSaturatedIdentity hle1 _ hJImpl
    have differentiableOnEqExp : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
      obtain ⟨-, hPY⟩ := sc.existsComputableEffectiveCase P hP
      have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      have hAlgebraMapNeZero : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hLLeY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPY
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      calc (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmn' hAlgebraMapNeZero
        _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLLeY (by positivity)
        _ ≤ sc.T := sc.hLogLeT
    have hsq : Real.sqrt ((m : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt differentiableOnEqExp
    have hcard2 : (Fintype.card (κ × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card κ * Fintype.card w.D := by
      rw [Fintype.card_prod, Nat.cast_mul, CardEqNatCardCardAutEqFinrankTheory.cardIdentity_22 w]
    have hSpanGtDerivation : radius (boxSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (S i.1 i.2)
        (fun o => E' ((), i.2) o + w.fractionRingAlgebraMap P m (i.2 • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 i.1) (fun o' => -w.submoduleInProof_5 1 X o') o)))) ≤
        Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T := by
      rw [← hcard2]
      exact hnb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hsTImpl : 0 < Real.sqrt sc.T := by linarith
    calc _ ≤ (Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T) * (4 * sc.e / Real.sqrt sc.T) :=
          mul_le_mul hSpanGtDerivation hdy dist_nonneg (by positivity)
      _ = 4 * (Fintype.card κ * Fintype.card w.D) * sc.e := by field_simp
      _ ≤ sc.e * sc.T ^ 2 := by
          have hTT : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          have h4 : 4 * ((Fintype.card κ : ℝ) * Fintype.card w.D) ≤ sc.T ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_right h4 he0.le]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.CompHmnTheory
