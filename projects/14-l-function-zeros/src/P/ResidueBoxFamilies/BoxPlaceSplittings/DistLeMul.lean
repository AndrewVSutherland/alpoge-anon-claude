module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.HouseBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.ResNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem distLeMul_51 (hT : TendstoNhdsCondition sc) {q Q : ℕ} [NeZero q] [NeZero Q]
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc Q a) {Δ : Type} [Fintype Δ] {A : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q} {β : MixedSampleSpace → Δ}
    (hA : IsUniformLocal A) (hX : IsUniformLocal X) (hβ : Loc β) (indepInProof_59 : Indep A (pairVariables X β)) (indepInProof_53 : Indep X β) (κ : Δ → ℤ)
    (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (J.Y fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q))
      (J.Y fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) ≤ 2 * oneInProof sc 1 := by
  classical
  have h10Impl : (100 : ℝ) ≤ 10 ^ 5000 := by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hTBound_2 : (100 : ℝ) ≤ sc.T := le_trans h10Impl hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hBuImpl : IsUniformLocal (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) := by
    have := (Indep.mvPolynomialDvdAeval hA indepInProof_59 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1).val : ℕ) : ZMod Q) + ((κ c.2 : ℤ) : ZMod Q))).1
    simpa only [pairVariables, Equiv.coe_addRight, add_assoc] using this
  have hZModEqBy_2 : IsUniformLocal (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) := by
    have := (Indep.mvPolynomialDvdAeval hA indepInProof_59 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1 + ((κ c.2 : ℤ) : ZMod q)).val : ℕ) : ZMod Q))).1
    simpa only [pairVariables, Equiv.coe_addRight] using this
  generalize hBdefImpl : (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) = B at hBuImpl ⊢
  generalize hLogHeight_13 : (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) = B' at hZModEqBy_2 ⊢
  have hno : ∀ o, (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ℤ) = ((X o).val : ℤ) + κ (β o) →
      B o = B' o := by
    intro o h
    have e1 : B o = A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q) := by rw [← hBdefImpl]
    have e2 : B' o = A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q) := by rw [← hLogHeight_13]
    rw [e1, e2, add_assoc]
    congr 1
    rw [← Int.cast_natCast (R := ZMod Q) ((X o + ((κ (β o) : ℤ) : ZMod q)).val), h]
    push_cast
    ring
  have hmem : ∀ o, lieLeNorm B o - lieLeNorm B' o ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    intro o
    have h1 : (B o).val < Q := ZMod.val_lt _
    have h2 : (B' o).val < Q := ZMod.val_lt _
    simp only [Finset.mem_Ioo, lieLeNorm]
    constructor <;> omega
  let β' : MixedSampleSpace → ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := fun o => ⟨lieLeNorm B o - lieLeNorm B' o, hmem o⟩
  have hMetricIdentity_2 : (0 : ℤ) ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    have : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    simp only [Finset.mem_Ioo]; constructor <;> omega
  let c₀ : ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := ⟨0, hMetricIdentity_2⟩
  have hLocEqBy_14 : Loc β' := by
    obtain ⟨I, hI⟩ := AbsSubLeExpectEqSumDivCardTheory.locGt hBuImpl.1 hZModEqBy_2.1 fun b b' : ZMod Q => ((b.val : ℤ) - (b'.val : ℤ))
    refine ⟨I, ?_⟩
    intro x y hxy
    exact Subtype.ext (hI hxy)
  have hcnt : ∀ d, eventProbability (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) ≤
      (sc.T ^ 4)⁻¹ := by
    intro d
    rw [ExportDependsOnTheory.filterIdentityUnivGt hX (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)]
    unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
    rw [ZMod.card, div_le_iff₀ hq0Impl]
    have hc := ZeroFreeHalfPlane.Field.univFilter_3 q (κ d)
    have hc' : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ ((κ d).natAbs : ℝ) := by
      exact_mod_cast (by convert hc)
    have habs : ((κ d).natAbs : ℝ) = |(κ d : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hk := hκ d
    have hcoordEach_2 : (0 : ℝ) < sc.T ^ 4 := by positivity
    have hfin : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ (sc.T ^ 4)⁻¹ * q :=
      (hc'.trans habs.le).trans (by rw [le_inv_mul_iff₀ hcoordEach_2, mul_comm]; exact hk)
    convert hfin
  have hInrMembership : ∑ d, eventProbability (fun o => β o = d) ≤ 1 := by
    have h := AbsSubLeExpectEqSumDivCardTheory.sumIdentity_43 (A := fun _ => True) (W := β) (AbsSubLeExpectEqSumDivCardTheory.locGtC True) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    simp only [true_and] at h
    rw [← h]
    exact AbsSubLeExpectEqSumDivCardTheory.oneBound_8 _
  have hInrGt_2 : eventProbability (fun o => ((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ≤
      (sc.T ^ 4)⁻¹ := by
    rw [AbsSubLeExpectEqSumDivCardTheory.sumIdentity_43 (W := β) (AbsSubLeExpectEqSumDivCardTheory.locGt hX.1 hβ
      (fun x d => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)]
    calc ∑ d, eventProbability (fun o => (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ∧ β o = d)
        = ∑ d, eventProbability (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) *
            eventProbability (fun o => β o = d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← AbsSubLeExpectEqSumDivCardTheory.mulIdentity_206 indepInProof_53 (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d) d]
          congr 1
          funext o
          apply propext
          constructor
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
      _ ≤ ∑ d, (sc.T ^ 4)⁻¹ * eventProbability (fun o => β o = d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          exact mul_le_mul_of_nonneg_right (hcnt d) (AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _)
      _ = (sc.T ^ 4)⁻¹ * ∑ d, eventProbability (fun o => β o = d) := by rw [Finset.mul_sum]
      _ ≤ (sc.T ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left hInrMembership (by positivity)
      _ = (sc.T ^ 4)⁻¹ := mul_one _
  have hp : eventProbability (fun o => β' o ≠ c₀) ≤ (sc.T ^ 4)⁻¹ := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => ?_) hInrGt_2
    intro heq
    apply h
    apply Subtype.ext
    show lieLeNorm B o - lieLeNorm B' o = 0
    simp only [lieLeNorm, hno o heq, sub_self]
  have hH := binEntropyBound_2 hLocEqBy_14 c₀
  have hp0 : 0 ≤ eventProbability (fun o => β' o ≠ c₀) := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _
  set x : ℝ := (sc.T ^ 4)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  clear_value x
  have hEvalGtInl : sc.T * x = (sc.T ^ 3)⁻¹ := by
    rw [hx, show sc.T ^ 4 = sc.T * sc.T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hT0Impl.ne', one_mul]
  have hx12 : x ≤ 2⁻¹ := by
    rw [hx]
    have : (2 : ℝ) ≤ sc.T ^ 4 := by
      have := le_self_pow₀ coefficientNormInProof (by norm_num : (4 : ℕ) ≠ 0); linarith
    have h2 : (sc.T ^ 4)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
    exact h2
  have submoduleDep_17 : Real.binEntropy (eventProbability fun o => β' o ≠ c₀) ≤ Real.binEntropy x :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨hx0.le, hx12⟩ hp
  have hBinEntropyEqBy : Real.binEntropy x ≤ 4 * sc.T * x + x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    show -x * Real.log x + -(1 - x) * Real.log (1 - x) ≤ 4 * sc.T * x + x
    have e1 : -x * Real.log x = x * Real.log x⁻¹ := by rw [Real.log_inv, mul_neg, neg_mul]
    have e3Impl : -(1 - x) * Real.log (1 - x) = (1 - x) * Real.log (1 - x)⁻¹ := by
      rw [Real.log_inv, mul_neg, neg_mul]
    rw [e1, e3Impl]
    have hl1Impl : Real.log x⁻¹ ≤ 4 * sc.T := by
      rw [hx, inv_inv, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hT0Impl
      push_cast; linarith
    have h1x : 0 < 1 - x := by linarith
    have hl2Impl : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
    have a1 : x * Real.log x⁻¹ ≤ 4 * sc.T * x :=
      calc x * Real.log x⁻¹ ≤ x * (4 * sc.T) := mul_le_mul_of_nonneg_left hl1Impl hx0.le
        _ = 4 * sc.T * x := by ring
    have a2 : (1 - x) * Real.log (1 - x)⁻¹ ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hl2Impl h1x.le
    linarith
  have hcard : Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤ 2 * sc.T := by
    have hc2Impl : (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) : ℝ) ≤ 2 * Q := by
      rw [Fintype.card_coe, Int.card_Ioo]
      exact_mod_cast (by omega : (((Q : ℤ) - -(Q : ℤ) - 1).toNat) ≤ 2 * Q)
    have hcpos : (0 : ℝ) < Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩
    have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hl := Real.log_le_log hcpos hc2Impl
    rw [Real.log_mul (by norm_num) hAevalGtElim.ne'] at hl
    have hLogIdentity_3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hTr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  have hcard0 : 0 ≤ Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩)
  have hplImpl : (eventProbability fun o => β' o ≠ c₀) * Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤
      x * (2 * sc.T) := mul_le_mul hp hcard hcard0 hx0.le
  have hAevalIdentity_5 : H β' ≤ 7 * (sc.T ^ 3)⁻¹ := by
    have : H β' ≤ 6 * (sc.T * x) + x := by linarith
    have hxTImpl : x ≤ sc.T * x := by nlinarith
    rw [hEvalGtInl] at this hxTImpl
    linarith
  set E : ℝ := oneInProof sc 1 with hE
  have hE0 : 0 < E := by rw [hE, oneInProof]; exact Real.rpow_pos_of_pos hT0Impl _
  have hE2Impl : sc.T⁻¹ ≤ E ^ 2 := by
    rw [hE, oneInProof, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have finsuppSingle_53 : 7 * (sc.T ^ 3)⁻¹ ≤ sc.T⁻¹ / 16 := by
    have h2 : (sc.T ^ 2)⁻¹ ≤ (112 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [hTBound_2])
    have hTi : 0 < sc.T⁻¹ := inv_pos.mpr hT0Impl
    have e : (sc.T ^ 3)⁻¹ = sc.T⁻¹ * (sc.T ^ 2)⁻¹ := by rw [← mul_inv]; ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hTi.le
    have h4 : (112 : ℝ)⁻¹ = 1 / 112 := by norm_num
    rw [h4] at h3
    linarith
  have familyInProof_3 : H β' ≤ (E / 4) ^ 2 := by
    have : (E / 4) ^ 2 = E ^ 2 / 16 := by ring
    linarith
  have hsq : Real.sqrt (H β') ≤ E / 4 := by
    calc Real.sqrt (H β') ≤ Real.sqrt ((E / 4) ^ 2) := Real.sqrt_le_sqrt familyInProof_3
      _ = E / 4 := Real.sqrt_sq (by positivity)
  have hHT : H β' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
    have h2 : 7 * (sc.T ^ 3)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hT0Impl 3)]; have := le_self_pow₀ coefficientNormInProof (by norm_num : (3 : ℕ) ≠ 0); linarith
    linarith
  have key := distLeAdd_29 hT hLogLePow_11 J (β := β') (fun z => (z : ℤ)) hBuImpl hZModEqBy_2 hLocEqBy_14 hHT (fun o => rfl)
  linarith
end ArtinLSeries.ResidueFamilyEstimates.ResNeZeroTheory
