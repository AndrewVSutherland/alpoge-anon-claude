module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem distLeMul_58 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : w.AtTopMeasureCondition sc Q a) {B : MixedSampleSpace → ZMod Q} (hB : IsUniformLocal B) :
    dist (J.Y fun o => -B o) (J.Y B) ≤ 100 * sc.e := by
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hNatDegreeLeN_3 : IsUniformLocal fun o => -B o := IsUniformLocal.comp hB (ResidueGeometry.uniqueApplySymmApply (Equiv.neg (ZMod Q)))
  have hB0 : eventProbability (fun o => B o = 0) = 1 / Q := by
    have h := hB.2 0
    rw [ZMod.card] at h
    exact h
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y fun o => -B o)) (w.A.reduceFiltration P (J.Y B)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names (fun o => -B o) hNatDegreeLeN_3
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names B hB
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    set m : ℕ := (P : ℕ) ^ sc.n with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      exact_mod_cast this
    have hMLeIntermediateField : (m : ℝ) / Q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hAevalGtElim, hm]
      push_cast
      have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      linarith only [hSumMemRange, J.hat]
    have hLeTransIdentity_54 : (1 : ℝ) / Q ≤ sc.τ / 10 := le_trans (div_le_div_of_nonneg_right hm1 hAevalGtElim.le) hMLeIntermediateField
    obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := zModLePow (m := m) hB
    set c : ZMod m := ((Q : ℤ) : ZMod m) with hc
    have hSubEqEquiv : IsUniformLocal fun o => c - E o := IsUniformLocal.comp squarefreeInProof_10 (ResidueGeometry.uniqueApplySymmApply (Equiv.subLeft c))
    have idealSpan_49 : ZModCondition_2 sc.τ E (lieLeNorm B) := ⟨squarefreeInProof_10, by linarith⟩
    have hRootMultiplicity : ZModCondition_2 sc.τ (fun o => c - E o) (lieLeNorm fun o => -B o) := by
      refine ⟨hSubEqEquiv, ?_⟩
      have hsum := AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E o ≠ submoduleInProof_2 m (lieLeNorm B) o) (C := fun o => B o = 0)
        (A := fun o => c - E o ≠ submoduleInProof_2 m (lieLeNorm fun o => -B o) o) ?_
      · rw [hB0] at hsum
        linarith
      · intro o hB' hC hA
        apply hA
        push_neg at hB' hC
        simp only [submoduleInProof_2, lieLeNorm] at hB' ⊢
        rw [ZMod.neg_val, if_neg hC, hB', hc]
        have hle : (B o).val ≤ Q := (ZMod.val_lt (B o)).le
        push_cast [hle]
        ring
    have d₁ := h₁ _ hRootMultiplicity
    have d₂ := h₂ E idealSpan_49
    have hcone : w.coneImpl P sc.n a (fun o => c - E o) = w.coneImpl P sc.n a E := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      congr 1
      have hneg := ZeroFreeHalfPlane.Cone.spanRangeIdentity_13 (w.sys P h7) J.of_applyInProof hSubEqEquiv
      have hnuImpl : IsUniformLocal fun o => -(c - E o) := IsUniformLocal.comp hSubEqEquiv (ResidueGeometry.uniqueApplySymmApply (Equiv.neg (ZMod m)))
      have hmodImpl := ZeroFreeHalfPlane.Cone.distLeMul_5 (w.sys P h7) J.of_applyInProof (ϱ := 1) (fun μ _ => J.le_one 0 μ) hnuImpl squarefreeInProof_10
      have hdiff : (fun o => -(c - E o) - E o) = fun _ => -c := funext fun o => by ring
      have hH0 : H (fun o => -(c - E o) - E o) = 0 := by
        rw [hdiff]
        refine le_antisymm ?_ (valueNonneg_20 _)
        have h1 := logIdentityCardBoundLe (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.locGtC ()) (Z' := fun _ : MixedSampleSpace => -c) (fun _ _ _ => rfl)
        have h2 := logBound_3 (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.locGtC ())
        simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h2
        linarith
      rw [hH0, Real.sqrt_zero, mul_zero] at hmodImpl
      rw [← hneg]
      exact dist_le_zero.mp hmodImpl
    calc dist (w.A.reduceFiltration P (J.Y fun o => -B o)) (w.A.reduceFiltration P (J.Y B))
        ≤ dist (w.A.reduceFiltration P (J.Y fun o => -B o)) (w.coneImpl P sc.n a fun o => c - E o) +
          dist (w.coneImpl P sc.n a fun o => c - E o) (w.A.reduceFiltration P (J.Y B)) := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := by
          refine add_le_add d₁ ?_
          rw [hcone, dist_comm]; exact d₂
      _ = 2 * sc.e := by ring
  have hc : Loc fun _ : MixedSampleSpace => () := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.locGtC ()
  have hH : H (fun _ : MixedSampleSpace => ()) ≤ sc.G := by
    have h1 := logBound_3 hc
    simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h1
    linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hF0 : (entropyFiltration w.A.toGaussianGeometry fun _ : MixedSampleSpace => ()).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hc hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have hHcone_4 : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y fun o => -B o) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry fun _ : MixedSampleSpace => ()))
        (w.A.reduceFiltration P (J.Y B) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry fun _ : MixedSampleSpace => ())) ≤ 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hDepGtIdentity le_rfl ?_
    intro P _ hd
    refine le_trans (distBound _ _ _ _) ?_
    rw [dist_self, add_zero]
    exact hd
  have key := w.distLeAdd_2 sc (J.approx _ hNatDegreeLeN_3) (J.approx B hB) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hHcone_4
  rw [valueEqZero_20, boxEqTop, boxEqTop] at key
  linarith

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
