module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.DistLeMul4
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
public import P.ResidueGeometry.SplittingSteps.FibClip
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtOneDistLeMulTheory.LengthNilFoldrNilTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem supportMonomialIdentity_37 (g : mixedRenamingGroup) (R : ℕ) (y : w.A.M.F) : g • BinaryForms.roundedTruncation R y = BinaryForms.roundedTruncation R (g • y) := by
  have e : ∀ u : w.A.M.F, g • u = w.A.actFiltration g u := fun _ => rfl
  apply L2Filtration.ext
  funext a
  rw [e, e, GaussianGeometry.stepEqAct]
  simp only [BinaryForms.roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  · exact (w.A.act.hom g).appEqTop
  · rw [GaussianGeometry.stepEqAct]
  · exact (w.A.act.hom g).appEqBot

theorem submoduleMatrixSupportMonomial {Γ : Type} {Z : MixedSampleSpace → Γ} {y : w.A.M.F} (h : IsFixedByStabilizer Z y) (R : ℕ) : IsFixedByStabilizer Z (BinaryForms.roundedTruncation R y) :=
  fun g hg => by rw [supportMonomialIdentity_37, h g hg]

theorem submoduleMatrix_116 {Γ : Type} {Z : MixedSampleSpace → Γ} {y : w.A.M.F} (h : IsFixedByStabilizer Z y) (c : ℝ≥0) : IsFixedByStabilizer Z (c • y) :=
  (submoduleMatrixIsClosed Z).1.smul c y h

theorem addIdentityNegAddRevEq (x y : w.A.M.F) : (x ⊞₂ y).shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ y.shiftByNegFirstMoment := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  simp only [L2Filtration.shiftByNegFirstMoment]
  rw [L2Filtration.addIdentity, neg_add, ← L2Filtration.natAbsIdentity, ← L2Filtration.natAbsIdentity_2, boxMidIdentityEq, ← L2Filtration.natAbsIdentity_2,
    boxMidIdentityEq]

theorem spanIdentity_122 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) : (boxSum s u).shiftByNegFirstMoment = boxSum s fun i => (u i).shiftByNegFirstMoment := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  unfold boxSum
  induction s.toList with
  | nil => simpa using L2Filtration.valueEqZero_42
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, addIdentityNegAddRevEq, ih]

theorem valueEqZero_1186 {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) (R : ℕ)
    (h : ∀ v, BinaryForms.IsIntegerStepWithin ((fun _ => (0 : w.A.M.F)) v) R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun _ => (0 : w.A.M.F)) R h).saturatedFiltration.fiber p = 0 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  set D0Impl := supportMonomialData existsIsUnitFactorial hdetImpl hap (fun _ => (0 : w.A.M.F)) 0 (fun _ => BinaryForms.IsIntegerStepWithin.aevalIff) with hD0
  have h1 := BinaryForms.distBound_11 (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun _ => (0 : w.A.M.F)) R h) D0Impl rfl p hp
  have h1Impl : dist ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun _ => (0 : w.A.M.F)) R h).saturatedFiltration.fiber p) (D0Impl.saturatedFiltration.fiber p) ≤ 0 := by
    refine h1.trans (le_of_eq ?_)
    simp [hD0, supportMonomialData]
  have h2 := BinaryForms.Data.onePointInfty D0Impl hp
  have hCardLeR : D0Impl.sumR = 0 := by simp [hD0, supportMonomialData, BinaryForms.Data.sumR]
  rw [hCardLeR] at h2
  have h2' := ZeroFreeHalfPlane.leBotIffLtCeil h2
  rw [Nat.cast_zero] at h2'
  have h3 := ExpectSumCommExpectConstTheory.rBound_6 hm le_rfl h2'
  have h4 : D0Impl.saturatedFiltration.fiber p = 0 := by
    rw [← iffDistEqZeroDistIdentity]
    exact le_antisymm (by exact_mod_cast h3) (dist_nonneg)
  have h5 := dist_le_zero.1 h1Impl
  rw [h5, h4]

theorem stepCondition_18 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hu : StepCondition u (R / t)) :
    StepCondition (t • u) R := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2Filtration.stepBoundInProof (ne_of_gt ht)]
    convert h1 using 2
    field_simp
  · rw [L2Filtration.stepBoundInProof (ne_of_gt ht)]
    apply h2
    exact (lt_div_iff₀ ht0Impl).2 (by rw [div_mul_cancel₀ _ ht0Impl.ne']; exact ha)

theorem distLeAdd_49 {a u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ} (hu : StepCondition u (R / t))
    (hd : dist u a ≤ o) : dist (t • a) (BinaryForms.roundedTruncation R (t • a)) ≤ 2 * (t * o) + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hc : (t • u).truncate (R : ℝ≥0) = t • u := StepCondition.lamIdentity_2 (by exact_mod_cast stepCondition_18 ht hu)
  have h1 : dist (t • a) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hd t.2
  have h2 : dist (t • u) ((t • a).truncate (R : ℝ≥0)) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • u) (t • a)
    rw [hc] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (by rw [dist_comm]; exact h1)
  have h3 : dist ((t • a).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • a)) ≤ 1 := by
    have h := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • a).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h
    exact h
  have := dist_triangle4 (t • a) (t • u) ((t • a).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • a))
  linarith

theorem supportMonomialSpan {σ : Type} (s : Finset σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, BinaryForms.IsIntegerStepWithin (u α) R) :
    BinaryForms.IsIntegerStepWithin (boxSum s u) (s.card * R) := by
  unfold boxSum
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => simpa using BinaryForms.IsIntegerStepWithin.aevalIff
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring


theorem distLeCard_32 {σ : Type} (s : Finset σ) {a u : σ → w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ}
    (hCardLeR : s.card * R' ≤ R) {o : ℝ} (hu : ∀ α, StepCondition (u α) (R' / t))
    (hd : ∀ α, dist (u α) (a α) ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • boxSum s a)) (boxSum s fun α => BinaryForms.roundedTruncation R' (t • a α)) ≤
      s.card * (2 * (t * o) + 3) := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : BinaryForms.roundedTruncation R (0 : w.A.M.F) = 0 := (BinaryForms.IsIntegerStepWithin.aevalIff.mono (Nat.zero_le R)).zIdentity
    simp [spanEqZero, RadialMetricAction.valueEqZero_10, h0]
  · set S := boxSum s fun α => BinaryForms.roundedTruncation R' (t • a α) with hSdef
    set X := t • boxSum s a with hX
    have hS : BinaryForms.IsIntegerStepWithin S R := (supportMonomialSpan s fun α => BinaryForms.rangeStepIdentity R' _).mono hCardLeR
    have isIntegralInProof_185 : BinaryForms.roundedTruncation R S = S := hS.zIdentity
    have e1 : dist (BinaryForms.roundedTruncation R X) (X.truncate (R : ℝ≥0)) ≤ 1 := by
      have h := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (X.truncate (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      rw [dist_comm]
      exact h
    have e2 : dist (X.truncate (R : ℝ≥0)) (S.truncate (R : ℝ≥0)) ≤ dist X S := by
      have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul X S
      simpa only [NNReal.coe_one, one_mul] using h
    have e3Impl : dist (S.truncate (R : ℝ≥0)) S ≤ 1 := by
      have h := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (S.truncate (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      have h' : (S.truncate (R : ℝ≥0)).discretize 1 0 one_pos = S := isIntegralInProof_185
      rw [h'] at h
      exact h
    have e4 : dist X S ≤ ∑ α ∈ s, dist (t • a α) (BinaryForms.roundedTruncation R' (t • a α)) := by
      rw [hX, spanIdentity_3]
      exact distBound_7 s _ _
    have e5 : ∑ α ∈ s, dist (t • a α) (BinaryForms.roundedTruncation R' (t • a α)) ≤ s.card * (2 * (t * o) + 1) := by
      calc _ ≤ ∑ _α ∈ s, (2 * ((t : ℝ) * o) + 1) :=
            Finset.sum_le_sum fun α _ => distLeAdd_49 ht (hu α) (hd α)
        _ = s.card * (2 * (t * o) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have := dist_triangle4 (BinaryForms.roundedTruncation R X) (X.truncate (R : ℝ≥0)) (S.truncate (R : ℝ≥0)) S
    nlinarith

theorem supportMonomialFoldr {σ : Type} (l : List σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, BinaryForms.IsIntegerStepWithin (u α) R) :
    BinaryForms.IsIntegerStepWithin ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using BinaryForms.IsIntegerStepWithin.aevalIff
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring

theorem submoduleMatrixFoldr_5 {σ Γ : Type} (Z : MixedSampleSpace → Γ) (l : List σ) {u : σ → w.A.M.F} (hu : ∀ α ∈ l, IsFixedByStabilizer Z (u α)) :
    IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (submoduleMatrixIsClosed Z).1.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (submoduleMatrixIsClosed Z).1.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

theorem distLeMul_81 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)] {X : MixedSampleSpace → ∀ α, Γ' α}
    (hX : IsUniformLocal X) {lab : Fin k → σ → w.A.M.F} {R' : ℕ} (hlab : ∀ v α, BinaryForms.IsIntegerStepWithin (lab v α) R')
    (hfix : ∀ v α, IsFixedByStabilizer (fun o => X o α) (lab v α)) (l : List σ) (hl : l.Nodup) (subalgebraInProof_9 : ℕ)
    (hR : ∀ v, BinaryForms.IsIntegerStepWithin ((l.map (lab v)).foldr (· ⊞₂ ·) 0) subalgebraInProof_9) :
    dist ((supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
          (fun v => (l.map (lab v)).foldr (· ⊞₂ ·) 0) subalgebraInProof_9 hR).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((l.map fun α => (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
          (fun v => lab v α) R' (fun v => hlab v α)).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).foldr (· ⊞₂ ·) 0) ≤
      10 * k * l.length := by
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := hptImpl.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  induction l generalizing subalgebraInProof_9 with
  | nil =>
    have h0 := valueEqZero_1186 (w := w) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) subalgebraInProof_9 hR hq0Impl
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero]
    rw [h0, dist_self]
  | cons a l ih =>
    obtain ⟨halImpl, hl'⟩ := List.nodup_cons.1 hl
    have hy' : ∀ v, BinaryForms.IsIntegerStepWithin ((l.map (lab v)).foldr (· ⊞₂ ·) 0) (l.length * R') :=
      fun v => supportMonomialFoldr l (hlab v)
    have hs : ∀ v, BinaryForms.IsIntegerStepWithin (lab v a ⊞₂ (l.map (lab v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') :=
      fun v => (hlab v a).box (hy' v)
    have modInProof : IsUniformLocal (pairVariables (fun o => X o a) fun o => fun j : {j // j ≠ a} => X o j) := by
      have := comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.piSplitAt a Γ')) X hX
      exact this
    have hX' : ∀ v, IsFixedByStabilizer (fun o => fun j : {j // j ≠ a} => X o j) ((l.map (lab v)).foldr (· ⊞₂ ·) 0) := by
      intro v
      refine submoduleMatrixFoldr_5 _ l fun β hβ => (hfix v β).mono ?_
      have hABound_5 : β ≠ a := fun h => halImpl (h ▸ hβ)
      intro o o' h
      exact congrFun h ⟨β, hABound_5⟩
    have haddImpl := distLeMul_49 hν hptImpl modInProof (fun v => hlab v a) hy' hs (fun v => hfix v a) hX'
    set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
    set F : σ → w.A.M.F := fun α => (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
      (pairwiseNeOnePoint hν) (fun v => lab v α) R' (fun v => hlab v α)).saturatedFiltration.fiber q with hF
    set D1 := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
      (fun v => ((a :: l).map (lab v)).foldr (· ⊞₂ ·) 0) subalgebraInProof_9 hR with hD1
    set D2 := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
      (fun v => lab v a ⊞₂ (l.map (lab v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') hs with hD2Impl
    set MatrixIntermediateFieldCondition_2 := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
      (fun v => (l.map (lab v)).foldr (· ⊞₂ ·) 0) (l.length * R') hy' with frameInProof_9
    have hFoldr_4 : D1.g = D2.g := by rw [hD1, hD2Impl]; rfl
    have hPowEqHG : ∀ v, D1.z v = D2.z v := fun v => by rw [hD1, hD2Impl]; rfl
    have e0 : dist (D1.saturatedFiltration.fiber q) (D2.saturatedFiltration.fiber q) ≤ 0 := by
      refine (BinaryForms.distBound_11 D1 D2 hFoldr_4 q hq0Impl).trans (le_of_eq ?_)
      simp only [hPowEqHG, dist_self, Finset.sum_const_zero]
    have e1 : dist (MatrixIntermediateFieldCondition_2.saturatedFiltration.fiber q) ((l.map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * l.length := ih hl' (l.length * R') hy'
    have e2 := RadialMetricAction.distBound (F a) (MatrixIntermediateFieldCondition_2.saturatedFiltration.fiber q) (F a) ((l.map F).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at e2
    have hIntegralAddIdentity : dist (D2.saturatedFiltration.fiber q) (F a ⊞₂ MatrixIntermediateFieldCondition_2.saturatedFiltration.fiber q) ≤ 10 * k := haddImpl
    show dist (D1.saturatedFiltration.fiber q) (((a :: l).map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * ((a :: l).length : ℕ)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (dist_triangle4 (D1.saturatedFiltration.fiber q) (D2.saturatedFiltration.fiber q) (F a ⊞₂ MatrixIntermediateFieldCondition_2.saturatedFiltration.fiber q)
      (F a ⊞₂ (l.map F).foldr (· ⊞₂ ·) 0)).trans (add_le_add (add_le_add e0 hIntegralAddIdentity) (e2.trans e1))
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end ArtinLSeries.SqrtOneDistLeMulTheory.LengthNilFoldrNilTheory
