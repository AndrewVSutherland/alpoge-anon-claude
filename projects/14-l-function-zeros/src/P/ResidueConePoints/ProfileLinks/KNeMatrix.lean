module
public import P.LogMeasureWeights.ConePointAverages.OnePoint
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}


theorem coneIdentity_98 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    t • coneInProof_6 r n γ = artinLSeries_21 r (t • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ) 0 := by
  funext i j μ
  simp only [coneInProof_6, artinLSeries_21, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

theorem coneIdentity_33 (t : ℝ≥0) (γ : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    (t • coneInProof_6 r n γ) i = (t * ((r - (i : ℕ) : ℕ) : ℝ≥0)) • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ := by
  show t • ((r - (i : ℕ)) • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]

theorem indicatorGt {J : Set ℝ} (hJImpl : MeasurableSet J) (t : ℝ≥0) :
    MeasurableConditionCondition n (t • coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [coneIdentity_33]; exact measurableConditionGt_3 hJImpl _

theorem matrixEqSubMembership {J : Set ℝ} (hJImpl : MeasurableSet J) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (t subMembership : ℝ≥0) (w : SpecAlgebraicClosureCarrier) :
    conePairing (coneRev S n (t • coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0))) Z w)
      (ZeroFreeHalfPlane.Cone.lNeCard S n (fun _ : Fin (r + 1) =>
        (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      n * t * subMembership * r * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0)))
        (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0))) * (r * (r + 1) / 2) := by
  have hcTImpl : MeasurableConditionCondition n (fun _ : Fin (r + 1) =>
      (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) := fun _ => measurableConditionGt_3 hJImpl _
  rw [← coneIdentity_7 S hcTImpl (fun _ => rfl) hZImpl w, matrixIdentity_32 S (indicatorGt hJImpl t) hcTImpl hZImpl]
  unfold coneInProof_3
  simp only [coneIdentity_33, coneEqRange, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← sumEqAdd_3 r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem matrixEqSubMembership_2 {J : Set ℝ} (hJImpl : MeasurableSet J) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (subMembership : ℝ≥0) :
    conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n (fun _ : Fin (r + 1) =>
             (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) Z)
      (ZeroFreeHalfPlane.Cone.lNeCard S n (fun _ : Fin (r + 1) =>
        (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      (r + 1) * (n * (((r : ℝ) * subMembership) ^ 2 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0)))
        (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0))))) := by
  rw [ZeroFreeHalfPlane.Cone.matrixEqSum S (fun _ => measurableConditionGt_3 hJImpl _) (fun _ => measurableConditionGt_3 hJImpl _) hZImpl]
  simp only [coneEqRange, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem subMembershipLeLog_2 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {subMembership : ℝ≥0} {J : Set ℝ}
    (hJImpl : MeasurableSet J) (hJSubsetIci : J ⊆ Set.Ici (2 * (subMembership : ℝ)) ∩ windowRange p) {Δ : Type} {Z' : MixedSampleSpace → Δ}
    (indepInProof_43 : Indep Z Z') {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ onePointZMod_16 p, IsFixedByStabilizer Z' (y v))
    (s : OnePoint (ZMod p)) :
    radius (fibZMod p (onePointZMod_16 p) (fun x => coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) •
            coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (mulEqZero (idealInclusion_2 p x)) ⊞₂ y x) s) ^ 2 ≤
      n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * subMembership) ^ 2 *
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0))) (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0)))) +
      radius (fibZMod p (onePointZMod_16 p) y s) ^ 2 := by
  classical
  have h := coneRevLeRange S hW hn hZImpl indepInProof_43 (onePointZMod_16 p)
    (fun x => (subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0)))
    (fun _ => 0) (fun _ => measurableConditionGt_3 hJImpl _) (fun _ => measurableCondition_21) (onePoint_19 p) idealInclusionEqX_2 hy s
  have hEqImpl : fibZMod p (onePointZMod_16 p) (fun x => coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) •
        coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (mulEqZero (idealInclusion_2 p x)) ⊞₂ y x) s =
      fibZMod p (onePointZMod_16 p) (fun v => coneRev S n (artinLSeries_21 r ((subMembership * (coeffGt (idealInclusion_2 p v)).toNNReal) •
        ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) 0) Z (onePoint_19 p v) ⊞₂ y v) s := by
    refine memMapInvFunEq (fun x hx => ?_) _
    rw [onePoint_19, if_pos hx, ← coneIdentity_98]
  rw [hEqImpl]
  refine le_trans h (add_le_add_left ?_ _)
  refine le_trans (Finset.sum_le_sum fun j hj =>
    subMembershipLeLog (r := r) (n := n) hW hp hJImpl hJSubsetIci (Finset.mem_range.1 hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem kNeMatrix_2 {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n))) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧
      (∀ a : FinSignTypeAttributeData r, MeasurableConditionCondition n a → ∀ k, ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => e (Z ω k)) ∈ ℒ) ∧
      (∀ a b : FinSignTypeAttributeData r, MeasurableConditionCondition n a → MeasurableConditionCondition n b → ∀ k l, k ≠ l →
        conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => e (Z ω k))) (ZeroFreeHalfPlane.Cone.lNeCard S n b (fun ω => e (Z ω l))) = 0) := by
  classical
  let Φ : (Fin κ → Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin κ × Fin (r + 1) → ZMod (p ^ n)) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  have hΦ : IsUniformLocal (Φ ∘ Z) := hZImpl.comp (uniqueApplySymmApply Φ)
  obtain ⟨ℒ, coneInProof_45, hmem, -, hYIdentity_2⟩ := S.matrixEqZero_5 (E := fun α ω => Φ (Z ω) α) hΦ
  have hptImpl : ∀ (a : FinSignTypeAttributeData r) (k : Fin κ), ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => e (Z ω k)) =
      boxSum Finset.univ fun i => ZeroFreeHalfPlane.spanRange S n (a i) (fun ω => Φ (Z ω) (k, i)) := fun a k => rfl
  refine ⟨ℒ, coneInProof_45, fun a ha k => ?_, fun a b ha hb k l existsDenCast => ?_⟩
  · rw [hptImpl a k]
    exact coneInProof_45.spanMembership fun i _ => hmem (k, i) _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (ha i))
  · rw [hptImpl a k, hptImpl b l, coneInProof_45.matrixIdentity_76 (fun i _ => hmem (k, i) _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (ha i)))
      (fun i _ => hmem (l, i) _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (hb i)))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact hYIdentity_2 (k, i) (l, j) _ _ (fun h => existsDenCast (congrArg Prod.fst h)) (ZeroFreeHalfPlane.Cone.coneSpanRange S (ha i))
      (ZeroFreeHalfPlane.Cone.coneSpanRange S (hb j))

theorem kNeMatrix {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    (w : SpecAlgebraicClosureCarrier) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧
      (∀ a : FinSignTypeAttributeData r, MeasurableConditionCondition n a → ∀ k, coneRev S n a (fun ω => Z ω k) w ∈ ℒ) ∧
      (∀ a b : FinSignTypeAttributeData r, MeasurableConditionCondition n a → MeasurableConditionCondition n b → ∀ k l, k ≠ l →
        conePairing (coneRev S n a (fun ω => Z ω k) w) (coneRev S n b (fun ω => Z ω l) w) = 0) := by
  classical
  cases w with
  | none =>
    obtain ⟨ℒ, coneInProof_45, hmem, hYIdentity_2⟩ := kNeMatrix_2 S hZImpl (Equiv.refl _)
    exact ⟨ℒ, coneInProof_45, fun a ha k => hmem (a ∘ Fin.rev) (fun i => ha _) k,
      fun a b ha hb k l existsDenCast => hYIdentity_2 _ _ (fun i => ha _) (fun i => hb _) k l existsDenCast⟩
  | some v =>
    let C := matrixInProof_53 r ((v : ℤ) : ZMod (p ^ n))
    have hC : IsUnit C.det := by rw [matrixEqOne_9]; exact isUnit_one
    let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x => Matrix.mulVec C x
        invFun := fun x => Matrix.mulVec C⁻¹ x
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
    obtain ⟨ℒ, coneInProof_45, hmem, hYIdentity_2⟩ := kNeMatrix_2 S hZImpl e
    exact ⟨ℒ, coneInProof_45, fun a ha k => hmem a ha k, fun a b ha hb k l existsDenCast => hYIdentity_2 a b ha hb k l existsDenCast⟩

end ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory
