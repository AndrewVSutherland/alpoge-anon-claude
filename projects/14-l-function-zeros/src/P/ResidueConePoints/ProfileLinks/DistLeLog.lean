module
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange
public import P.ResidueConePoints.ProfileLinks.KNeMatrix
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.WittFrames.HbestZModLe
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

theorem distLeLog_17 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {subMembership : ℝ≥0} {J : Set ℝ}
    (hJImpl : MeasurableSet J) (hJSubsetIci : J ⊆ Set.Ici (2 * (subMembership : ℝ)) ∩ windowRange p) :
    dist (fibZMod p (onePointZMod_16 p) (fun x => coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) •
        coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))
      (ZeroFreeHalfPlane.Cone.lNeCard S n (fun _ : Fin (r + 1) =>
        (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) Z) ^ 2 ≤
      (r + 1) * r ^ 2 * n * Real.log p := by
  classical
  set I : ℝ := weightInner p (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0)))
    (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set z : OnePoint (ZMod p) → W.M.F := fun x => coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) •
    coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (mulEqZero (idealInclusion_2 p x)) with hz
  set X := ZeroFreeHalfPlane.Cone.lNeCard S n (fun _ : Fin (r + 1) =>
    (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) Z with hX
  set s := SpecAlgebraicClosureCarrier.idealInclusion p (some 0)
  have h1 := subMembershipLeLog_2 S hW hn hp hZImpl hJImpl hJSubsetIci (Z' := fun _ : MixedSampleSpace => ()) (AbsSubLeExpectEqSumDivCardTheory.indepGt hZImpl.1)
    (y := fun _ => 0) (fun _ _ => MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) s
  simp only [RadialMetricAction.boxEqTop, OnePointMeasurableRealToNNRealTheory.valueEqZero_38, RadialMetricAction.valueEqZero_8] at h1
  have h3 : n * subMembership ^ 2 * r * I * 2 * (r * (r + 1) / 2) ≤ conePairing (fibZMod p (onePointZMod_16 p) z s) X := by
    refine le_trans (le_of_eq ?_) (sumBound_10 (onePointZMod_16 p) z s X)
    rw [Finset.sum_congr rfl fun x _ => matrixEqSubMembership S hJImpl hZImpl _ subMembership _,
      sumIdentity_105 (fun k => (n : ℝ) * ((subMembership * (coeffGt k).toNNReal : ℝ≥0) : ℝ) * subMembership * r * I * (r * (r + 1) / 2))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (coeffGtIdentity_9.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, coeffGtIdentity_9.2]
    ring
  rw [RadialMetricAction.integrableOnEqIoi, ← RadialMetricAction.matrixEqPow X, hX, matrixEqSubMembership_2 S hJImpl hZImpl subMembership]
  push_cast at h1 h3 ⊢
  nlinarith

private theorem sumIdentity_659 {κ : ℕ} (f : Fin κ → Fin κ → ℝ) (hf : ∀ k l, k ≠ l → f k l = 0) :
    ∑ k, ∑ l, f k l = ∑ k, f k k :=
  Finset.sum_congr rfl fun k _ =>
    Finset.sum_eq_single k (fun l _ hl => hf k l (Ne.symm hl)) (by simp)

theorem distLeLog_10 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {subMembership : ℝ≥0} {J : Set ℝ}
    (hJImpl : MeasurableSet J) (hJSubsetIci : J ⊆ Set.Ici (2 * (subMembership : ℝ)) ∩ windowRange p) :
    dist (fibZMod p (onePointZMod_16 p) (fun x => boxSum Finset.univ fun k : Fin κ =>
        coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0)))
          (fun ω => Z ω k) (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))
      (boxSum Finset.univ fun k : Fin κ => ZeroFreeHalfPlane.Cone.lNeCard S n (fun _ : Fin (r + 1) =>
        (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) fun ω => Z ω k) ^ 2 ≤
      κ * ((r + 1) * r ^ 2 * n * Real.log p) := by
  classical
  set I : ℝ := weightInner p (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0)))
    (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set c : FinSignTypeAttributeData r := fun _ => (subMembership * r) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0)) with hc
  have hcTImpl : MeasurableConditionCondition n c := fun _ => measurableConditionGt_3 hJImpl _
  have hPowEqPowAdd : ∀ k, IsUniformLocal fun ω => Z ω k := fun k => ((iffCardSubmoduleIndep (E := fun k ω => Z ω k)).1 hZImpl).1 k
  set L : Fin κ → OnePoint (ZMod p) → W.M.F := fun k x =>
    coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • coneInProof_6 r n (J.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (mulEqZero (idealInclusion_2 p x)) with hL
  set submoduleExpIdentity_31 : Fin κ → W.M.F := fun k => ZeroFreeHalfPlane.Cone.lNeCard S n c fun ω => Z ω k with hBoundedDegreeIdentity
  set s0 := SpecAlgebraicClosureCarrier.idealInclusion p (some 0)
  choose ℒ coneInProof_45 hmem hYIdentity_2 using fun w => kNeMatrix S hZImpl w
  have algebraicClosureInProof_18 : ∀ k w, submoduleExpIdentity_31 k = coneRev S n c (fun ω => Z ω k) w := fun k w =>
    (coneIdentity_7 S hcTImpl (fun _ => rfl) (hPowEqPowAdd k) w).symm
  have hStarProjectionApplyMemIdentity : ∀ k x, L k x ∈ ℒ (mulEqZero (idealInclusion_2 p x)) := fun k x => hmem _ _ (indicatorGt hJImpl _) k
  have hAevalEqMvPolynomial_2 : ∀ k w, submoduleExpIdentity_31 k ∈ ℒ w := fun k w => by rw [algebraicClosureInProof_18 k w]; exact hmem w c hcTImpl k
  set B : ℝ := n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * subMembership) ^ 2 * I) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ I := by
      rw [hI, ← measureEqMeasurePrime]
      exact setIntegral_nonneg ZeroFreeHalfPlane.Cone.measurableSetInProof fun μ _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    positivity
  have hnorm : ∀ t : Finset (Fin κ),
      radius (fibZMod p (onePointZMod_16 p) (fun x => boxSum t fun k => L k x) s0) ^ 2 ≤ t.card * B := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [spanEqZero, OnePointMeasurableRealToNNRealTheory.valueEqZero_38, RadialMetricAction.valueEqZero_8, Finset.card_empty]
      simp
    · intro a t ha ih
      have hsplit : (fun x => boxSum (insert a t) fun k => L k x) =
          fun x => L a x ⊞₂ boxSum t fun k => L k x := by
        funext x
        exact spanIdentity_4 (coneInProof_45 (mulEqZero (idealInclusion_2 p x))) ha fun k _ => hStarProjectionApplyMemIdentity k x
      have hind : Indep (fun ω => Z ω a) fun ω (k : t) => Z ω k :=
        IsUniformLocal.indepGt_4 (E := fun k ω => Z ω k) hZImpl (i := Subtype.val) fun k h => ha (h ▸ k.2)
      have hfix : ∀ v ∈ onePointZMod_16 p, IsFixedByStabilizer (fun ω (k : t) => Z ω k) (boxSum t fun k => L k v) := by
        intro v _ g hg
        rw [spanIdentity_2]
        refine spanIdentity fun k hk => ?_
        refine IsFixedByStabilizer.mono (submoduleMatrix_22 S (indicatorGt hJImpl _) (hPowEqPowAdd k) _) (fun ω ω' h => ?_) g hg
        exact congrFun h ⟨k, hk⟩
      have h := subMembershipLeLog_2 S hW hn hp (hPowEqPowAdd a) hJImpl hJSubsetIci hind hfix s0
      rw [hsplit, Finset.card_insert_of_notMem ha]
      calc radius (fibZMod p (onePointZMod_16 p) (fun x => L a x ⊞₂ boxSum t fun k => L k x) s0) ^ 2
          ≤ B + radius (fibZMod p (onePointZMod_16 p) (fun x => boxSum t fun k => L k x) s0) ^ 2 := h
        _ ≤ ((t.card + 1 : ℕ) : ℝ) * B := by push_cast; nlinarith [ih]
  have hX2 : conePairing (boxSum Finset.univ submoduleExpIdentity_31) (boxSum Finset.univ submoduleExpIdentity_31) =
      κ * ((r + 1) * (n * (((r : ℝ) * subMembership) ^ 2 * I))) := by
    rw [(coneInProof_45 (mulEqZero 0)).matrixIdentity_76 (fun k _ => hAevalEqMvPolynomial_2 k _) (fun k _ => hAevalEqMvPolynomial_2 k _),
      sumIdentity_659 _ fun k l existsDenCast => by rw [algebraicClosureInProof_18 k (mulEqZero 0), algebraicClosureInProof_18 l (mulEqZero 0)]; exact hYIdentity_2 _ c c hcTImpl hcTImpl k l existsDenCast]
    simp only [hBoundedDegreeIdentity, hc, matrixEqSubMembership_2 S hJImpl (hPowEqPowAdd _) subMembership, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have hMatrixIdentity_19 : ∀ x, conePairing (boxSum Finset.univ fun k => L k x) (boxSum Finset.univ submoduleExpIdentity_31) =
      κ * (n * (subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal : ℝ≥0) * subMembership * r * I * (r * (r + 1) / 2)) := fun x => by
    rw [(coneInProof_45 (mulEqZero (idealInclusion_2 p x))).matrixIdentity_76 (fun k _ => hStarProjectionApplyMemIdentity k x) (fun k _ => hAevalEqMvPolynomial_2 k _),
      sumIdentity_659 _ fun k l existsDenCast => by
        rw [algebraicClosureInProof_18 l (mulEqZero (idealInclusion_2 p x))]; exact hYIdentity_2 _ _ c (indicatorGt hJImpl _) hcTImpl k l existsDenCast]
    simp only [hL, hBoundedDegreeIdentity, hc, matrixEqSubMembership S hJImpl (hPowEqPowAdd _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h3 : κ * (n * subMembership ^ 2 * r * I * 2 * (r * (r + 1) / 2)) ≤
      conePairing (fibZMod p (onePointZMod_16 p) (fun x => boxSum Finset.univ fun k => L k x) s0) (boxSum Finset.univ submoduleExpIdentity_31) := by
    refine le_trans (le_of_eq ?_) (sumBound_10 (onePointZMod_16 p) _ s0 _)
    rw [Finset.sum_congr rfl fun x _ => hMatrixIdentity_19 x, sumIdentity_105 (fun k => (κ : ℝ) *
      (n * ((subMembership * (coeffGt k).toNNReal : ℝ≥0) : ℝ) * subMembership * r * I * (r * (r + 1) / 2)))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (coeffGtIdentity_9.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, coeffGtIdentity_9.2]
    ring
  have h1 := hnorm Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [RadialMetricAction.integrableOnEqIoi, ← RadialMetricAction.matrixEqPow (boxSum Finset.univ submoduleExpIdentity_31), hX2]
  push_cast at h1 h3 ⊢
  nlinarith

end ArtinLSeries.Filter
