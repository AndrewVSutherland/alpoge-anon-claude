module
public import P.GaloisReductionEstimates.LiftingModels.SubmonoidEndBound
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

section LocSubmoduleCondition_2
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : MixedSampleSpace → Γ} {arithmeticRoth : MixedSampleSpace → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem indepGt_15 {T : MixedSampleSpace → Fin N → Γ} (hT : IsUniformLocal T) (k : Fin N) :
    Indep (fun ω => T ω k) (fun ω (j : {j : Fin N // j ≠ k}) => T ω j) :=
  ((indepIff (E := fun ω => T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) => T ω j)).1
    (submoduleIndep hT (Equiv.piSplitAt k fun _ => Γ))).2.2

theorem indepGt_18 (hYW : IsUniformLocal (pairVariables Y arithmeticRoth)) :
    IsUniformLocal (fun ω j => Y ω + arithmeticRoth ω j) ∧ Indep (fun ω j => Y ω + arithmeticRoth ω j) Y := by
  obtain ⟨-, hW, hi⟩ := indepIff.1 hYW
  exact Indep.mvPolynomialDvdAeval hW hi.symm fun y => Equiv.addLeft fun _ => y

theorem indepGt_21 (hYW : IsUniformLocal (pairVariables Y arithmeticRoth)) (k : Fin N) :
    IsUniformLocal (fun ω => Y ω + arithmeticRoth ω k) ∧ Indep (fun ω => Y ω + arithmeticRoth ω k) arithmeticRoth := by
  obtain ⟨hY, -, hi⟩ := indepIff.1 hYW
  exact Indep.mvPolynomialDvdAeval hY hi fun w => Equiv.addRight (w k)

end LocSubmoduleCondition_2

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (η : MonotoneCharZeroCondition p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem submonoidEndBound_8 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : MixedSampleSpace → Γ'} {Y : MixedSampleSpace → Γ}
    {arithmeticRoth : MixedSampleSpace → Fin N → Γ} (hYW : IsUniformLocal (pairVariables Y arithmeticRoth)) (isIntegralInProof_182 : Indep L (pairVariables Y arithmeticRoth)) {z : W.M.F} (hz : IsPolarToInvariants z)
    (hIntermediateFieldMembership : IsFixedByStabilizer L z) {e : (MixedSampleSpace → Γ) → W.M.F} (he : IsCenteredEquivariant e) (c : ℝ≥0) (σ : Fin N → mixedRenamingGroup)
    (hMatrixZModEqAdd : ∀ j, moveVar (σ j) L = L) (hYBound_2 : ∀ j, moveVar (σ j) Y = fun ω => Y ω + arithmeticRoth ω j)
    (hMulIdentity_22 : ∀ j s', σ j • η.ringHomBound s' = η.ringHomBound s') :
    submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η - c * conePairing (entropyFiltration W Y) (e Y) - radius (e Y) * dist η (submonoidEnd.coeffEqSupport _ (c • entropyFiltration W arithmeticRoth)) / √(N : ℝ) ≤
      submonoidEnd.isIntegralToSubring s z η := by
  classical
  obtain ⟨hY, hW, hIndepIff_28⟩ := indepIff.1 hYW
  have hLocEqDec : Loc Y := hY.1
  have hLocIdentity_22 : Loc arithmeticRoth := hW.1
  have hT : IsUniformLocal (fun ω j => Y ω + arithmeticRoth ω j) := (indepGt_18 hYW).1
  have hIndepIdentity_88 : ∀ k : Fin N, Indep (fun ω => Y ω + arithmeticRoth ω k) Y := fun k =>
    (indepGt_18 hYW).2.mono (fun ω ω' h => congrFun h k) (submoduleInjectiveSubmodule Y)
  have hIndepEqIndepGt : ∀ k : Fin N, Indep (fun ω => Y ω + arithmeticRoth ω k) arithmeticRoth := fun k => (indepGt_21 hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω => Y ω + arithmeticRoth ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + arithmeticRoth ω j.1) := fun k h =>
    (indepGt_15 hT ⟨k, h⟩).mono (submoduleInjectiveSubmodule _) fun ω ω' h' => funext fun j =>
      congrFun h' ⟨j.1, fun hj => by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have hTotalDegreeLePow : ∀ k : Fin N, IsDeterminedBy (fun ω => Y ω + arithmeticRoth ω k) (pairVariables Y arithmeticRoth) := fun k ω ω' h => by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : arithmeticRoth ω = arithmeticRoth ω' := congrArg Prod.snd h
    show Y ω + arithmeticRoth ω k = Y ω' + arithmeticRoth ω' k
    rw [h1, h2]
  have valuationCondition_93 : ∀ k, σ k • e Y = e (fun ω => Y ω + arithmeticRoth ω k) := fun k => by
    rw [he.eqv (σ k) Y hY, hYBound_2 k]
  have hMatrixConditionIdentity_10 : ∀ k, IsPolarToInvariants (σ k • e Y) := fun k => by
    rw [valuationCondition_93 k]; exact he.isCentered _ (indepGt_21 hYW k).1
  have hSubmoduleMatrixIdentity_38 : ∀ k, IsFixedByStabilizer (fun ω => Y ω + arithmeticRoth ω k) (σ k • e Y) := fun k => by
    have h := (he.eqv.aevalEqU hY).smul (σ k)
    rwa [hYBound_2 k] at h
  have hIndep_4 : ∀ k, radius (σ k • e Y) = radius (e Y) := fun k => by
    have h := matrixIdentity_11 (σ k) (e Y) (e Y)
    rw [RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow] at h
    exact (pow_left_inj₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) two_ne_zero).1 h
  have hMatrixIdentity_71 : ∀ k, conePairing (entropyFiltration W (pairVariables Y arithmeticRoth)) (σ k • e Y) = conePairing (entropyFiltration W Y) (e Y) := fun k => by
    have hc : entropyFiltration W (pairVariables Y arithmeticRoth) = entropyFiltration W (pairVariables (fun ω => Y ω + arithmeticRoth ω k) arithmeticRoth) := by
      refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · have h1 : Y ω + arithmeticRoth ω k = Y ω' + arithmeticRoth ω' k := congrArg Prod.fst h
        have h2 : arithmeticRoth ω = arithmeticRoth ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : arithmeticRoth ω = arithmeticRoth ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + arithmeticRoth ω k = Y ω' + arithmeticRoth ω' k by rw [h1, h2]) h2
    rw [hc, RadialMetricAction.matrixIdentity, (matrixIdentity_19 (W := W) (hIndepEqIndepGt k) (hSubmoduleMatrixIdentity_38 k)).1, ← hYBound_2 k, ← locIdentity (σ k) hLocEqDec, matrixIdentity_11,
      RadialMetricAction.matrixIdentity]
  have hMatrixConditionIdentity_13 : ∀ (a : ℝ≥0) {y : W.M.F}, IsPolarToInvariants y → IsPolarToInvariants (a • y) := fun a y hy q hq => by
    rw [RadialMetricAction.matrixIdentity_4]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have hLtOfLeOfLtIdentity_2 : IsPolarToInvariants (0 : W.M.F) := fun q _ => by rw [RadialMetricAction.matrixEqZero_2]
  have hSubmoduleMatrixIdentity_42 : ∀ {Δ : Type} (Z : MixedSampleSpace → Δ), IsFixedByStabilizer Z (0 : W.M.F) := fun Z g _ => valueEqZero_4 g
  obtain ⟨e', heImpl⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k => if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h => by simp [h]⟩
  have key : ∀ k, k ≤ N →
      IsFixedByStabilizer (pairVariables Y arithmeticRoth) (RadialMetricAction.succBoxMem e' k) ∧
      IsFixedByStabilizer (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + arithmeticRoth ω j.1) (RadialMetricAction.succBoxMem e' k) ∧
      radius (RadialMetricAction.succBoxMem e' k) ^ 2 = k * radius (e Y) ^ 2 ∧
      conePairing (entropyFiltration W (pairVariables Y arithmeticRoth)) (RadialMetricAction.succBoxMem e' k) = k * conePairing (entropyFiltration W Y) (e Y) ∧
      RadialMetricAction.succBoxMem (fun i => z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ RadialMetricAction.succBoxMem e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [RadialMetricAction.succBoxMem, Nat.cast_zero, zero_mul, RadialMetricAction.valueEqZero_8, RadialMetricAction.matrixEqZero, RadialMetricAction.valueEqZero_3,
        RadialMetricAction.boxEqTop]
      exact ⟨hSubmoduleMatrixIdentity_42 _, hSubmoduleMatrixIdentity_42 _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := ih h.le
      have mvPolynomialOptionEquivPolynomial : e' k = σ ⟨k, h⟩ • e Y := heImpl k h
      have hSubmoduleMatrixEqMono : IsFixedByStabilizer (pairVariables Y arithmeticRoth) (e' k) := mvPolynomialOptionEquivPolynomial ▸ (hSubmoduleMatrixIdentity_38 _).mono (hTotalDegreeLePow _)
      show IsFixedByStabilizer (pairVariables Y arithmeticRoth) (RadialMetricAction.succBoxMem e' k ⊞₂ e' k) ∧
        IsFixedByStabilizer (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) => Y ω + arithmeticRoth ω j.1) (RadialMetricAction.succBoxMem e' k ⊞₂ e' k) ∧
        radius (RadialMetricAction.succBoxMem e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * radius (e Y) ^ 2 ∧
        conePairing (entropyFiltration W (pairVariables Y arithmeticRoth)) (RadialMetricAction.succBoxMem e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * conePairing (entropyFiltration W Y) (e Y) ∧
        RadialMetricAction.succBoxMem (fun i => z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (RadialMetricAction.succBoxMem e' k ⊞₂ e' k)
      refine ⟨(submoduleMatrixIsClosed _).1.box _ i1Impl _ hSubmoduleMatrixEqMono, ?_, ?_, ?_, ?_⟩
      · refine (submoduleMatrixIsClosed _).1.box _ (i2Impl.mono fun ω ω' h' => funext fun j => ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [mvPolynomialOptionEquivPolynomial]
          exact (hSubmoduleMatrixIdentity_38 _).mono fun ω ω' h' => congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
      · have h0 : conePairing (RadialMetricAction.succBoxMem e' k) (e' k) = 0 := by
          rw [RadialMetricAction.matrixIdentity, mvPolynomialOptionEquivPolynomial]
          exact matrixEqZero_3 (hU k h) (hMatrixConditionIdentity_10 _) (hSubmoduleMatrixIdentity_38 _) i2Impl
        rw [RadialMetricAction.powEqMatrix, i3Impl, h0, mvPolynomialOptionEquivPolynomial, hIndep_4]
        push_cast; ring
      · rw [matrixIdentity_74 (W := W) hYW i1Impl hSubmoduleMatrixEqMono, i4Impl, mvPolynomialOptionEquivPolynomial, hMatrixIdentity_71]
        push_cast; ring
      · have hb := RadialMetricAction.addIdentity_5 (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : IsPolarToInvariants ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact hMatrixConditionIdentity_13 _ hz
        have hp := (distIdentity_2 isIntegralInProof_182 (hMatrixConditionIdentity_13 k hz) hz hN2 ((submoduleMatrixIsClosed L).1.smul _ _ hIntermediateFieldMembership) hIntermediateFieldMembership i1Impl hSubmoduleMatrixEqMono).2.2
        rw [powBoundInProof_12, hp, hb]
        push_cast; rfl
  obtain ⟨hSfLeMul, -, hSn, hValuationIdentity_2, hbx⟩ := key N le_rfl
  have inlInr : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hLogBound : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : distLimUnder (fun k => z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N := by
    rw [RadialMetricAction.addIdentity_52, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, RadialMetricAction.boxIdentity, smul_smul, inv_mul_cancel₀ inlInr, one_smul]
  have hcon : submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η ≤ submonoidEnd.isIntegralToSubring s (z ⊞₂ (N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) η := by
    rw [← hm]
    have hK : IsGeodesicallyConvex {w : W.M.F | submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η ≤ submonoidEnd.isIntegralToSubring s w η} := by
      intro a ha b hb t ht
      have ha' : submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η ≤ submonoidEnd.isIntegralToSubring s a η := ha
      have hb' : submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η ≤ submonoidEnd.isIntegralToSubring s b η := hb
      show submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η ≤ submonoidEnd.isIntegralToSubring s (geodesicPoint a b t) η
      refine le_trans ?_ (submonoidEnd.leOfTendstoOfTendstoConstMul η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine kMembership_4 hK (N - 1) fun i hi => ?_
    have hi' : i < N := by omega
    show submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η ≤ submonoidEnd.isIntegralToSubring s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [isometrySmulLipschitzWithEq, hIntermediateFieldMembership _ (hMatrixZModEqAdd _), heImpl i hi']
    rw [hx, submonoidEndIdentity_3 η s (hMulIdentity_22 _)]
  have hSubmoduleMatrixEqSmul_4 : IsFixedByStabilizer (pairVariables Y arithmeticRoth) ((N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) := (submoduleMatrixIsClosed _).1.smul _ _ hSfLeMul
  have hFW : IsFixedByStabilizer (pairVariables Y arithmeticRoth) (entropyFiltration W arithmeticRoth) := (submoduleMatrix_3 hLocIdentity_22).mono (submoduleInjective_2 Y arithmeticRoth)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) z = radius (e Y) / √(N : ℝ) := by
    have h1 := (distIdentity_3 isIntegralInProof_182 hz hIntermediateFieldMembership hSubmoduleMatrixEqSmul_4 (hSubmoduleMatrixIdentity_42 _)).1
    rw [RadialMetricAction.boxEqTop] at h1
    rw [h1]
    show radius ((N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) = _
    have hs : radius (RadialMetricAction.succBoxMem e' N) = √(N : ℝ) * radius (e Y) := by
      rw [← Real.sqrt_sq (RadialMetricAction.valueNonneg (RadialMetricAction.succBoxMem e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (RadialMetricAction.valueNonneg _)]
    have hrrImpl : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 => hLogBound (by rw [← hrrImpl, h0, zero_mul])
    rw [RadialMetricAction.valuationIdentity_3, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at hrrImpl hr0 ⊢
    rw [← hrrImpl]
    field_simp
  have hPolynomialGtAlgebraMap : conePairing z (entropyFiltration W arithmeticRoth) = 0 := matrixEqZero_3 isIntegralInProof_182 hz hIntermediateFieldMembership hFW
  have hMatrixIdentity_83 : conePairing (z ⊞₂ (N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) (entropyFiltration W arithmeticRoth) = conePairing ((N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) (entropyFiltration W arithmeticRoth) := by
    have hp := (distIdentity_2 isIntegralInProof_182 hz hLtOfLeOfLtIdentity_2 (by rwa [RadialMetricAction.boxEqTop]) hIntermediateFieldMembership (hSubmoduleMatrixIdentity_42 _) hSubmoduleMatrixEqSmul_4 hFW).2.1
    rwa [RadialMetricAction.xIdentity, RadialMetricAction.matrixEqZero, zero_add] at hp
  have hMatrixEqBy_22 : 0 ≤ conePairing (entropyFiltration W Y) (RadialMetricAction.succBoxMem e' N) := by
    refine le_trans (le_of_eq ?_) (RadialMetricAction.rangeLeMatrix (entropyFiltration W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [heImpl i hi', RadialMetricAction.matrixIdentity]
    exact matrixEqZero_3 (hIndepIdentity_88 _) (hMatrixConditionIdentity_10 _) (hSubmoduleMatrixIdentity_38 _) (submoduleMatrix_3 hLocEqDec)
  have spanUniv_33 : conePairing ((N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) (entropyFiltration W arithmeticRoth) ≤ conePairing (entropyFiltration W Y) (e Y) := by
    have hb := RadialMetricAction.matrixBound ((N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) (entropyFiltration W Y) (entropyFiltration W arithmeticRoth)
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIff_28).1, RadialMetricAction.matrixIdentity _ (entropyFiltration W (pairVariables Y arithmeticRoth)), RadialMetricAction.matrixIdentity _ (entropyFiltration W Y),
      RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2, hValuationIdentity_2, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ hLogBound] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * conePairing (entropyFiltration W Y) (RadialMetricAction.succBoxMem e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hMatrixEqBy_22
    linarith
  have hq := submonoidEnd.subLeDist_7 η (submonoidEnd.coeffEqSupport _ (c • entropyFiltration W arithmeticRoth)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) z
  rw [submonoidEnd.matrixIdentity_50, submonoidEnd.matrixIdentity_50, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2, hMatrixIdentity_83, hPolynomialGtAlgebraMap, hdist] at hq
  have hc : (c : ℝ) * conePairing ((N : ℝ≥0)⁻¹ • RadialMetricAction.succBoxMem e' N) (entropyFiltration W arithmeticRoth) ≤ c * conePairing (entropyFiltration W Y) (e Y) :=
    mul_le_mul_of_nonneg_left spanUniv_33 c.coe_nonneg
  have hr : radius (e Y) / √(N : ℝ) * dist η (submonoidEnd.coeffEqSupport _ (c • entropyFiltration W arithmeticRoth)) =
      radius (e Y) * dist η (submonoidEnd.coeffEqSupport _ (c • entropyFiltration W arithmeticRoth)) / √(N : ℝ) := by ring
  linarith

end ZeroFreeHalfPlane.Cone
