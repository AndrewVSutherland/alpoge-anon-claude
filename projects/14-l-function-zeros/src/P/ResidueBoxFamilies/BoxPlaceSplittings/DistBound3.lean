module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowBound2
public import P.ResidueBoxFamilies.BoxPlaceSplittings.BoxMatrix
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory.StCoprimeOneLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory


namespace PiEquivPiSubtypeProdStTheory

theorem distLeMatrix_22 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (u v b F : w.A.M.F) {ε : ℝ} (hd : dist (v ⊞₂ F) b ≤ ε)
    (hip : conePairing b u ≤ conePairing F u) :
    dist ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u) ^ 2 ≤ 2 * radius u * ε + ε ^ 2 - 2 * conePairing u v := by
  have h1 : dist ((u ⊞₂ v) ⊞₂ F) (v ⊞₂ F) ≤ radius u := by
    have h := RadialMetricAction.distBound (u ⊞₂ v) F v F
    have h' := RadialMetricAction.distBound u v 0 v
    rw [RadialMetricAction.xIdentity, dist_self, add_zero] at h'
    rw [dist_self, add_zero] at h
    exact h.trans h'
  have hA : 0 ≤ dist ((u ⊞₂ v) ⊞₂ F) b := dist_nonneg
  have h2 : dist ((u ⊞₂ v) ⊞₂ F) b ≤ radius u + ε :=
    (dist_triangle _ (v ⊞₂ F) _).trans (add_le_add h1 hd)
  have h3 : dist ((u ⊞₂ v) ⊞₂ F) b ^ 2 ≤ (radius u + ε) ^ 2 := pow_le_pow_left₀ hA h2 2
  have e1 := RadialMetricAction.integrableOnEqIoi ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u)
  have e2 := RadialMetricAction.integrableOnEqIoi ((u ⊞₂ v) ⊞₂ F) b
  have e3Impl := RadialMetricAction.powEqMatrix b u
  have i1Impl := RadialMetricAction.matrixBound ((u ⊞₂ v) ⊞₂ F) b u
  have i2Impl := RadialMetricAction.matrixBound u (u ⊞₂ v) F
  have i3Impl := ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity_31 u v
  have c1 := RadialMetricAction.matrixIdentity ((u ⊞₂ v) ⊞₂ F) u
  have c2 := RadialMetricAction.matrixIdentity F u
  linarith

theorem indepGt_28 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {X : MixedSampleSpace → Box Q} (hX : IsUniformLocal X) (π : Pl) :
    Indep (fun o => X o (e.lo π)) (fun o => X o (e.up π)) := by
  classical
  have hsplit : IsUniformLocal (pairVariables (fun o (i : {α // α = e.lo π}) => X o i)
      (fun o (i : {α // ¬ α = e.lo π}) => X o i)) :=
    ExportDependsOnTheory.submoduleIndep hX (Equiv.piEquivPiSubtypeProd (fun α => α = e.lo π) fun α => ZMod (Q α))
  have hNeInProof : e.up π ≠ e.lo π := fun h => by
    have h' := e.injective h
    simp at h'
  refine (indepIff.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · exact congrFun h ⟨e.lo π, rfl⟩
  · exact congrFun h ⟨e.up π, hNeInProof⟩

theorem distLeMul_85 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : InjectiveElimCondition Pl rInProof_4 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hlo : 3 ≤ sc.lo)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π)))
    (X : MixedSampleSpace → Box (e.matrixInProof_10 a Q)) (hX : IsUniformLocal X) (π : Pl) :
    dist ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π)))
      ((J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.lo π)) ⊞₂
        entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π))) ≤ 50 * sc.e := by
  classical
  have hXc : ∀ α, IsUniformLocal fun o => X o α := (iffCardSubmoduleIndep.1 hX).1
  have hI := indepGt_28 (e := e) hX π
  have hlowImpl : IsUniformLocal fun o => zMod_48 e a π (X o) :=
    comapGt (zMod_44 e fixInProof_2 π) X hX
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hqa : e.matrixInProof_10 a Q (e.up π) = a * Q (e.up π) := by simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.up]
  have hMulEqLeCeil_2 : e.matrixInProof_10 a Q (e.lo π) = Q (e.lo π) / a := by simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.lo]
  have hcop : ∀ P ∈ sc.ω.S, Nat.Coprime a P := fun P hP => by
    have h3 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := hlo.trans (sc.existsComputableEffectiveCase P hP).1
    rcases (show a = 1 ∨ a = 2 by have := fixInProof_2.1; omega) with h | h
    · rw [h]; exact Nat.coprime_one_left _
    · rw [h]
      refine (Nat.coprime_primes Nat.prime_two P.2).2 fun h2 => ?_
      have : ((P : ℕ) : ℝ) = 2 := by exact_mod_cast h2.symm
      linarith
  have hcard : (Fintype.card (ZMod (e.matrixInProof_10 a Q (e.up π))) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card, hqa]
    have hAevalGtElim : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQe : (Q (e.up π) : ℝ) ≤ Real.exp (sc.T ^ (1 / 1000 : ℝ)) := by
      rw [← Real.exp_log hAevalGtElim]; exact Real.exp_le_exp.2 (hLogLePow_11 _)
    have ha : (a : ℝ) ≤ Real.exp 1 := by
      have : (a : ℝ) ≤ 2 := by exact_mod_cast ha2Impl
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have hmarkedImpl : (100 : ℝ) ≤ sc.T :=
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ sc.T := hT.1
    have hrtImpl := ResidueFamilyEstimates.InvLeInvMulLtMulTheory.algLeCard hmarkedImpl
    push_cast
    calc (a : ℝ) * Q (e.up π) ≤ Real.exp 1 * Real.exp (sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul ha hQe hAevalGtElim.le (Real.exp_pos _).le
      _ = Real.exp (1 + sc.T ^ (1 / 1000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hpr : eventProbability (fun o => lieLeNorm (fun o => zMod_48 e a π (X o)) o ≠
      (((X o (e.up π)).val % a : ℕ) : ℤ) + a * lieLeNorm (fun o => X o (e.lo π)) o) ≤ sc.τ / 4 := by
    have heq : ∀ o, lieLeNorm (fun o => zMod_48 e a π (X o)) o =
        (((X o (e.up π)).val % a : ℕ) : ℤ) + a * lieLeNorm (fun o => X o (e.lo π)) o := by
      intro o
      have hvImpl : (X o (e.lo π)).val < Q (e.lo π) / a := by
        exact (ZMod.val_lt (X o (e.lo π))).trans_eq hMulEqLeCeil_2
      have hr : (X o (e.up π)).val % a < a := Nat.mod_lt _ fixInProof_2.1
      have hdvd : a * (Q (e.lo π) / a) = Q (e.lo π) := Nat.mul_div_cancel' (fixInProof_2.2 π)
      have hlt : a * (X o (e.lo π)).val + (X o (e.up π)).val % a < Q (e.lo π) := by
        have : a * (X o (e.lo π)).val + a ≤ a * (Q (e.lo π) / a) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvImpl
        omega
      simp only [lieLeNorm, zMod_48, InjectiveElimCondition.boxInProof_2, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast; ring
    rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun o ho => ho (heq o))]
    linarith [sc.valuePos_2]
  exact MatrixDimDimData.distLeMul_10 w (famZMod_32 π) (J' (e.lo π)) fixInProof_2.1 hcop (hXc _).1 hcard (hXc _) hI
    (fun L : ZMod (e.matrixInProof_10 a Q (e.up π)) => ((L.val % a : ℕ) : ℤ)) hlowImpl hpr

end PiEquivPiSubtypeProdStTheory

namespace PiEquivPiSubtypeProdStTheory_2

theorem famBound {T e d nu normedFieldEqNorm famBound_4 : ℝ} (realInProof_182 : (2700 : ℝ) ≤ T) (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ))
    (hDerivativeLeMul : 0 ≤ nu) (hnuImpl : nu ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hValueNonneg_175 : 0 ≤ normedFieldEqNorm)
    (hValuationLeOne : normedFieldEqNorm ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hip : -(50 * e * normedFieldEqNorm) ≤ famBound_4) (hd0Impl : 0 ≤ d)
    (hsq : d ^ 2 ≤ 2 * nu * (50 * e) + (50 * e) ^ 2 - 2 * famBound_4) :
    d ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hrtImpl : T ^ (1 / 1000 : ℝ) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hTT : 2 * T ≤ T ^ 2 := by nlinarith
  have hByIdentity_710 : nu ≤ T := by
    rw [← Real.sqrt_sq hDerivativeLeMul, ← Real.sqrt_sq hT0Impl.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hByIdentity_876 : normedFieldEqNorm ≤ T := by
    rw [← Real.sqrt_sq hValueNonneg_175, ← Real.sqrt_sq hT0Impl.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hE2Nonneg : e * T ^ 20 ≤ 1 := by
    have h1 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg hT0Impl.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ T ^ 20)
    rwa [h1, inv_mul_cancel₀ (by positivity)] at h2
  have he1 : e ≤ 1 := by
    have : (1 : ℝ) ≤ T ^ 20 := one_le_pow₀ coefficientNormInProof
    nlinarith
  have depInProof_132 : (2700 : ℝ) ≤ T ^ 17 := realInProof_182.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hExpIdentity_2 : 2700 * e * T ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left depInProof_132 (by positivity : (0 : ℝ) ≤ e * T ^ 3)
    have e1 : e * T ^ 3 * T ^ 17 = e * T ^ 20 := by ring
    linarith
  have hd2Impl : d ^ 2 ≤ 2700 * e * T := by
    have h1 := mul_le_mul_of_nonneg_left hByIdentity_710 (by positivity : (0 : ℝ) ≤ e)
    have h2 := mul_le_mul_of_nonneg_left hByIdentity_876 (by positivity : (0 : ℝ) ≤ e)
    have h3 : e * e ≤ e * T := mul_le_mul_of_nonneg_left (by linarith) he0
    nlinarith
  have hs : 2700 * e * T ≤ (T⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have : 2700 * e * T * T ^ 2 = 2700 * e * T ^ 3 := by ring
    linarith
  have hTi : T⁻¹ ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hdT : d ≤ T⁻¹ := by
    rw [← Real.sqrt_sq hd0Impl, ← Real.sqrt_sq (inv_pos.2 hT0Impl).le]; exact Real.sqrt_le_sqrt (by linarith)
  exact hdT.trans hTi

end PiEquivPiSubtypeProdStTheory_2

theorem distBound_208 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn) (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J)
    (boxInProof_31 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π)))
    (X : MixedSampleSpace → Box (e.matrixInProof_10 a Q)) (hX : IsUniformLocal X) (π : Pl) :
    dist (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π)) ⊞₂
          (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o))) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π)))
      (((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π)) ⊞₂
          (J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.lo π))) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π))) ≤ ResidueFamilyEstimates.oneInProof sc 1 := by

  classical
  have hXc : ∀ α, IsUniformLocal fun o => X o α := (iffCardSubmoduleIndep.1 hX).1
  have hI := PiEquivPiSubtypeProdStTheory.indepGt_28 (e := e) hX π
  have hLocIdentity_64 : Loc (fun o => X o (e.up π)) := (hXc _).1
  have hlowImpl : IsUniformLocal fun o => zMod_48 e a π (X o) := comapGt (zMod_44 e fixInProof_2 π) X hX
  have hSubmoduleMatrixEqFix_2 : IsFixedByStabilizer (fun o => X o (e.up π)) ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π))) :=
    (J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hXc _)
  have hSubmoduleMatrixIdentity_94 : IsFixedByStabilizer (fun o => X o (e.lo π)) ((J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.lo π))) :=
    (J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hXc _)
  have hMatrixConditionIdentity_52 : IsPolarToInvariants ((J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.lo π))) :=
    matrixCondition_4 w.A.prod ((J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ (hXc _))
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer (fun o => X o (e.up π)) (entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π))) := submoduleMatrix_3 hLocIdentity_64
  have hb := IndepIsDenseTheory.matrixIdentity_51 hI hMatrixConditionIdentity_52 hSubmoduleMatrixIdentity_94 hSubmoduleMatrixIdentity hSubmoduleMatrixEqFix_2
  have hAbsReLeNormIdentity_2 := (distIdentity_3 hI hMatrixConditionIdentity_52 hSubmoduleMatrixIdentity_94 hSubmoduleMatrixIdentity hSubmoduleMatrixEqFix_2).2
  have hAbsReLeNormIdentity := (distIdentity_3 hI hMatrixConditionIdentity_52 hSubmoduleMatrixIdentity_94 hSubmoduleMatrixEqFix_2 hSubmoduleMatrixIdentity).2
  have hPowIdentity_413 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π) := fun π =>
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hHn) (Nat.cast_nonneg _))
      (boxInProof_31 π)
  have valuationAlgebraMap_5 := PiEquivPiSubtypeProdStTheory.distLeMul_85 fixInProof_2 ha2Impl hT hlo hLogLePow_11 J' famZMod_32 X hX π
  have hip := ProdEqMulProdSubtypeNeStTheory.zModLeMatrix_8 fixInProof_2 ha2Impl hT hlo hPowIdentity_413 hLogLePow_11 J' famZMod_32 X hX π
  have hsq := PiEquivPiSubtypeProdStTheory.distLeMatrix_22 ((J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.up π)))
    ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e a π (X o)))
    ((J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.lo π)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π)))
    (entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π))) valuationAlgebraMap_5 hb.le
  rw [← hAbsReLeNormIdentity_2, RadialMetricAction.boxMidIdentityEq (entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π))), hAbsReLeNormIdentity, RadialMetricAction.boxMidIdentityEq
    ((J' (e.lo π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => X o (e.lo π)))] at hsq
  have hnuImpl := ResidueFamilyEstimates.LeOneAddRightTheory.powBoundInProof_245 hT (J' (e.up π)) (hXc (e.up π))
  have hValuationLeOne := ResidueFamilyEstimates.LeOneAddRightTheory.powBoundInProof_245 hT (famZMod_32 π) hlowImpl
  have hStInProof : (2700 : ℝ) ≤ sc.T :=
    calc (2700 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  exact PiEquivPiSubtypeProdStTheory_2.famBound hStInProof sc.valuePos.le hT.2.2 (valueNonneg _) hnuImpl (valueNonneg _) hValuationLeOne hip dist_nonneg hsq

end ArtinLSeries.BoxShearEstimates.BoxStTheory.StCoprimeOneLeftTheory
