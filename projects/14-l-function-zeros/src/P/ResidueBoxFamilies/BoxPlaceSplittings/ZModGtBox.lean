module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Space
public import P.ResidueBoxFamilies.BoxPlaceSplittings.MvPolynomialGt2
public import P.ResidueBoxFamilies.BoxPlaceSplittings.BoxHBX
public import P.ResidueBoxFamilies.BoxPlaceSplittings.BoxGtSqrt
public import P.ResidueBoxFamilies.BoxPlaceSplittings.MvPolynomialGt

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

theorem mulBoundInProof_395 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 7 * ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have depCondition_6 : (7 : ℝ) ^ (14 : ℕ) ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7 : ℝ) ≤ 10) 14).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT.1
  have h7 : (7 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    calc (7 : ℝ) = ((7 : ℝ) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ ((1 : ℝ) / 14) := Real.rpow_le_rpow (by positivity) depCondition_6 (by norm_num)
      _ ≤ sc.T ^ ((2 : ℝ) / 27) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hsplit : ResidueFamilyEstimates.oneInProof sc 2 = ResidueFamilyEstimates.oneInProof sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl]
    norm_num
  have h3 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := Real.rpow_nonneg hT0Impl.le _
  have hpos : 0 < sc.T ^ ((2 : ℝ) / 27) := Real.rpow_pos_of_pos hT0Impl _
  rw [hsplit]
  calc 7 * (ResidueFamilyEstimates.oneInProof sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹) = ResidueFamilyEstimates.oneInProof sc 3 * (7 / sc.T ^ ((2 : ℝ) / 27)) := by ring
    _ ≤ ResidueFamilyEstimates.oneInProof sc 3 * 1 := by gcongr; rw [div_le_one hpos]; exact h7
    _ = ResidueFamilyEstimates.oneInProof sc 3 := mul_one _

theorem boxEqZMod_3 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {Q' q' : σ → ℕ} (b : Box Q') (c : Box q') :
    e.boxInProof_4 (zMod_2 b c) = zMod_2 (e.boxInProof_4 b) (e.boxInProof_4 c) := by
  funext α
  by_cases h : e.BoxCondition_3 α <;> simp [InjectiveElimCondition.boxInProof_4, zMod_2, h]

theorem actInProof_30 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : FamImpl w Γ}
    {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (he : ∀ b c, act b c = act' b c) : Le act' ξ y δ := by
  have hfunImpl : act = act' := funext fun b => funext fun c => he b c
  subst hfunImpl
  exact h

theorem zModGtBox {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ}
    {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)]
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hlo : 3 ≤ sc.lo)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn)
    (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J)
    (boxInProof_31 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (logMatrix : ∀ α, Real.log (e.matrixInProof_10 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {t : ℝ≥0} (ht : 1 ≤ t) (subringInProof_71 R' : ℕ) {st st' : σ → ℕ → ℝ → ℝ≥0} (hMatrixIdentity_15 : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α))
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π)))
    (Z : FamImpl w (Box q)) {d e₁ : ℝ}
    (hle : Le zMod_2 (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t subringInProof_71 fun v =>
        comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) Z d)
    (valuationAlgebraMap_5 : CondSuccCondition (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd fixInProof_2 wi)
        (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t subringInProof_71 fun v =>
          comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (famBox_6 e fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)) e₁) :
    Le zMod_2 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (toExtLeMatrix 1 e.boxInProof_4 e.mvPowerSeries_5 (distDistBound 1 (e.boxInProof_6 a wi) (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) Z)))
      (d + 2 * e₁ + ResidueFamilyEstimates.oneInProof sc 3 * Real.sqrt (Fintype.card σ) + 10 / t) := by
  classical
  rcases isEmpty_or_nonempty σ with valuationCondition_93 | hOrderOfIdentity
  · have hsub : ∀ M : σ → ℕ, Subsingleton (Box M) := fun M => ⟨fun x y => funext fun α => isEmptyElim α⟩
    refine ⟨fun c => ⟨fun x y _ => @Subsingleton.elim _ (hsub _) x y,
      fun x => ⟨x, @Subsingleton.elim _ (hsub _) _ _⟩⟩, fun A X modInProof => ?_⟩
    have hA : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => @Subsingleton.elim _ (hsub _) _ _
    rw [hA, dist_self]
    have hd : 0 ≤ d := le_trans dist_nonneg (hle.2 (fun o => e.ex a wi (A o)) (fun o => e.ex a wi (X o))
      (ExportDependsOnTheory.submoduleIndep modInProof ((Equiv.ofBijective _ (bijectiveInProof_2 e fixInProof_2 wi)).prodCongr
        (Equiv.ofBijective _ (bijectiveInProof_2 e ha wi)))))
    have he : 0 ≤ e₁ := le_trans dist_nonneg (valuationAlgebraMap_5 A ((indepIff (E := A) (E' := X)).1 modInProof).1)
    have h3 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 * Real.sqrt (Fintype.card σ) :=
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _) (Real.sqrt_nonneg _)
    have ht0Impl : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    linarith
  · have hq1Impl : ∀ α, q α ≤ Q α := fun α => by
      have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
      have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
      exact_mod_cast this
    have ha1Impl : 0 < a := ha.1
    have h1 := actInProof_16 (actInProof_3 (actGt (actGt_3 hle
      (Equiv.ofBijective _ (bijectiveInProof_2 e fixInProof_2 wi))) (e.bijectiveBijectiveIffInjectiveAnd ha wi)) valuationAlgebraMap_5) 1 (e.boxInProof_6 a wi)
    have hn2 : CondSuccCondition (add (distDistBound 1 (e.boxInProof_6 a wi) (aevalIff : FamImpl w (Box (e.matrixInProof_10 a q))))
        (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) Z))
        (distDistBound 1 (e.boxInProof_6 a wi) (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) Z)) 0 := by
      intro X _
      simp [add, distDistBound, aevalIff, FamImpl.famInProof_4, xIdentity, boxMidIdentityEq]
    have h2 := actInProof_2 (actInProof_6 (mvPolynomialGt_11 ha fixInProof_2 ha2Impl hT hσ hw hwH hHn hMatrixBound hJImpl boxInProof_31 hQ hLogLePow_11 J' famZMod_32)
      (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) Z)) hn2
    have h4 := ActCoeIcoTheory.mvPolynomialGt_24 ha fixInProof_2 ha2Impl hT hσ hQ hLogLePow_11 logMatrix wi J' famZMod_32 (actGt_4 h1 h2)
    have h5 := actInProof_15 h4 h4.1 1 e.boxInProof_4 e.boxInProof_4 (fun u v => zMod_2 v u)
      (fun u => (bijectiveGt (Q := e.matrixInProof_10 a Q) u).1) (fun b c => by
        rw [HB'XStepTheory.mvPolynomialIdentity_151, boxEqZMod_3])
    have h6Impl := actInProof_3 h5
      (boxGtSqrt ha fixInProof_2 ha2Impl hT hlo hσ hw hwH hHn hMatrixBound hJImpl boxInProof_31 hQ hLogLePow_11 J' famZMod_32)
    have h8Impl := actInProof_30 (act' := zMod_2) (actGt_4 h6Impl
      (mvPolynomialGt_33 ha fixInProof_2 ha2Impl hT hσ hw hwH hHn hMatrixBound hJImpl boxInProof_31 hQ hLogLePow_11 J' famZMod_32 Z))
      (fun b c => mvPolynomialEqZMod_3 e ha1Impl (fun π => hq1Impl _) b c)
    have h9Impl := actInProof_15 h8Impl (fun c => bijectiveGt c) 1 e.mvPowerSeries_5 e.mvPowerSeries_5 (fun u v => zMod_2 v u)
      (fun u => (bijectiveGt (Q := e.matrixInProof_10 a Q) u).1) (fun b c => zModIdentity_116 e b c)
    have h11Impl := actInProof_3 (actUnivCard h9Impl 1)
      (boxGtSqrt_2 ha fixInProof_2 ha2Impl hT hσ hw hwH hHn hMatrixBound hJImpl boxInProof_31 hQ hLogLePow_11 J' famZMod_32)
    refine actInProof h11Impl ?_
    have hMulLeMulOfNonnegRightIdentity_34 := mul_le_mul_of_nonneg_right (mulBoundInProof_395 hT) (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    have ht0Impl : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    nlinarith

end ArtinLSeries.BoxShearEstimates.BoxStTheory
