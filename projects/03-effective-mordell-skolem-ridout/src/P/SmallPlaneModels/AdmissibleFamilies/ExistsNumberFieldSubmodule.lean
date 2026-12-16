module
public import P.SmallPlaneModels.AdmissibleFamilies.ValueTriv
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLeJump4
public import P.SmallPlaneModels.AdmissibleFamilies.JumpIdentity2
public import P.SmallPlaneModels.AdmissibleFamilies.LinearIndependentEqBijectiveKer
public import P.SmallPlaneModels.SectionLatticeNorms.MatrixLtLam
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
import all P.SmallPlaneModels.SectionLatticeNorms.MatrixLtLam

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (h : C.ValuationFilterCondition_3 J b)
include hG hs h

theorem ValuationFilterCondition_3.existsNumberFieldSubmodule (hT : LogConditionLeafData) (hd : d ≤ b) (he : X.SpanEqSubmoduleSpanReductionData J e) (hJImpl : X.size ≤ J)
    (k : ValuationSubringNeZeroUnitGermData s.σ.g) :
    ∃ (f : Fin (branchInProof s.σ.g k.1) → X.K) (lam : Fin (branchInProof s.σ.g k.1) → ℝ),
      SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer k.1) ((C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer k.1) k.1) ((C.matrixCard hT).norm s.logInProof_14 k.1)
        ((jump^[5] G b : ℕ) * ((discr X.F).natAbs : ℝ) ^ jump^[5] G b) f lam ∧
      ∀ a, X.MemBijectiveKerSmallAevalAevalData J e (la s.σ.chartSize) k.1 (jump^[5] G b) (f a) ∧ 0 < lam a ∧
        |Real.log (lam a)| ≤ (jump^[5] G b : ℕ) * J := by
  classical
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hk := Finset.mem_Icc.1 k.2
  set H := jump^[4] G with hPInProof_3
  have hH : ValuationCondition H := hG.valuationConditionEffectiveForm 4
  have hupImpl : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ H^[n] b → x ≤ jump^[5] G b := fun n hn hx =>
    hG.xLeEffectiveForm_3 (k := 4) hn hx
  have hGH : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ H b := fun n hn hx =>
    hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm hn hx) (by norm_num)
  have hHH : ∀ {i j : ℕ}, i ≤ j → H^[i] b ≤ H^[j] b := fun hij => hH.powLeSize hij le_rfl
  have expInProof_149 : ∀ {j : ℕ}, 1 ≤ j → H b ≤ H^[j] b := fun hj => hH.powLeSize (i := 1) hj le_rfl
  have hg0 : s.σ.g ≤ G^[0] b := hs.model.genusImpl
  have hgb : s.σ.g ≤ G^[5] b := hG.lamInProof_2 5 hs.model.genusImpl
  have hdb : d ≤ G^[5] b := hG.lamInProof_2 5 hd
  have hcb : laInProof s.σ.g ≤ G^[5] b := powBoundInProof_242 hG (i := 0) hg0
  have hkbImpl : k.1 ≤ G^[5] b := finsuppBound hG (i := 0) hg0 k
  obtain ⟨u, hu, hli, hspanImpl⟩ : ∃ u : Fin (branchInProof s.σ.g k.1) → X.K,
      (∀ a, X.MemBijectiveKerSmallAevalAevalData J e (la s.σ.chartSize) k.1 (G^[5 + 140] b) (u a)) ∧
      LinearIndependent X.F u ∧ Submodule.span X.F (Set.range u) = X.bijectiveKer k.1 :=
    BaseRedAlgebraMapOnFunData.AlgebraMapMapRingHomCondition.linearIndependentEqBijectiveKer hG hg hgb hdb hcb he (C.rangeInProof (s.σ.base 0)) (C.rangeInProof (s.σ.base 1))
      C.covers (by omega) hkbImpl
  have hs0 : s.SizePolyCentreClassesData (G^[0] b) := hs
  have hm : branchInProof s.σ.g k.1 ≤ H b := hGH 9 (by norm_num) (powBoundInProof_100 hG hgb hkbImpl)
  have hΦ : Nat.card s.ArithmeticCarrierCarrier ≤ H b := hGH 4 (by norm_num) (hs0.cardLePow_15 hG)
  have hB : s.logInProof_14 ≤ H b := hGH 20 (by norm_num) (hs0.logLePow_30 hG)
  have hn : s.σ.irredInProof * s.β.d ≤ H b :=
    hGH 4 (by norm_num) (hG.mulLeMax (hs.model.powBoundInProof_39 hG (i := 0)) (hG.lamInProof_2 3 hs.branch.degree))
  have hkH : k.1 ≤ H b := hGH 5 (by norm_num) hkbImpl
  have hBDvdH : b ≤ H b := hH.bLePow 1 b
  have hnDImpl : s.σ.irredInProof * s.β.d * (k.1 * s.irredInProof_3) ≤ s.logInProof_14 := by
    have hk' : k.1 ≤ 8 * s.σ.irredInProof + 2 := by
      unfold DepTauCardDepData.irredInProof
      omega
    have hF : 0 < Fintype.card (BranchCarrierCarrier s.σ.g) := Fintype.card_pos
    unfold BasisBranchData.logInProof_14 BasisBranchData.branchInProof_2
    calc s.σ.irredInProof * s.β.d * (k.1 * s.irredInProof_3)
        ≤ (s.σ.irredInProof * s.β.d + 1) * ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
      _ ≤ Fintype.card (BranchCarrierCarrier s.σ.g) * (s.σ.irredInProof * s.β.d + 1) *
          ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hF
  have hdisc : Real.log ((discr X.F).natAbs : ℝ) ≤ max 1 J := by
    have h1 := X.arithmeticLeSize
    simp only [Arithmetic.modularFormCard.logDiscr] at h1
    rw [Nat.cast_natAbs]
    push_cast
    linarith [le_max_right 1 J]
  have h1 : C.ValuationFilterCondition_3 J (H^[2] b) := h.mono (hBDvdH.trans (expInProof_149 (by norm_num)))
  have hu1 : ∀ a, X.MemBijectiveKerSmallAevalAevalData J e (la s.σ.chartSize) k.1 (H b) (u a) := fun a =>
    (hu a).mono (hGH 145 (by norm_num) le_rfl)
  have htrivImpl : ∀ (η : s.ArithmeticCarrierCarrier) a,
      C.PolyCondition J (s.opensInProof_2 η) (H^[2] b) (((C.matrixCard hT).frame η).triv k.1 (u a)) :=
    fun η a => ((h.mono hBDvdH).triv hG (hs.mono hBDvdH) (s.opensInProof_2 η) η hkH (hu1 a)).mono
      (hG.xLeEffectiveForm_4 (k := 3) (l := 4) (i := 1) (by norm_num) le_rfl)
  have hcard2 : ∀ hCardBranch : s.ArithmeticCarrierCarrier, Nat.card (Fin (branchInProof s.σ.g k.1)) ≤ H^[2] b := fun _ => by
    rw [Nat.card_fin]; exact hm.trans (expInProof_149 (by norm_num))
  have htrImpl : ∀ η (γ : Fin (branchInProof s.σ.g k.1) → ℕ), ∑ a, γ a ≤ s.σ.irredInProof * s.β.d →
      (sizeMax X.F J).starRingEndEqPadicAlgCl.size (((C.matrixCard hT).frame η).aevalIdentityTrace
        (∏ a, ((C.matrixCard hT).frame η).triv k.1 (u a) ^ γ a)) ≤ H^[3] b := fun η γ hγ =>
    (h1.sizeMaxLeJump_4 hG η (κ := Fin (branchInProof s.σ.g k.1)) (hcard2 η)
      (htrivImpl η) (fun a => ((C.matrixCardBijectiveKer hT k.1).isBounded η (u a) (hu a).mem).1)
      fun a => ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ).trans
        (hn.trans (expInProof_149 (by norm_num)))).trans
      (hG.xLeEffectiveForm_4 (k := 2) (l := 4) (i := 2) (by norm_num) le_rfl)
  have h3 : ∀ {x : ℕ}, x ≤ H b → x ≤ H^[3] b := fun hx => hx.trans (expInProof_149 (by norm_num))
  obtain ⟨f, lam, P, hred, hf, hP, hlam⟩ := FrameFrameHeightOneSpectrumTrivData.matrixLtLam hG (b := H^[3] b)
    (Φ := s.ArithmeticCarrierCarrier) (S := C.matrixCard hT) (E := X.bijectiveKer k.1) (k := k.1) (u := u) (B := s.logInProof_14)
    (h3 hΦ) (h3 hm) (h3 hn) (h3 hB) (h3 (by rw [X.finrank_eq]; exact hd.trans hBDvdH)) hnDImpl hdisc (C.matrixCardBijectiveKer hT k.1) hli hspanImpl htrImpl
  have hQ : jump^[2] G (H^[3] b) ≤ jump^[5] G b :=
    hupImpl 4 (by norm_num) (hG.xLeEffectiveForm_4 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
  have hJ1 : 1 ≤ J := X.oneLeMax.trans hJImpl
  have hD1 : (1 : ℝ) ≤ ((discr X.F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero X.F)
  refine ⟨f, lam, lamInProof_46 hred ?_ fun v x => FrameFrameHeightOneSpectrumTrivData.normNonneg x, fun a => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (by exact_mod_cast hQ) (pow_le_pow_right₀ hD1 hQ)
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.cast_nonneg _)
  · rw [hf a]
    have modularGroup : ∀ c, (sizeMax X.F J).size (P a c) ≤ H^[4] b := fun c =>
      (hP a c).trans (hG.xLeEffectiveForm_4 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
    refine (BaseRedAlgebraMapOnFunData.MemBijectiveKerSmallAevalAevalData.cardIdentity_34 hG (i := 0) (b := H^[4] b)
      (by rw [Nat.card_fin]; exact hm.trans (expInProof_149 (by norm_num))) modularGroup fun c => (hu1 c).mono (expInProof_149 (by norm_num))).mono ?_
    refine hupImpl 5 (by norm_num) ?_
    rw [Function.iterate_succ_apply']
    exact (hG.xLeEffectiveForm (n := 2) (by norm_num) le_rfl).trans (hG.jumpLeRoot 1 3 _)
  · obtain ⟨hpos, differentiableOnEqExp⟩ := hlam a
    refine ⟨hpos, differentiableOnEqExp.trans ?_⟩
    rw [max_eq_right hJ1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (zero_le_one.trans hJ1)

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
