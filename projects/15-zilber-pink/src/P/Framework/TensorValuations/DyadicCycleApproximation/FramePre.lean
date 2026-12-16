module
public import P.Framework.DyadicCycleBound.ParameterChoices.ExistsMatrixIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open LevelReduction

lemma detIdentityLtSum (m l : ℕ) : Nonempty (zMod m × zMod l ≃+ zMod (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData}

private lemma frameEqFrameFrame (j : ℕ) : (P.frameInProof k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.logCondition_3 else if j < P.frameFrame k then P.logCondition_2 else P.h := rfl
private lemma oneBound_395 : 1 ≤ P.i₁ k := by unfold PowBoundAddBoundLamSqLeData.i₁; omega
private lemma frameFrameBound : P.i₁ k ≤ P.frameFrame k := by unfold PowBoundAddBoundLamSqLeData.frameFrame; omega

lemma frameFlat_2 (h : IdealIndRenameBindData k k4 P) : (P.frameInProof k).Flat 1 (1 + k.e * P.I₁) P.logCondition_3 :=
  ⟨le_rfl, by rw [frameEqFrameFrame, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [frameEqFrameFrame, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma frameFlat_3 (h : IdealIndRenameBindData k k4 P) : (P.frameInProof k).Flat (P.i₁ k) (P.frameFrame k) P.logCondition_2 := by
  have := oneBound_395 (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [frameEqFrameFrame, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [frameEqFrameFrame, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [frameEqFrameFrame, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma frameFlat_4 (r) : (P.frameInProof k).Flat (P.frameFrame k + 1) r P.h := by
  have := oneBound_395 (k := k) (P := P); have := frameFrameBound (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [frameEqFrameFrame, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma AddBoxData.leRflZeroAdd (p : AddBoxData) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma AddBoxData.zeroAddInProof (p : AddBoxData) : AddBoxData.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma AddBoxData.addIdentity_653 (p : AddBoxData) : (⟨0, 0, 0, 0, 0⟩ + p : AddBoxData).epImpl = p.epImpl := zero_add _

lemma boxFrame (h : IdealIndRenameBindData k k4 P) (X : ValFrameCondition_3 k4.x k4.C k4.C₂) (Y : ValFrameCondition k4.e' k4.x k4.C k4.C₃) (hK : 0 < k4.K) {φ}
    (hφ : ValCondition_2 (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.TwoNegCondition * card (P.lst k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10)))) (h2 : card J₂ ≤ P.W₀ + P.submoduleInProof_29)
    (h3 : card Kv ≤ P.lamSubmodule k) (i) (hi : P.frameFrame k + 1 ≤ i) (hr : i + (P.powBoundCastInjective k k4).epImpl ≤ P.r k k4) :
    @Box _ _ (P.VsImpl k k4 φ) (P.frameInProof k) P.h i (P.powBoundCastInjective k k4) _ (both
      (submoduleInProof_93 (T := P.T) (J := J₁) (submoduleSubmonoidEnd := Fin P.T ⊕ Fin P.T) (Kv := zMod (P.l + 1)))
      (both (submoduleInProof_93 (J := J₂) (submoduleSubmonoidEnd := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (submoduleInProof_148 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kkImpl))) (submoduleSubmonoidEnd := Fin (P.kkImpl - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.VsImpl k k4 φ
  have env : FrameFlatCondition (P.VsImpl k k4 φ) (P.frameInProof k) k4.x k4.C P.T P.h (P.frameFrame k + 1) (P.r k k4) P.v₀ k4.K P.n :=
    ⟨frameFlat_4 _, h.powBoundInProof_8, h.powerSeries, h.valuePos_6, h.powBoundAddBoundLe, hK, P.C₀, P.C₀', k4.β, φ, hφ,
      fun j h1 h2 => (Val.valInProof_8 h1 h2).mono Val.inlCastAddEmb, h.mulLePow_7, h.powBoundInProof_43, h.powBoundInProof_63, h.addBound_49⟩
  have e0 : (P.submoduleInProof_41 k4 (2 ^ (P.l + 1))).epImpl = 3 * P.subringInProof := rfl
  have e1 : (P.submoduleInProof_41 k4 (P.lamSubmodule k)).epImpl = 3 * P.subringInProof := rfl
  have e4 : (P.cbImpl k4).epImpl = P.lam := rfl
  have e2 : (P.submoduleInProof_41 k4 (P.lamSubmodule k) + P.cbImpl k4).epImpl = 3 * P.subringInProof + P.lam := rfl
  have e3Impl : (P.powBoundCastInjective k k4).epImpl = 3 * P.subringInProof + (3 * P.subringInProof + P.lam) := rfl
  have hF := frameFlat_4 (k := k) (P := P) (P.r k k4)
  have B1Impl := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.subringInProof hi (by omega) rfl h.powBoundInProof_88 h.cardBound_24 h.powBoundInProof_93 h.mulBoundInProof_31
    h.mulLePow_18 J₁ (Fin P.T ⊕ Fin P.T) (zMod (P.l + 1)) h1 (by simp) (by simp)
  have B2Impl := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.subringInProof + 0)) (P.W₀ + P.submoduleInProof_29) (P.T + P.T) (P.lamSubmodule k) P.v P.subringInProof (by omega)
    (by omega) rfl h.powLeLamSubmodule h.submoduleBound_12 h.lamSubmoduleBound h.mulBoundInProof_31 h.mulLePow_18 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have MatrixDetCondition := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.subringInProof + 0) + (3 * P.subringInProof + 0)) P.W₃ P.kkImpl P.kt P.z P.lam P.v (by omega)
    (by omega) h.logLamLe_2 h.powBoundInProof_106 h.logLamLe h.logLeLam h.logBound_56 h.powBoundInProof_111 h.powBoundInProof_103 h.mulBoundInProof_30 h.lamLePow (Fin P.W₃) (Fin (2 ^ (2 * P.kkImpl)))
    (Fin (P.kkImpl - 2)) (Fin 2) (by simp) (by simp) (by have := h.topSetoidLe; simp; omega)
  have nonnegativeStarIdentity : ∀ {J submoduleSubmonoidEnd Kv : Type} (x : zMod P.T → J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F), SignTypeExactsCondition (submoduleInProof_93 x) := fun _ => SignTypeExactsCondition.adjoinEqTop _
  have intermediateFieldSubmatrix : ∀ x, SignTypeExactsCondition (submoduleInProof_148 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kkImpl))) (submoduleSubmonoidEnd := Fin (P.kkImpl - 2))
    (Kv := Fin 2) x) := fun _ => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _
  exact Box.both B1Impl (Box.both B2Impl MatrixDetCondition nonnegativeStarIdentity intermediateFieldSubmatrix (hF.intermediateFieldGt (by omega) (by omega) (by omega))) nonnegativeStarIdentity
    (fun x => (nonnegativeStarIdentity _).mul (intermediateFieldSubmatrix _)) (hF.intermediateFieldGt hi (by omega) (by omega))

lemma framePre (h : IdealIndRenameBindData k k4 P) (L : GenElimCondition k.a k.e k.K k.n₀) (X : ValFrameCondition_3 k4.x k4.C k4.C₂) (Y : ValFrameCondition k4.e' k4.x k4.C k4.C₃)
    (hK : 0 < k4.K) {φ} (hφ : ValCondition_2 (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {V₁ : Val} {E : (P.lstLst k → F) → submoduleInProof_3}
    (v1 : V₁.SubringLamCondition P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.matrixInProof_55 ≤ 2 * (k.e * P.I₁))
    (hE : @submoduleInProof_14 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @MidSubmonoidEndCondition (P.VsImpl k k4 φ) (P.frameInProof k) (P.matrixLst k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.frameFrame k + 1) (P.r k k4) (P.p k k4) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have boundedDegree_140 : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.frameFrame k := by simp only [PowBoundAddBoundLamSqLeData.frameFrame, PowBoundAddBoundLamSqLeData.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := detIdentityLtSum P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, hE0, hAddBound_21, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.Ci P.logCondition_4 P.subringInProof_24
    (k.a * P.I₂ + 1) P.γ₂ P.hAddIdentity (v1.mono le_rfl le_rfl (by omega)) h.i1Impl (by rw [v2]; exact h.i2Impl) h.i3Impl h.i4Impl h.powBoundInProof_12
    h.powDivisibility h.mulLePow_6 h.addBound_23 h.oneBound_24 h.powBoundInProof_48 le_rfl (by
      rw [cardIdentity_33, v2]; have := h.powStrictBound_4; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.lstLst k)
    ⟨P.frameInProof k, P.logCondition_2, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.linearIndependentInProof h.oneBound_20 h.cardBound_23
    (by rw [v2]; rfl) (by rw [v2]; exact h.powBoundInProof_110) h.powBoundInProof_102 h.D1 rfl
    ((frameFlat_3 h).intermediateFieldGt (by simp only [PowBoundAddBoundLamSqLeData.i₁]; omega) (by omega) (by omega)) h.powBoundInProof_98 h.smallInProof h.cardLePow_8 h.powBoundInProof_119
    (fun x => ∏ g, E (x g)) (@MonoSubmoduleLocArgData.loc V₁ (@matrixInProof_12 V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' hE0 hAddBound_21 hS'
  let e : zMod (P.T₂ + P.l₂) × P.lstLst k ≃ (P.lstLst k × zMod P.T₂) × zMod P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (zMod (P.T₂ + P.l₂) × P.lstLst k) = P.cardSubmodule k := by simp [PowBoundAddBoundLamSqLeData.cardSubmodule]
  have hN := linearIndependentGt_4 (Λ := P.Λ) e (f := fun x : zMod (P.T₂ + P.l₂) × P.lstLst k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.linearIndependentLePow b) h.powStrictBound_6 h.powBoundInProof_109
  let _ : Val := P.VsImpl k k4 φ
  have hR := submoduleFrame_7 (T := P.T) (submoduleInProof_29 := P.submoduleInProof_29) (x := P.x₂) (Q := Fin P.W₀) hN hE0 h.powerSeries (by simp) h.mulLeSubmodule
    (by simpa using h.submoduleBound_16) h.powBoundInProof_129 (by simpa [PowBoundAddBoundLamSqLeData.linearIndependentCond] using h.mulLePow_23)
  have hR2Impl := hR.mono (c' := P.c + (P.mvPolynomialInProof_9 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.mvPolynomialBound_8; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact AddBoxData.leRflZeroAdd _)
  have hJImpl : card (Fin P.W₀ × Fin (P.linearIndependentInProof false) ⊕ Fin P.submoduleInProof_29 × Fin (P.linearIndependentInProof true)) = P.submoduleMvPolynomial := by simp [PowBoundAddBoundLamSqLeData.submoduleMvPolynomial, PowBoundAddBoundLamSqLeData.linearIndependentInProof]
  have hs : (P.frameInProof k).s = P.s := rfl
  have hcmImpl : (P.p₂ k).cm = 0 := rfl
  have hL3 := submoduleFrame_4 (V := P.VsImpl k k4 φ) (frameInProof := P.frameInProof k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.mvPolynomialInProof_9 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.logCondition_2) (D₁ := P.D₁) (m := P.linearIndependentCond_2 k) (d := P.d) (k := P.kkImpl) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.linearIndependentInProof false) ⊕ Fin P.submoduleInProof_29 × Fin (P.linearIndependentInProof true)) (E := E')
    hAddBound_21 h.D0Impl h.d1 h.d2 (fun j' hj' => (Val.valInProof_8 (Nat.zero_le _) (by omega)).mono Val.inrNatAddEmb)
    (by
      show card (P.lst_2 k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.kkImpl
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.frameFrame k + 1 by omega)
      omega)
    (by rw [hJImpl]; exact h.mulLePow) ((frameFlat_3 h).intermediateFieldGt (by simp only [PowBoundAddBoundLamSqLeData.i₁]; omega) (by omega) (by omega))
    (by have := h.valuationIdentity_8; rw [hJImpl, hs, hcmImpl]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have hMonoIdentity_60 := (hL3.mono le_rfl rfl (q := P.p₃) (by rw [hJImpl]; exact AddBoxData.leRflZeroAdd _)).both
    (k := submoduleInProof_93 (T := P.T) (J := Fin P.W₀ ⊕ Fin P.submoduleInProof_29) (submoduleSubmonoidEnd := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.linearIndependentCond k) ⊕ (zMod (P.T₂ + P.l₂) × P.lstLst k))) (fun _ => SignTypeExactsCondition.adjoinEqTop _)
  have hinImpl := ((submoduleInProof_22.subringLinearMap (submoduleInProof_249 (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (hR2Impl.trans hMonoIdentity_60)).mono
    le_rfl (AddBoxData.addIdentity_653 _) (AddBoxData.zeroAddInProof _)
  have hP : submoduleInProof_22 (P.frameInProof k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (submoduleInProof_22.subringLinearMap (cardSubmodule_3 (P.matrixLst k ε ψ cn) (submoduleInProof_98 E))).trans (hinImpl.both (k := submoduleInProof_93) (fun _ => SignTypeExactsCondition.adjoinEqTop _))
  have hpe : (P.pre k).epImpl = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.matrixLst k ε ψ cn).ValuationSubringValuationCondition ≤ card P.TwoNegCondition * card (P.lst k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10))) := by simp
  have c3Impl : card (Fin (P.linearIndependentCond k) ⊕ (zMod (P.T₂ + P.l₂) × P.lstLst k)) ≤ P.lamSubmodule k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := frameInProof_50 (h := P.h) (r := P.r k k4) (i₂ := P.frameFrame k + 1) (q := P.powBoundCastInjective k k4) hP
    (fun _ => (SignTypeExactsCondition.adjoinEqTop _).mul ((SignTypeExactsCondition.adjoinEqTop _).mul (SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _)))
    (by rw [hpe]; omega) (fun i hi hr => boxFrame h X Y hK hφ c1 (by simp) c3Impl i hi hr)
  rw [hpe] at key
  exact key

end
end ArithmeticProofFramework.DyadicCycleBound
