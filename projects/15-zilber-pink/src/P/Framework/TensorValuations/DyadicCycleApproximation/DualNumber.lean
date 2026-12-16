module
public import P.Framework.TensorValuations.DyadicCycleApproximation.FramePre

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

theorem dualNumber_3 (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) : False := by
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := existsLogCard h₁ h₂
  obtain ⟨cp, hAevalEqPow⟩ := existsLogInjective_2
  obtain ⟨e', heImpl, hP⟩ := existsMatrixIdentity ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, hRestrict_50, hxC, hW⟩ := restrictImpl_2 e'
  have h8Impl : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) heImpl).trans hcx
  obtain ⟨C', hT⟩ := maximalIdealIdentity hc h8Impl hRestrict_50 hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := existsC (hc.trans ((Nat.le_self_pow (by norm_num) c).trans h8Impl)) hT
  obtain ⟨C₃, hY⟩ := totalDegreeEqZero (by omega) hc hcx hRestrict_50 hxC hc₂ hW hT
  obtain ⟨instValuationSubringMax, β, subalgebraInProof_37, hKq, hq⟩ := impIntermediateField h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, instValuationSubringMax, β, subalgebraInProof_37⟩ rfl hKq
  set k : FrameElimCondition := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.x2Impl h.powBoundInProof_2
  obtain ⟨ε⟩ := detIdentityLtSum P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := hAevalEqPow P.T (P.H + 1) P.π P.q P.b P.ratFuncSubmodule h.l1 (Nat.succ_pos _) h.addLePow_2 h.powerSeriesCardLe h.l2Impl
    (le_trans (by omega) h.expLeNorm) h.logLeMul h.addBound_3
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.SubmoduleMatrixCondition × Bool ⊕ Fin P.matrixInProof_10 ↪ zMod P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.expLeNorm)
  have h0 : card (@Val.matrixInProof_55 Val.aevalEqZero_2) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@MatrixOverCondition Val.aevalEqZero_2) = 6561 := by rw [@cardIdentity_33 Val.aevalEqZero_2, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, hPCImpl, hS⟩ := L Val.aevalEqZero_2 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.MatrixSubmoduleMvPolynomialCondition P.no
    (k.a * P.I₁ + 1) P.γ₁ P.mvPolynomialInProof_119 nofun h.oneMemPow h.powBoundInProof h.oneBound h.mulBoundInProof_4 h.powBoundInProof_18 h.powDivisibility_2 h.mulLePow_13 h.addBound_44 h.oneBound_53 h.powBoundInProof_69 le_rfl
    (by rw [hfac]; exact h.addLtMvPolynomial)
  have hPl : card (P.matrixLst k ε ψ cn).valuationSubringInProof = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixInProof_10) := by simp
  refine midCells (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.addBound_49)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(unfoldFinsuppLe h.D0Impl h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => framePre h L hX hY hKq hφ v1 v2 (by simpa [h0] using v3)
      (hPCImpl P.q₁ h.powBoundInProof_122 (by rw [hfac]; exact h.mvPolynomialBound_5) h.addBound_84 h.addBound_77) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have hspImpl := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.matrixLst k ε ψ cn).valuationSubringInProof ⟨P.frameInProof k, P.logCondition_3, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.TwoNegCondition))) h.y1Impl
      (hPl ▸ h.matrixBound_31) rfl h.powBoundInProof_152 h.powBoundInProof_147 h.D1 rfl (frameFlat_2 h) h.powBoundInProof_130 h.smallInProof_2 (by rw [hPl]; exact h.matrixLeCard_3)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact frameLeCoreCondition hspImpl le_rfl (by simp) h.b1Impl h.b2Impl (Nat.two_pow_pos _) h.b3Impl h.addLePow_2 h.powerSeries h.powerSeriesCardLe h.b4Impl h.pointSubmoduleLePow

end
end ArithmeticProofFramework.DyadicCycleBound
