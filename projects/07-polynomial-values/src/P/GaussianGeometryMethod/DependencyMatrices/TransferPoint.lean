import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

theorem lamSmul {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → submoduleInProof_16) (p m : ℝ) (hm : 0 ≤ m) : SubmoduleFinrankBoundCondition S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.lamInProof_3 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, RadialMetricAction.zero_smul'] at hζ
  have hr := ArithmeticGaussianGeometry.resIdentity P (0 : ℝ≥0) (0 : A.M.F)
  simp only [RadialMetricAction.zero_smul'] at hr
  simp [hζ, hr]

theorem transferPoint : HeightTransferDepConditionCondition_3 := by
  intro varArithmetic submoduleConditionFilter A d n K hN σ _ _
  have hL := submoduleConditionFilter K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, zModZeta, submoduleCondition_8, -, -, hTransfer, subAddCancel, -, -, -, -, -, -, hTransfer_2, -, -,
    hSubmoduleConditionIdentity_7, hSubmoduleConditionIdentity_2, -⟩ := varArithmetic.rep
  obtain ⟨-, -, -, -, -, -, -, -, hVarArithmeticCardBound, -⟩ := varArithmetic.cardBound
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hμ : 0 ≤ K.μ := hN.valueNonneg_10
  have unfoldCardLeCard : ∀ {Z : σ → submoduleInProof_16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      SubmoduleFinrankBoundCondition K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → SubmoduleFinrankBoundCondition K.S Z a y e' p' m' :=
    fun h he hp hm => submoduleCondition_8 K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, cardGt_2 := ?_, zero := ?_, ext := ?_, levelInProof := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, unfoldCardLeCard h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      hTransfer K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (zModZeta K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := subAddCancel K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.SubmoduleCondition y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have hScIdentity_5 : K.S.SubmoduleCondition y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact unfoldCardLeCard (hSubmoduleConditionIdentity_7 K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo hScIdentity_5) (by linarith [hN.oneBound_26]) le_rfl
      (by push_cast; linarith [hN.lamBinEntropy_2.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := hSubmoduleConditionIdentity_2 K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have inlInr : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact unfoldCardLeCard h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.cardGt_2 y h.1.1 hs, ?_⟩
    have h' := hSubmoduleConditionIdentity_2 K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, lamSmul K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, hTransfer_2 K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show SubmoduleFinrankBoundCondition K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := hVarArithmeticCardBound K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (zModZeta K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs

end Arithmetic.E.RuleSystemTransfer
