import P.FunctionFieldValuations.IntegralClosures.Den

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing IsMaxToLocalSubringMemOfIsMaxOfIsTheory

theorem basicClosure_4 (h : DeriveContractData) : ValuationSubringDetLogCondition_2 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, ci, -, -, -, -, cl, -⟩ := h.closure K L W hW f hf
  refine ⟨?_, submoduleEqZ_2, logHeightLeFinrank_4 hU, fun _ => detLogMembership, fun _ => xMemDetLog, fun m => ?_, fun m x hx => ?_,
    fun U' hU' => valuationStrictBound_7 hU hU', fun f' _ h' => ?_⟩
  · rintro φ (rfl | rfl) hφ x
    · exact (detLogIffSubring hφ).trans (exists_congr fun _ => and_assoc)
    · rw [← submoduleEqZ_2]
      exact (detLogIffSubring hφ).trans (exists_congr fun _ => and_assoc)
  · refine le_antisymm (logHeightLeFinrank_4 hU) fun x hx => (detLogIffSubring m.1).2 ?_
    exact (cl ⟨U, hU, f, m⟩ m x hx).imp fun _ => and_assoc.2
  · refine genEqAeval hU (logHeightLeFinrank_4 hU hx) fun valuationBound => ?_
    obtain ⟨V, rfl⟩ : ∃ V : OrderEmbOfFinCondition L W, V.V = U := ⟨⟨U, hU, x, valuationBound⟩, rfl⟩
    obtain ⟨_, -, mt, -⟩ := hV V
    obtain ⟨φ, hφ, e', e⟩ := comapEqValuation W V.V f
    have hMeasurableIdentity_2 : ¬ MatrixAlgCondition K V.V φ := by
      rcases e' with rfl | rfl
      · exact m
      · exact fun c => m (show V ∈ isReducedCompleteOrthogonal W f from ci ▸ c)
    obtain ⟨a, ha⟩ := not_not.1 (transcendentalIffRange.not.1 ((mt φ).not.1 hMeasurableIdentity_2))
    have alg : ∀ y ∈ subringInProof_23 W.toSubring φ, IsAlgebraic (ResidueField W) (V.polynomialIdentity y) := fun y hy => by
      by_contra c
      obtain ⟨P, hP⟩ := existsFinsuppSingle c
      obtain ⟨differentiableOnIdentity, hr⟩ := hb ⟨V, P⟩
      exact hP ((hr y).2.1.1 (subringLeToSubring differentiableOnIdentity ((hr φ).2.1.2 ⟨hφ, ha ▸ algebraMapLeOne P a⟩) hy)).2
    obtain ⟨s, hs, hs'⟩ := (detLogIffSubring hφ).1 (e _ ▸ hx)
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    refine (mt x).1 valuationBound ?_
    rw [← mul_div_cancel_left₀ x s0, V.redIdentity_3 (subringLeToSubring hU hφ hs') hs.2, div_eq_mul_inv]
    exact (alg _ hs').mul (alg _ hs.1).inv
  · have le : detLog W f' U ≤ detLog W f U := h'.elim (detLogBound hU) fun c => submoduleEqZ_2.ge.trans (detLogBound hU c)
    exact ⟨le, fun U' hU' e => (valuationStrictBound_7 hU hU').2 fun x hx => (valuationStrictBound_7 hU hU').1 e x (le hx)⟩

end Arithmetic.FunctionFieldValuations
