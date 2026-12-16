import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem hfCh : ArithmeticConditionCondition_15 := by
  intro hC hG hK pderivInProof_11 L Ω F _ _ _ _ _ _ b S V hb hV f hf g hg
  have k := hK L Ω F b S V hb hV
  have ch := pderivInProof_11 L Ω F b S V hb hV f hf
  have hf' : GroundBasisCondition b V.v f⁻¹ := fun w => by
    rw [← hf w]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := pderivInProof_11 L Ω F b S V hb hV _ hf'
  have pairIdentity : f ≠ 0 := by simpa using ch.tNeAlgebraMap 0
  have u1 : ∀ i, V.v i f = 1 := fun i => ((hG L Ω F b hb _ _).2 (ch.algebraicIndependentIdentity i)).1
  obtain ⟨n, hn⟩ := existsPlace_2 hC (inv_ne_zero pairIdentity) (a := g) (by simpa using hg.1)
  obtain ⟨R, hR⟩ := ch.ring
  obtain ⟨R', hR'⟩ := ch'.ring
  refine ⟨n + 1, fun ν => ?_⟩
  have g1 : coeffEqSupport Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge (ch.const _ (hb.logBound_5 ν))) (hR.ge hg))
  have g2 : coeffEqSupport Ω ν * g * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
    rw [mul_assoc]
    exact hR'.le (R'.mul_mem (hR'.ge (ch'.const _ (hb.logBound_5 ν))) (hR'.ge ⟨hn, fun i => by simpa [u1] using hg.2 i⟩))
  generalize coeffEqSupport Ω ν * g = h at g1 g2
  have s1 : f ^ (n + 1) + h ∈ V.A Ω f := hR.le (R.add_mem (R.pow_mem (hR.ge ch.self) _) (hR.ge g1))
  have coeffIffRange : ∀ β, V.CoeffEvalCondition (f ^ (n + 1) + h) β ↔ V.CoeffEvalCondition f β := fun β => by
    have h2 := ch'.reg _ g2 β
    unfold ValuationRedRedData.CoeffEvalCondition at h2 ⊢
    rw [hV.polynomialIdentityIdentity _ _ _ (g1.2 _) (by simp [u1]), hV.redIdentity_4 (by simp [u1]), hV.redIdentity_2 (u1 _)] at h2
    rw [hV.polynomialIdentityIdentity_2 _ _ _ (by simp [u1]) (g1.2 _), hV.redIdentity_4 (u1 _).le]
    exact powIff_27 hC _ ((hV.redIff (u1 _).le).1 (u1 _)) n (ch.reg h g1 β) h2
  refine ⟨fun w => ⟨fun hw => (hf w).1 ?_, ?_⟩, fun x => powIff_27 hC x pairIdentity n (g1.1 x) (g2.1 x), coeffIffRange⟩
  · have he := fun c => (hw c).1
    have h1 := ((hG L Ω F b hb w _).1 he).1 hw
    have h2 : w f ≤ 1 := not_lt.1 fun h2 => by
      have h3 : w f⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h2).le
      have h4 : w ((f ^ (n + 1) + h) * f⁻¹ ^ n) ≤ 1 := by
        rw [map_mul, map_pow]; exact mul_le_one' h1.1 (pow_le_one₀ zero_le h3)
      refine h2.not_ge ?_
      convert w.map_sub_le h4 (ch'.val _ g2 w he h3).1 using 2
      rw [inv_pow]
      field_simp
      ring
    exact ((hG L Ω F b hb w _).1 he).2 ⟨h2, fun l hl => ((ch.val _ s1 w he h2).2 l hl).elim h1.2⟩
  · rintro ⟨i, rfl⟩
    refine (k.algebraicIndependentIdentity i _).2 ⟨s1.2 i, fun l hl => ?_⟩
    obtain ⟨P, hP⟩ := existsFinsuppSingle hC ((k.algebraicIndependentIdentity i f).1 (ch.algebraicIndependentIdentity i)).2
    exact hP ((coeffIffRange ⟨i, P⟩).1 (by unfold ValuationRedRedData.CoeffEvalCondition; rw [hl]; exact P.algebraMapInProof_4 hC.ratFunc l))

end Arithmetic.FunctionFieldCurves.NodalReduction
