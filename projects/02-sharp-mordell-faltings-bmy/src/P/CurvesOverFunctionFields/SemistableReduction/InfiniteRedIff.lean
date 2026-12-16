import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem infiniteRedIff : CountConditionCondition := by
  intro hC hK pderivInProof_11 hF hS hZImpl depInProof_133 L Ω F _ _ _ _ _ _ b S V hb hV f β hf hβ a ha h1
  have ch := pderivInProof_11 L Ω F b S V hb hV f hf
  have := hb.infiniteInProof
  have tendstoGtAtTop := fun i => (hV.redIff (h1 i).le).1 (h1 i)
  have a0 : a ≠ 0 := fun h => by simpa [h] using h1 β.1
  have fin : {γ : S.endInProof | V.CoeffEvalCondition f γ ∧ V.ev γ a = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hC.ratFunc_4 L (S.K i) _ (tendstoGtAtTop i)).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h2, h3⟩
    exact Set.mem_iUnion.2 ⟨i, P, fun h => (P.valuationIdentityIff_2 hC (tendstoGtAtTop i) (ch.reg a ha _ h2)).2 h h3, rfl⟩
  obtain ⟨g, hg, sep⟩ := hS L Ω F b S V hb hV f (insert β fin.toFinset) hf fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    exacts [hβ, (fin.mem_toFinset.1 hγ).1]
  obtain ⟨n, hn⟩ := depInProof_133 L Ω F b S V hb hV f hf g hg
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset
    (fin.toFinset.image fun γ => (V.ev γ (f ^ n) - V.ev β (f ^ n)) / (V.ev β g - V.ev γ g))
  obtain ⟨hf', p1, p2⟩ := hn ν
  obtain ⟨R, hR⟩ := ch.ring
  have cm := ch.const _ (hb.logBound_5 ν)
  have m1 : f ^ n ∈ V.A Ω f := hR.le (R.pow_mem (hR.ge ch.self) n)
  have prodEqMul : coeffEqSupport Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge cm) (hR.ge hg))
  have existsCastSubmatrix : ∀ γ, V.CoeffEvalCondition f γ → V.ev γ a = 0 → V.ev γ (f ^ n + coeffEqSupport Ω ν * g) = V.ev β (f ^ n + coeffEqSupport Ω ν * g) →
      V.ArithmeticOrderCarrier Ω f β γ := fun γ h2 h3 h4 => by
    have hγ := fin.mem_toFinset.2 ⟨h2, h3⟩
    refine sep β (Finset.mem_insert_self _ _) γ (Finset.mem_insert_of_mem hγ) (by_contra fun h5 => hν ?_)
    rw [ch.addIdentity_16 _ h2 _ m1 _ prodEqMul, ch.addIdentity_16 _ hβ _ m1 _ prodEqMul, ch.searchProcedureMvPolynomial _ h2 _ cm _ hg, ch.searchProcedureMvPolynomial _ hβ _ cm _ hg,
      ch.constEqC γ _ ν (by simp), ch.constEqC β _ ν (by simp)] at h4
    exact Finset.mem_image.2 ⟨γ, hγ, by rw [div_eq_iff (sub_ne_zero.2 h5)]; linear_combination h4⟩
  have maxLeMaxRightMap : f ^ n + coeffEqSupport Ω ν * g ∈ V.A Ω f := hR.le (R.add_mem (hR.ge m1) (hR.ge prodEqMul))
  generalize f ^ n + coeffEqSupport Ω ν * g = f' at *
  have eA : V.A Ω f' = V.A Ω f := by simp only [ValuationRedRedData.A, p1]
  refine (sumIdentity_315 (fun x hx => ⟨fun h => ⟨(p1 x).2 h.2.1, h.2.2 f' maxLeMaxRightMap⟩, fun h => ?_⟩)
    fun _ _ _ => rfl).trans ((hF L Ω F b S V hb hV f' a (V.ev β f') hf' h1).trans (sumIdentity_315
      (fun γ hγ => ⟨fun h => ?_, fun h => ⟨(p2 γ).2 h.2.1, (h.2.2 f' maxLeMaxRightMap).symm⟩⟩) fun _ _ _ => rfl))
  · obtain ⟨γ, hγ⟩ := (hZImpl L Ω F b S V hb hV f' hf').1 x h.1 (hb.eRealLeDeg h.2)
    have c1 : V.submoduleResidueField b f γ x := ⟨(p2 γ).1 hγ.1, (p1 x).1 h.1, eA ▸ hγ.2.2⟩
    have h2 : x.val a = 0 := by_contra fun h2 => (or_self_iff.1 hx) ((x.valuationIdentityIff_2 hC a0 (ha.1 x c1.2.1)).1 h2)
    exact (ch.closedIffMvPolynomial γ β x c1).2 (arithmeticInProof_67 (existsCastSubmatrix γ c1.1 (hb.xEqY_2 (c1.2.2 a ha) (by simp [h2]))
      (hb.xEqY_2 (c1.2.2 f' maxLeMaxRightMap) h.2)))
  · have h2 := (p2 γ).1 h.1
    exact existsCastSubmatrix γ h2 (by_contra fun h3 => (or_self_iff.1 hγ) ((γ.2.valuationIdentityIff_2 hC (tendstoGtAtTop _) (ch.reg a ha _ h2)).1 h3)) h.2

end Arithmetic.FunctionFieldCurves.NodalReduction
