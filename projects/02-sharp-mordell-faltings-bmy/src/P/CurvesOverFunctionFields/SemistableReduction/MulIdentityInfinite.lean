import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem sumEqRange {L F J : Type} [Field L] [Infinite L] (I : Set F) (e : J → F → L) (T : Finset J)
    (hI : I.Nonempty) (comb : ∀ s ∈ I, ∀ s' ∈ I, ∀ l : L, ∃ u ∈ I, ∀ j ∈ T, e j u = e j s + l * e j s')
    (h : ∀ j ∈ T, ∃ s ∈ I, e j s ≠ 0) : ∃ s ∈ I, ∀ j ∈ T, e j s ≠ 0 := by
  suffices ∀ U ⊆ T, ∃ s ∈ I, ∀ j ∈ U, e j s ≠ 0 from this T subset_rfl
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ => hI.imp fun s hs => ⟨hs, by simp⟩
  | insert i U _ ih =>
    intro hU
    obtain ⟨s, hs, h1⟩ := ih ((Finset.subset_insert _ _).trans hU)
    obtain ⟨s', hs', h2⟩ := h i (hU (Finset.mem_insert_self _ _))
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (T.image fun j => -e j s / e j s')
    obtain ⟨u, hu, h3⟩ := comb s hs s' hs' l
    refine ⟨u, hu, fun j hj h0 => ?_⟩
    rw [h3 j (hU hj)] at h0
    by_cases h4 : e j s' = 0
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h2 h4
      · exact h1 j hj (by simpa [h4] using h0)
    · exact hl (Finset.mem_image.2 ⟨j, hU hj, by field_simp; linear_combination -h0⟩)

theorem mulIdentityInfinite : ValuationConditionCondition_2 := by
  intro hC hP hG hK pderivInProof_11 hF hR L Ω F _ _ _ _ _ _ b S V hb hV f φ hf hφ hc
  have ch := pderivInProof_11 L Ω F b S V hb hV f hf
  have mulIdentity_5 := hP L Ω b hb
  have := hb.infiniteInProof
  obtain ⟨R, hR'⟩ := ch.ring
  have cm : ∀ l : L, coeffEqSupport Ω l ∈ V.A Ω f := fun l => ch.const _ (hb.logBound_5 l)
  have twoInProof_2 : ∀ l : L, φ (coeffEqSupport Ω l) = l := fun l => hc _ l (by simp)
  have ce : ∀ β (l : L), V.ev β (coeffEqSupport Ω l) = l := fun β l => ch.constEqC β _ l (by simp)
  have mul : ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, a * a' ∈ V.A Ω f :=
    fun a h a' h' => hR'.le (R.mul_mem (hR'.ge h) (hR'.ge h'))
  have add : ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, a + a' ∈ V.A Ω f :=
    fun a h a' h' => hR'.le (R.add_mem (hR'.ge h) (hR'.ge h'))
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨s, ⟨hs, s0⟩, h1⟩ := sumEqRange {s | s ∈ V.A Ω f ∧ φ s = 0} V.ev (ch.fibre (φ f)).1.toFinset
    ⟨_, cm 0, twoInProof_2 0⟩ (fun s hs s' hs' l => ⟨s + coeffEqSupport Ω l * s', ⟨add _ hs.1 _ (mul _ (cm l) _ hs'.1), by
      rw [(hφ _ hs.1 _ (mul _ (cm l) _ hs'.1)).1, (hφ _ (cm l) _ hs'.1).2, hs.2, hs'.2, mul_zero, add_zero]⟩,
      fun β hβ => by
        have hβ := ((ch.fibre _).1.mem_toFinset.1 hβ).1
        rw [ch.addIdentity_16 β hβ _ hs.1 _ (mul _ (cm l) _ hs'.1), ch.searchProcedureMvPolynomial β hβ _ (cm l) _ hs'.1, ce]⟩) fun β hβ => by
      have hβ := ((ch.fibre _).1.mem_toFinset.1 hβ).1
      obtain ⟨a, ha, h⟩ := hNeInProof β hβ
      refine ⟨a + coeffEqSupport Ω (-φ a), ⟨add _ ha _ (cm _), by rw [(hφ _ ha _ (cm _)).1, twoInProof_2, add_neg_cancel]⟩, ?_⟩
      rw [ch.addIdentity_16 β hβ _ ha _ (cm _), ce]
      exact sub_ne_zero.2 h ∘ fun h => by rwa [sub_eq_add_neg]
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at h1
  have u1 : ∀ i, V.v i s = 1 := fun i => by
    obtain ⟨P, hP⟩ := (ch.fibre (φ f)).2 i
    exact (addDistinct hC hV ⟨hs.2 i, ch.reg s hs _ hP.1⟩ fun h => h1 _ hP ((aevalIff_9 hC).1 h).2.2).2.1
  have isUnitEqMul : s ≠ 0 := fun h => by simpa [h] using u1 S.pos.some
  have h2 := hF L Ω F b S V hb hV f s (φ f) hf u1
  rw [sumIdentity_37 (α := S.endInProof) _ _ ∅ fun β hβ h => absurd ((β.2.valuationIdentityIff_2 hC
    ((hV.redIff (u1 _).le).1 (u1 _)) (ch.reg s hs β hβ.1)).1 (h1 β hβ)) h, Finset.filter_empty,
    Finset.sum_empty] at h2
  obtain ⟨p, p1, p2, p3Impl⟩ := ch.clear s⁻¹
  obtain ⟨p', hp⟩ := mulIdentity_5.red p p1.le
  have p0 : p' ≠ 0 := fun h => ((mulIdentity_5.size p p' hp).2.1 h).ne p1
  have h3 := hR L Ω b hb p p' (φ f) hp p0
  rw [sumIdentity_37 _ _ ∅ fun c h4 h5 => by
    obtain ⟨x, hx, rfl, h6Impl⟩ := p3Impl c (by_contra fun h => h5 (by simp [rootMultiplicity_eq_zero h]))
    have := valuationIdentityBound hC (fun x => x.oneLeFinrank 0 f ∧ b (x.val f - algebraMap L Ω (φ f)) < 1) isUnitEqMul
      (fun y hy => hs.1 y hy.1) ⟨hx, h4⟩
    have := (x.valuationIdentityIff isUnitEqMul).1 ((notInvNeZeroOrderIdentity hC x isUnitEqMul).1 h6Impl)
    omega, Finset.filter_empty, Finset.sum_empty] at h3
  have h4 : p'.eval (φ f) ≠ 0 := fun h => ((rootMultiplicity_pos p0).2 h).ne (by exact_mod_cast h3)
  have finrankEqSubmodule : ∀ n : ℕ, f ^ n ∈ V.A Ω f ∧ φ (f ^ n) = φ f ^ n := fun n => by
    induction n with
    | zero => simpa [coeffEqSupport] using And.intro (cm 1) (twoInProof_2 1)
    | succ n ih =>
      exact ⟨pow_succ f n ▸ mul _ ih.1 _ ch.self, by rw [pow_succ, (hφ _ ih.1 _ ch.self).2, ih.2, pow_succ]⟩
  have smImpl : ∀ n : ℕ, ∑ k ∈ Finset.range n, p.coeff k • f ^ k ∈ V.A Ω f ∧
      φ (∑ k ∈ Finset.range n, p.coeff k • f ^ k) = ∑ k ∈ Finset.range n, p'.coeff k * φ f ^ k := fun n => by
    induction n with
    | zero => simpa [coeffEqSupport] using And.intro (cm 0) (twoInProof_2 0)
    | succ n ih =>
      have h5 := ch.const _ (hb.eRealLeDeg (hp n))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Algebra.smul_def]
      exact ⟨add _ ih.1 _ (mul _ h5 _ (finrankEqSubmodule n).1), by
        rw [(hφ _ ih.1 _ (mul _ h5 _ (finrankEqSubmodule n).1)).1, ih.2, (hφ _ h5 _ (finrankEqSubmodule n).1).2, (finrankEqSubmodule n).2, hc _ _ (hp n)]⟩
  have h5 := (hφ _ ⟨p2, fun i => by simp [u1, (hG L Ω F b hb _ f (ch.algebraicIndependentIdentity i)).1, p1]⟩ s hs).2
  rw [inv_mul_cancel_right₀ isUnitEqMul, s0, mul_zero,
    aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)), (smImpl _).2,
    ← eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree))] at h5
  exact h4 h5

end Arithmetic.FunctionFieldCurves.NodalReduction
