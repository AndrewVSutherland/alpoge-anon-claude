import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem fullUpdate : ArithmeticCondition_225 := by
  intro hC hK pderivInProof_11 hO L Ω F _ _ _ _ _ _ b S V hb hV f β y hn hβ hy
  have k := hK L Ω F b S V hb hV
  have ch := pderivInProof_11 L Ω F b S V hb hV f hn.full
  have gEqInl := (hO L Ω F b S V hb hV f hn).2.1
  let Y : ∀ i, S.K i := Function.update (fun i => algebraMap L _ (β.2.val y)) β.1 y
  have hMap_4 : Y β.1 = y := Function.update_self ..
  have hMap_6 : ∀ i, i ≠ β.1 → Y i = algebraMap L _ (β.2.val y) := fun i h => Function.update_of_ne h ..
  have charpolyCarrier_2 : ∀ γ : S.endInProof, γ = β ∨ γ = S.topInProof β → γ.2.oneLeFinrank 0 (Y γ.1) ∧ γ.2.val (Y γ.1) = β.2.val y := by
    have h0 : β.2.oneLeFinrank 0 (Y β.1) ∧ β.2.val (Y β.1) = β.2.val y := by rw [hMap_4]; exact ⟨hy, rfl⟩
    rintro γ (rfl | rfl)
    · exact h0
    · by_cases h : S.topInProof β = β
      · rw [h]; exact h0
      · rw [hMap_6 _ (S.other β h)]
        exact ⟨PlaceImpl.algebraMapInProof_4 _ hC.ratFunc _, PlaceImpl.algebraMapEqC _ hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 _⟩
  let χ : S.endInProof → L := fun γ => if γ = β ∨ γ = S.topInProof β then 1 else 0
  have : ∀ i, ∃ q : S.K i, (i ≠ β.1 → i ≠ (S.topInProof β).1 → q = 0) ∧ ∀ P, V.CoeffEvalCondition f ⟨i, P⟩ → P.oneLeFinrank 0 q ∧ P.oneLeFinrank 0 (Y i * q) ∧
      (⟨i, P⟩ ∈ insert β S.rangeBound → P.val q = χ ⟨i, P⟩ ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩) := fun i => by
    by_cases hi : i ≠ β.1 ∧ i ≠ (S.topInProof β).1
    · have v0 : ∀ P : PlaceImpl L (S.K i), P.val 0 = 0 := fun P => (P.iffAlgebraMap hC (Or.inl rfl)).2 (Or.inl rfl)
      refine ⟨0, fun _ _ => rfl, fun P _ => ⟨Or.inl rfl, Or.inl (mul_zero _), fun _ => ?_⟩⟩
      have : χ ⟨i, P⟩ = 0 := if_neg fun h => h.elim (fun h => hi.1 (congrArg Sigma.fst h)) fun h =>
        hi.2 (congrArg Sigma.fst h)
      simp [this, v0]
    obtain ⟨Q, hQ⟩ := existsFinsuppSingle hC ((k.algebraicIndependentIdentity i f).1 (ch.algebraicIndependentIdentity i)).2
    have fin : {P : PlaceImpl L (S.K i) | V.CoeffEvalCondition f ⟨i, P⟩ ∧ (⟨i, P⟩ ∈ insert β S.rangeBound ∨ ¬P.oneLeFinrank 0 (Y i))}.Finite := by
      refine (((insert β S.rangeBound).finite_toSet.preimage
        (sigma_mk_injective (β := fun i => PlaceImpl L (S.K i)) (i := i)).injOn).union
        (t := {P : PlaceImpl L (S.K i) | ¬P.oneLeFinrank 0 (Y i)}) ?_).subset fun P h => h.2.imp Finset.mem_coe.2 id
      by_cases h0 : Y i = 0
      · simp [h0, PlaceImpl.oneLeFinrank]
      · exact (hC.ratFunc_4 _ _ _ h0).subset fun x h h1 => h (Or.inr h1.ge)
    obtain ⟨q, q1Impl, q2Impl⟩ := hC.placeCondition_3 L (S.K i) fin.toFinset Q (fun P => algebraMap L _ (χ ⟨i, P⟩))
      (fun P => 1 + |P.valuationIdentity (Y i)|) fun hh => hQ (fin.mem_toFinset.1 hh).1
    refine ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ hi, fun P hP => ?_⟩
    by_cases hT : P ∈ fin.toFinset
    · have h1 := (algebraMapIff_3 hC P _ _).1 (P.leTransInProof (le_add_of_nonneg_right (abs_nonneg _)) (q1Impl P hT))
      suffices P.oneLeFinrank 0 (Y i * q) ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩ from ⟨h1.1, this.1, fun _ => ⟨h1.2, this.2⟩⟩
      by_cases h : (⟨i, P⟩ : S.endInProof) = β ∨ ⟨i, P⟩ = S.topInProof β
      · have h2 := charpolyCarrier_2 _ h
        exact ⟨by simpa using P.algebraMapInProof_3 hC.unfoldVAdd h2.1 h1.1, by
          rw [P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h2.1 h1.1, h1.2, ← h2.2]⟩
      · have h2 := P.algebraMapInProof_3 hC.unfoldVAdd (Or.inr (le_refl (P.valuationIdentity (Y i)))) (q1Impl P hT)
        rw [← algebraMapIff_3 hC]
        simp only [χ, if_neg h, map_zero, sub_zero, mul_zero] at h2 ⊢
        exact P.leTransInProof (by have := neg_abs_le (P.valuationIdentity (Y i)); omega) h2
    · have h1 := q2Impl P hT (by rintro rfl; exact hQ hP)
      have h2 := not_or.1 fun h => hT (fin.mem_toFinset.2 ⟨hP, h⟩)
      exact ⟨h1, by simpa using P.algebraMapInProof_3 hC.unfoldVAdd (not_not.1 h2.2) h1, fun h => absurd h h2.1⟩
  choose q q0 hq using this
  have sym : ∀ γ, χ γ = χ (S.topInProof γ) := fun γ => by
    refine if_congr (or_comm.trans (or_congr ?_ S.injectiveTop.eq_iff.symm)) rfl rfl
    exact ⟨fun h => by rw [h]; exact S.hTopIdentity β, fun h => by rw [← h]; exact (S.hTopIdentity γ).symm⟩
  have nd := fun γ (hγ : γ ∈ S.rangeBound) => (hq γ.1 γ.2 (hn.glue γ hγ).1).2.2 (Finset.mem_insert_of_mem hγ)
  obtain ⟨s, hs, e1⟩ := gEqInl q (fun γ hγ => (hq _ _ hγ).1) fun γ hγ => by
    rw [(nd γ hγ).1, (nd _ (S.topMemRangeBound.2 hγ)).1]; exact sym γ
  obtain ⟨a, ha, e2⟩ := gEqInl (fun i => Y i * q i) (fun γ hγ => (hq _ _ hγ).2.1) fun γ hγ => by
    rw [(nd γ hγ).2, (nd _ (S.topMemRangeBound.2 hγ)).2]; exact congrArg _ (sym γ)
  refine ⟨s, hs, a, ha, ?_, fun i h1 h2 => (hV.polynomialIdentityEqZero _ _ (hs.2 i)).1 (by rw [e1, q0 i h1 h2]), by rw [e1, e2, hMap_4],
    fun h => by rw [e1, e2, hMap_6 _ (S.other β (S.rangeBoundIffOnePoint.1 h)), Algebra.smul_def]⟩
  unfold ValuationRedRedData.ev
  rw [e1, ((hq β.1 β.2 hβ).2.2 (Finset.mem_insert_self _ _)).1]
  exact if_pos (Or.inl rfl)

end Arithmetic.FunctionFieldCurves.NodalReduction
