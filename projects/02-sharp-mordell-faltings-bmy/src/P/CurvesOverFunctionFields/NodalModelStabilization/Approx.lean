import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem approx (hC : CardInjectiveSupportMonomialPrimes) {L : Type} [Field L] (S : FintFieldAlgRedData L) (Z : Finset S.endInProof) (h : ∀ β : S.endInProof, S.K β.1)
    (n : S.endInProof → ℤ) : ∃ y : ∀ i, S.K i, ∀ β ∈ Z, β.2.oneLeFinrank (n β) (y β.1 - h β) := by
  choose y hy using fun i => hC.placeCondition_5 L (S.K i) 
    (Z.preimage (fun P => (⟨i, P⟩ : S.endInProof)) fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    (fun P => h ⟨i, P⟩) fun P => n ⟨i, P⟩
  exact ⟨y, fun β hβ => hy β.1 β.2 (Finset.mem_preimage.mpr hβ)⟩

theorem cIdentity_16 (hC : CardInjectiveSupportMonomialPrimes) {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (P : PlaceImpl k K)
    {a : K} {c : k} (h : P.oneLeFinrank 1 (a - algebraMap k K c)) : P.oneLeFinrank 0 a ∧ P.val a = c :=
  ⟨by simpa using hC.addValuationWithTop _ _ P 0 _ _ (P.leTransInProof zero_le_one h) (P.algebraMapInProof_4 hC.ratFunc c),
    P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h⟩

theorem charZeroAlgebraRat : BirationalLiftConditionCondition := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β γ Z h1 h2
  have hC := G.aevalEqAlgebraMap
  let c : S.endInProof → L := fun δ => if δ = γ ∨ δ = S.topInProof γ then 1 else 0
  obtain ⟨y, hy⟩ := approx hC S (S.rangeBound ∪ (Z ∪ {β, γ})) (fun δ => algebraMap L _ (c δ)) fun _ => 1
  have hy' := fun δ h => cIdentity_16 hC _ (hy δ h)
  have grpOver : ∀ δ, M.grpOver (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
    rw [EtaleCoordinates.grpOver, inv_one, one_smul, hM.toValuationAlgebraMapInjRedData.redEqOne]
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) ∅ (Z ∪ {β, γ}) y
    (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩) (fun _ _ h => h.elim) (fun _ h => h.elim)
    (fun δ hδ => by
      rw [grpOver, grpOver, mul_one, mul_one, (hy' δ (Finset.mem_union_left _ hδ)).2,
        (hy' _ (Finset.mem_union_left _ (S.topMemRangeBound.mpr hδ))).2]
      refine ⟨(hy' δ (Finset.mem_union_left _ hδ)).1, if_congr ?_ rfl rfl⟩
      rw [S.injectiveTop.eq_iff, S.involutiveTop.eq_iff, or_comm, @eq_comm _ δ (S.topInProof γ)])
    fun δ _ h => (hy' δ (Finset.mem_union_right _ (h.resolve_left id))).1
  simp only [one_smul, mul_one] at a1 a2
  refine ⟨a, fun i => (a1 i).1, fun δ h => ⟨?_, (a1 _).1, (a1 _).1⟩, ?_, ?_⟩
  · by_cases hδ : δ ∈ S.rangeBound
    · exact a2 δ hδ
    · exact a3 δ hδ (.inr (by simpa [or_comm, or_assoc] using h.resolve_left hδ))
  · rw [(a1 _).2, (hy' β (by simp)).2]
    exact if_neg fun h => h.elim h1.symm fun h => h2 (by rw [h, S.hTopIdentity])
  · rw [(a1 _).2, (hy' γ (by simp)).2]
    exact if_pos (.inl rfl)

end Arithmetic.FunctionFieldCurves.SkelParTheory
