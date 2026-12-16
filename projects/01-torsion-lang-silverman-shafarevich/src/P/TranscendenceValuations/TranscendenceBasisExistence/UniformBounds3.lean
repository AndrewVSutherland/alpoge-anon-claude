import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.TranscendenceBasisExistence.MemFieldRangeUp
import P.TranscendenceValuations.TranscendenceBasisExistence.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace UniformBounds.TopInvMulMulSelfTheory
open Filter MvPolynomial Set IntermediateField GT UniformBounds.SubsetAdjoinRangeSubsetIffTheory

theorem uniformBounds_18 : UniformBounds.IsAlgClosedGeneralTypeCondition := by
  intro sub _ evalEqZero_3 ambientImpl_2 distIdentity_6 k K _ _ _ _ _ fg
  by_contra H
  obtain ⟨V, v, hV⟩ := ambientImpl_2 k K inferInstance fg
  obtain ⟨σ, _, ξ, top, le⟩ := rangeEqTop fg v
  obtain ⟨W, inj, subalgebraEqTop, submoduleInProof_24⟩ : ∃ W : ℕ → IntermediateField k K, W.Injective ∧ (∀ n, GeneralType k (W n)) ∧ ∀ n, W n ≠ ⊥ := by
    have e := (Set.Infinite.diff H (finite_singleton ⊥)).natEmbedding
    exact ⟨fun n => e n, Subtype.val_injective.comp e.injective, fun n => (e n).2.1, fun n => (e n).2.2⟩
  choose a b ha hb b0Impl hW using fun n => (hV (W n) (subalgebraEqTop n)).elim fun E p => natDegreeNeEval (p.1.trans le) p.2 (submoduleInProof_24 n)
  obtain ⟨δ, d, T, hT, hξ⟩ := mvPolynomialIffEval_2 (k := k) ξ
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, hPowLeG, h, hk, hy, top'⟩ := subfieldEqTop k (B := fun _ => K) fun _ => ξ
  have ha1Impl (n) (o : Option σ) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, (ha n _).trans d]
  have hb1 (n) := (hb n).trans d
  obtain ⟨η, hη⟩ := evalDistinctEqComapSubmodule (B := fun _ => K) (ξ := fun _ => ξ) hPowLeG ρ h ha1Impl hb1 b0Impl hy
  have f := detLogIff (B := fun _ => K) (ξ := fun _ => ξ) (Y := fun _ => {x | ∀ A ∈ T, eval x A = 0}) l ρ h (fun _ => hξ) (T := fun _ => T) (fun _ => hT) (fun _ => rfl) ha1Impl hb1 b0Impl none
    (fun _ => rfl) hη
  have g := generalTypeAdjoin_2 (B := fun _ => K) sub evalEqZero_3 l hPowLeG ρ h hk hη f (fun i => .inr (some i)) hW subalgebraEqTop
  obtain ⟨j, hj, fr⟩ := adjoinEqTrdeg_2 l hPowLeG ρ h hk top hy top'
  obtain ⟨C, e⟩ := distIdentity_6 k F E K j inferInstance fg fr _ g
  obtain ⟨C', e⟩ := statement_eq_proof_type l hPowLeG ρ h j hj (w := fun n i => aeval ξ (a n i) / aeval ξ (b n)) (fun i => hη (.inr (some i))) e
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m p n q => inj ?_) e
  exact (hW m).trans ((Eq.trans p (Eq.symm q)).trans (hW n).symm)
end UniformBounds.TopInvMulMulSelfTheory
