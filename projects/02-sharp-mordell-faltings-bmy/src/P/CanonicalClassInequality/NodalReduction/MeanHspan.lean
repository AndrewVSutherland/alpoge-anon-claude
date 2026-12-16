import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

theorem meanHspan_2 : ReadConditionCondition_4 := by
  intro k hAO L Ω F _ _ _ _ _ _ t hB C N ν W hOneEqBy toSInProof hG
  have hM := k.meanInProof hB
  obtain ⟨b₀⟩ := k.algebraMapIff_4 hB
  obtain ⟨r, e, hspanImpl, appendInProof_8⟩ := hOneEqBy b₀
  have hli : LinearIndependent Ω e := appendInProof_8.linearIndependentGtPow
  have heW : ∀ i, e i ∈ W := fun i => hspanImpl ▸ Submodule.subset_span ⟨i, rfl⟩
  choose SubfieldExplicitInequalities hNBound_5 using fun i => C.cont (e i)
  have := C.N.2
  have := N.2
  have : ∀ i, FiniteDimensional L⟮t⟯ (SubfieldExplicitInequalities i).1 := fun i => (SubfieldExplicitInequalities i).2
  let N' : GenElimCondition L t := ⟨C.N.1 ⊔ N.1 ⊔ ⨆ i, (SubfieldExplicitInequalities i).1, inferInstance⟩
  refine ⟨hOneEqBy, N', r, e, hspanImpl, ?_, ?_⟩
  · intro γ b b' algebraMapInProof_147 a
    have hfix : ∀ c ∈ N'.1, γ c = c := fun c hc => γ.commutes ⟨c, hc⟩
    let γ' : Ω ≃ₐ[C.N.1] Ω := AlgEquiv.ofRingEquiv (f := (γ : Ω ≃+* Ω))
      (fun c => hfix _ ((le_sup_left.trans le_sup_left : C.N.1 ≤ N'.1) c.2))
    have hγ' : ∀ c, γ' c = γ c := fun _ => rfl
    have hLeSupLeft : ∀ c ∈ N.1, γ' c = c := fun c hc =>
      (hγ' c).trans (hfix c ((le_sup_right.trans le_sup_left : N.1 ≤ N'.1) hc))
    have hOfReal : b.MatrixAlgCondition γ' b' := fun c => by rw [hγ']; exact algebraMapInProof_147 c
    have hErrEqMulLeMulOfNonnegRight : ∀ i, C.ρ γ' (e i) = e i := fun i => hNBound_5 i γ' fun c hc => (hγ' c).trans
      (hfix c (((le_iSup (fun j => (SubfieldExplicitInequalities j).1) i).trans le_sup_right : (SubfieldExplicitInequalities i).1 ≤ N'.1) hc))
    have hρ : C.ρ γ' (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.heightConjectureIffRoot, hErrEqMulLeMulOfNonnegRight, hγ', Algebra.smul_def]
    have hmem : ∀ a' : Fin r → Ω, ∑ i, a' i • e i ∈ W := fun a' =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (heW i)
    have h := toSInProof γ' b b' hLeSupLeft hOfReal _ (hmem a) (hρ ▸ hmem _)
    rw [h, hρ]
  · have hx : ∀ c, C.X.x ≠ algebraMap Ω F c := by
      intro c h
      have h1 := C.X.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    obtain ⟨a, ha, hab⟩ := hM.both _ _ hG (hAO L Ω F t hB C.X.x r e hx hli)
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨⟨w, hw, hWiEqLeFloor⟩, hw'⟩ := hab b hb
    intro a'
    rw [hWiEqLeFloor _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (heW i))]
    exact hw' w hw a'

end Arithmetic.Parshin.NodalReduction
