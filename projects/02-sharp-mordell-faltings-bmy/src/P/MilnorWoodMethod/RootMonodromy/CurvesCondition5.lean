import P.MilnorWoodMethod.RootMonodromy.Curves

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open _root_.Arithmetic.MilnorWood.Order TranspositionSystems RootMonodromy Filter Topology
open TranspositionSystemsProof (EraseEraseData)

variable {k d n : ℕ}

private lemma eraseUniv (hG : EraseEraseData) {V : Type} [DecidableEq V] [Fintype V]
    {j : Fin (d + 2) ↪o Fin (d + n + 2)} {ε : Fin (d + 2) → Sym2 V} {ε' : Fin (d + n + 2) → Sym2 V}
    (hε : StrictDerivationCondition j ε ε') (h : UnivCondition_3 ε') : UnivCondition_3 ε := by
  obtain ⟨π, σ, -, -, hclImpl, hvImpl⟩ := hG.erase d (d + n) V j ε ε' hε
  intro v w
  obtain ⟨m, hm⟩ := h v w
  refine ⟨m, ?_⟩
  have hu : π (cardLeAdd .univ) = cardLeAdd .univ := by
    rw [hclImpl]
    congr 1
    ext i
    simp
  rw [← hm, ← ((hvImpl v).1 (cardLeAdd .univ ^ m)).1, map_pow, hu]

theorem curvesCondition_25 : CurvesCondition_2 := by
  intro hC hG hE hN k d n Q u L a β v hu hCutEqMin hcusp
  obtain ⟨O, hO, hOu⟩ := hN k d n Q (u 0) L a β hCutEqMin
  have logHeightLeFinrank : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O := hu.eventually hO
  by_cases hpc : ComputableIrreducibleCondition.TopologicalSpaceCondition (fun s => (u s).1)
  ·
    have hi : ∃ i, (u 0).1.InlLeadCondition ((u 0).2 i).1 := by
      by_contra hNeInProof
      push Not at hNeInProof
      exact hcusp ⟨hpc, hNeInProof⟩
    obtain ⟨i, hi⟩ := hi
    filter_upwards [logHeightLeFinrank] with s hs w col hw hcol
    by_contra hoff
    push Not at hoff
    have transcendentalAlgebraMap_9 := hG.eraseInProof_6 d (d + n) (Fin k) (Q.j w) (Q.ε w.aevalEqAlgebraMap) (Q.ε' w) (Q.extend w) col v
      (eraseUniv hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    have hm : Q.m w i ∉ Set.range (Q.j w) := (Q.cover w (Q.m w i)).2 ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := transcendentalAlgebraMap_9.2 (Q.m w i) hm
    obtain ⟨-, hβ, hnorm⟩ := (hOu w (hw ▸ hs)).2 col hcol
    exact hx ((hnorm _ (hcol.2 _).1).1 (hβ i ▸ hi) x)
  ·
    have onePoint_33 := hC.nestedInProof_12 k d Q.toSchemeBranchSmoothCurveIntegralData (fun s => (u s).1) L a β v
      (continuous_fst.continuousAt.comp hu) hCutEqMin.1 hpc
    filter_upwards [logHeightLeFinrank, onePoint_33] with s hs hUnivIdentity_16 w col hw hcol
    by_contra hoff
    push Not at hoff
    have transcendentalAlgebraMap_9 := hG.eraseInProof_6 d (d + n) (Fin k) (Q.j w) (Q.ε w.aevalEqAlgebraMap) (Q.ε' w) (Q.extend w) col v
      (eraseUniv hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    obtain ⟨l, t, hlt⟩ := hUnivIdentity_16 w.aevalEqAlgebraMap (col ∘ Q.j w) (by rw [← hw]; rfl) ((hOu w (hw ▸ hs)).2 col hcol).1
    exact transcendentalAlgebraMap_9.1 l t hlt

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
