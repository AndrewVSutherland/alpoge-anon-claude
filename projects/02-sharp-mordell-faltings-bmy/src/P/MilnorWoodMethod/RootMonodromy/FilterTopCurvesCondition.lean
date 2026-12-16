import P.MilnorWoodMethod.RootMonodromy.Curves

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open Set Filter Arithmetic.MilnorWood.Order TranspositionSystems RootMonodromy
open TranspositionSystemsProof (EraseEraseData)

private theorem tIdentity_36 {a : ℕ → ℝ} {β : ℕ → ℂ} {L t t' : ℕ} (ha : StrictMono a)
    (hβ : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) (ht : t < L) (ht' : t' < L) (h : β t = β t') : t = t' := by
  by_contra hNeInProof
  rcases Nat.lt_or_gt_of_ne hNeInProof with hlt | hlt
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t + 1) ≤ a t' := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t' + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

private theorem closedInProof_27 (hw : ForAllDataGenCondition) {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (m + 2) → Sym2 V) (v : V) : ClosedImpl ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  have hc : cardLeAdd (∅ : Finset (Fin (m + 2))) = 1 := by simp [cardLeAdd, matrixNeNatAbs]
  rw [hc, one_pow]
  exact (hw m V ε v).2.2.1

theorem filterTopCurvesCondition : CurvesSeparableConditionCondition_2 := by
  intro fieldEqCorollaries filterTop_3 curvesCondition_2 curvesCondition_7 nestedInProof_16 k d n Q u₀ L a β hCutEqMin
  obtain ⟨O₁, withBoundary_2, h₁⟩ := curvesCondition_2 k d n Q u₀ L a β hCutEqMin
  obtain ⟨O₂, withBoundary_3, h₂⟩ := curvesCondition_7 k d n Q u₀ L a β hCutEqMin
  obtain ⟨hHbFinrankBound, hNested, h₃⟩ := nestedInProof_16 k d n Q u₀ L a β hCutEqMin
  refine ⟨O₁ ∩ O₂ ∩ hHbFinrankBound, inter_mem (inter_mem withBoundary_2 withBoundary_3) hNested, ?_⟩
  rintro u ⟨⟨hu₁, hu₂⟩, hu₃⟩ col hcol
  obtain ⟨-, hβ, hnorm⟩ := (h₁ u hu₁).2 col hcol
  have redInProof_16 := h₂ u hu₂
  have hwInProof := h₃ u hu₃
  have hm : Function.Injective (Q.m u) := by
    intro i i' h
    apply u.2.2.2
    show (u.1.2 i).1 = (u.1.2 i').1
    rw [← (Q.point u i).1, ← (Q.point u i').1, h]
  have hmarkImpl : ∀ p, p ∉ range (Q.j u) → ∃ i, Q.m u i = p := fun p hp => (Q.cover u p).1 hp
  constructor
  · rintro ⟨hN, hinj⟩ p v
    refine filterTop_3.eraseInProof_7 d (d + n) (Fin k) (Q.j u) (Q.ε u.aevalEqAlgebraMap) (Q.ε' u) (Q.extend u) (elimEqMatrix col p) ?_ ?_ v
    · intro w
      have hw := (hnorm (col p) (hcol.2 p).1).1 (hN _) w
      convert hw using 2
      simp [elimEqMatrix]
    · intro p' hp' q' hq' hpj hqjImpl w hw g hg hVIdentity
      obtain ⟨i, rfl⟩ := hmarkImpl p' hpj
      obtain ⟨i', rfl⟩ := hmarkImpl q' hqjImpl
      simp only [elimEqMatrix, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
      exact congrArg (Q.m u) (hinj (redInProof_16 col (col p) i i' hcol hp' hq' w hw g hg hVIdentity))
  · intro hgen hallImpl
    have hN : u₀.1.SubMatrixLowRelEqCases := by
      intro T
      by_cases hT : ∃ t < L, T = β t
      · obtain ⟨t, ht, rfl⟩ := hT
        refine (hnorm t ht).2 fun w => ?_
        by_cases hNeInProof : ∃ i, col (Q.j u i) = t
        · obtain ⟨i, hi⟩ := hNeInProof
          obtain ⟨π, σ, -, -, hIsBlowupAlongIdealSheafIdentity, hπ⟩ :=
            filterTop_3.erase d (d + n) (Fin k) (Q.j u) (Q.ε u.aevalEqAlgebraMap) (Q.ε' u) (Q.extend u)
          obtain ⟨N, inlInr, hN1⟩ := hallImpl (Q.j u i) w
          have hclosed : ClosedImpl (Q.ε u.aevalEqAlgebraMap) {i' | Q.j u i' ∈ elimEqMatrix col (Q.j u i)} w := by
            refine ⟨N, inlInr, ?_⟩
            rw [← hIsBlowupAlongIdealSheafIdentity, ← map_pow, ((hπ w).1 _).2, hN1, map_one]
          convert hclosed using 2
          simp [elimEqMatrix, hi]
        · push Not at hNeInProof
          convert closedInProof_27 fieldEqCorollaries.orderFilter.cardEqPos (Q.ε u.aevalEqAlgebraMap) w using 2
          simp [hNeInProof _]
      · push Not at hT
        exact (fieldEqCorollaries.nestedInProof_6 k d Q.toSchemeBranchSmoothCurveIntegralData u₀.1 L a β hCutEqMin.1).1 T hT
    refine ⟨hN, fun i i' h => ?_⟩
    by_contra hNeInProof
    have hε := hwInProof i i' (hgen hN i) h
    obtain ⟨-, v, -, hvImpl⟩ := Q.point u i
    have ht : col (Q.m u i) = col (Q.m u i') :=
      tIdentity_36 hCutEqMin.1.1 hCutEqMin.1.2.1 (hcol.2 _).1 (hcol.2 _).1
        ((hβ i).trans ((congrArg Prod.fst h).trans (hβ i').symm))
    exact filterTop_3.eraseInProof_8 (d + n) (Fin k) (Q.ε' u) (elimEqMatrix col (Q.m u i)) v (Q.m u i) (by simp [elimEqMatrix])
      (Q.m u i') (by simp [elimEqMatrix, ht]) (fun e => hNeInProof (hm e)) hvImpl (hε.symm.trans hvImpl) (hallImpl _ v)

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
