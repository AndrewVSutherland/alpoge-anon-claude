module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3
public import P.DiophantineApplications.PowerFreeValueDensities.StrongNormalizationMonoidMv

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open MvPolynomial

private theorem totalDegreeLeRename {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℤ) :
    p.totalDegree ≤ (rename f p).totalDegree := by
  classical
  refine Finset.sup_le fun s hs => ?_
  have hmem : s.mapDomain f ∈ (rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf]
    exact mem_support_iff.mp hs
  have hsum : (s.mapDomain f).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hsum]
  exact le_totalDegree hmem

private theorem coeffRenameMapDomain {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {e H : ℕ} (h : HasDegreeCoeffBound e H (rename f p)) : HasDegreeCoeffBound e H p := by
  refine ⟨(totalDegreeLeRename hf p).trans h.1, fun s => ?_⟩
  rw [← coeff_rename_mapDomain f hf p s]
  exact h.2 _

theorem hsizeHprim_2 : CorollariesUpdateConditionCondition_31 := by
  intro hG n F e H hF hsize
  obtain ⟨c, F₁, hdec, hc, hF₁, hcop, hprim⟩ := strongNormalizationMonoidMv n F hF
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨c, F₁, hdec, hc, hF₁, hcop, hprim, ?_, ?_⟩
  · exact coeffRenameMapDomain (Fin.succ_injective n)
      (hG (n + 1) F (rename Fin.succ c) F₁ e H hdec hF0 hsize)
  · exact hG (n + 1) F F₁ (rename Fin.succ c) e H (hdec.trans (mul_comm _ _)) hF0 hsize

end Corollaries.PowerFreeValues
