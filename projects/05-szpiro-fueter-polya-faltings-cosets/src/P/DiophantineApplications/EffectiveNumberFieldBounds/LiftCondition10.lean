module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial AbcStatement Arithmetic.V.EffectiveForm

private theorem powBoundInProof_1594 {G : ℕ → ℕ} (h : ValuationCondition G) (g : ℕ) :
    2 ^ g * (2 * (g + 1) * g + 2) ≤ G^[5] g := by
  have h₁ : g + 2 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact h.addBound_4 g
  have ha : 2 * (g + 1) ≤ G^[2] g := h.mulLeMax (by omega) (by omega)
  have hb : 2 * (g + 1) * g ≤ G^[3] g := h.mulLeMax ha (h.up (h.bLePow 1 g) (by norm_num))
  have hc : 2 * (g + 1) * g + 2 ≤ G^[4] g :=
    h.add_memInProof hb (h.up (show 2 ≤ G^[1] g by omega) (by norm_num))
  exact h.mulLeMax (h.up (h.powLeExp (h.bLePow 1 g)) (by norm_num)) hc

theorem liftCondition_177 : LiftCondition_160 := by
  intro G G' hG oneLeExpExp hprodImpl g F _ _ P Q hP hPb hQ hQP
  have hdegImpl : Q.natDegree ≤ g := (natDegree_le_of_dvd hQP hP).trans hPb.1
  refine ⟨hdegImpl.trans (hG.le (i := 0) le_rfl (by norm_num)), fun k ↦ ?_⟩
  let L := Q.SplittingField
  have : NumberField L := NumberField.of_module_finite F L
  have hsplit := SplittingField.splits Q
  have hmonImpl : (Q.map (algebraMap F L)).Monic := hQ.map _
  have hroots : ∀ r ∈ (Q.map (algebraMap F L)).roots, ht r ≤ 2 * ((g : ℝ) + 1) * g + 1 := by
    intro r hr
    have negYInProof : aeval r Q = 0 := by
      rw [mem_roots hmonImpl.ne_zero, IsRoot.def] at hr
      rwa [aeval_def, eval₂_eq_eval_map]
    have primeInProof_32 : aeval r P = 0 := by
      obtain ⟨c, rfl⟩ := hQP
      simp [negYInProof]
    exact oneLeExpExp F L P g g r hP hPb.1 hPb.2 primeInProof_32
  have hcoeff := hprodImpl L _ _ (by positivity) hroots k
  rw [← hsplit.eq_prod_roots_of_monic hmonImpl, coeff_map, algebraMapIdentity_10] at hcoeff
  have hcard : (Q.map (algebraMap F L)).roots.card ≤ g := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
    exact hdegImpl
  have hnatImpl : 2 ^ g * (2 * (g + 1) * g + 2) ≤ G' g :=
    hG.le (powBoundInProof_1594 hG.1 g) (by norm_num)
  calc ht (Q.coeff k)
      ≤ 2 ^ (Q.map (algebraMap F L)).roots.card * (2 * ((g : ℝ) + 1) * g + 1 + 1) := hcoeff
    _ ≤ 2 ^ g * (2 * ((g : ℝ) + 1) * g + 2) := by
      rw [add_assoc, one_add_one_eq_two]
      gcongr
      norm_num
    _ ≤ G' g := by exact_mod_cast hnatImpl

end Corollaries.EffectiveNumberFieldBounds
