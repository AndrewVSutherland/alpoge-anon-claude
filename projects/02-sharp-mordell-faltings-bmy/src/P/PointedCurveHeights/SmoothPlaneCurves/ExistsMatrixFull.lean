import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.EvalMemIdeal
import P.PointedCurveHeights.SmoothPlaneCurves.MvPowerSeries2
import P.PointedCurveHeights.SmoothPlaneCurves.ValueEqZero
import P.PointedCurveHeights.SmoothPlaneCurves.Specialize

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves
open FiltrationWeightTheory PderivPowPderivCMulTheory NsmulZeroSumXMulPderivTheory SumEqAddSumComplMemSpanInsertTheory

namespace SumComplAddSumFinsuppAntidiagTheory

abbrev SubringOrderExponentTestData : Type := MvPolynomial (Option SumEqAddSumComplCarrier) ℤ

def renameToRingHom_3 (i : Fin 3) (δ : ℕ) : SubfieldWittVectorCondition SubringOrderExponentTestData :=
  map (rename (some : SumEqAddSumComplCarrier → Option SumEqAddSumComplCarrier)).toRingHom (finsuppAntidiagUniv_2 δ - mvPowerSeries_5 i δ (finsuppAntidiagUniv_2 δ) (denInProof i))

def renameDen (i : Fin 3) (u : Fin 3 → ℤ) : Fin 3 → SubringOrderExponentTestData :=
  fun j => rename some (denInProof i j) + X none * (u j : SubringOrderExponentTestData)

def existsMatrixFull (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) : CardSubmoduleCondition_2 →+* SubringOrderExponentTestData :=
  eval₂Hom (Int.castRingHom SubringOrderExponentTestData) (Sum.elim (fun j => X (some (Sum.inl j)))
    fun m => rename some (matrixInProof_137 i δ (X (Sum.inr m))) - (mvPowerSeries_5 i δ (renameToRingHom_3 i δ) (renameDen i u)).coeff m)

private lemma evalIdentity_141 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

private lemma coeffEqFinsuppAntidiag (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (finsuppAntidiagUniv_2 δ).coeff m = if m ∈ Finset.finsuppAntidiag Finset.univ δ then X (Sum.inr m) else 0 := by
  simp [finsuppAntidiagUniv_2, coeff_monomial]

private lemma monomialEqZero_4 {A : Type} [CommRing A] {δ : ℕ} {p : MvPolynomial (Fin 3) A}
    (hp : p.IsHomogeneous δ) {m : Fin 3 →₀ ℕ} (hm : m ∉ Finset.finsuppAntidiag Finset.univ δ) :
    p.coeff m = 0 := by
  apply hp.coeff_eq_zero
  intro h
  apply hm
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  rw [← h, Finsupp.degree_eq_sum]

private lemma denEqRename (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) :
    (existsMatrixFull i δ u : CardSubmoduleCondition_2 → SubringOrderExponentTestData) ∘ denInProof i = fun j => rename some (denInProof i j) := by
  funext j
  by_cases h : j = i <;> simp [denInProof, h, existsMatrixFull]

private lemma renameDenEqOne {i : Fin 3} {u : Fin 3 → ℤ} (hu : u i = 0) : renameDen i u i = 1 := by
  simp [renameDen, denInProof, hu]

private lemma renameDenEqRename (i : Fin 3) (u : Fin 3 → ℤ) :
    renameDen i u = (fun j => rename some (denInProof i j)) + (X none : SubringOrderExponentTestData) • fun j => (u j : SubringOrderExponentTestData) := by
  funext j
  simp [renameDen]

private lemma evalEqZero_140 (i : Fin 3) (δ : ℕ) :
    eval (fun j => rename some (denInProof i j)) (renameToRingHom_3 i δ) = 0 := by
  have h := evalIdentity_141 (rename (some : SumEqAddSumComplCarrier → Option SumEqAddSumComplCarrier)).toRingHom (denInProof i)
    (finsuppAntidiagUniv_2 δ - mvPowerSeries_5 i δ (finsuppAntidiagUniv_2 δ) (denInProof i))
  rw [evalEqZero_50 δ (finsuppAntidiagUniv_2 δ) (by simp [denInProof]), map_zero] at h
  exact h.symm

private lemma evalEqZero_202 {i k : Fin 3} (δ : ℕ) (hk : k ≠ i) :
    eval (fun j => rename some (denInProof i j)) (pderiv k (renameToRingHom_3 i δ)) = 0 := by
  have h := evalIdentity_141 (rename (some : SumEqAddSumComplCarrier → Option SumEqAddSumComplCarrier)).toRingHom (denInProof i)
    (pderiv k (finsuppAntidiagUniv_2 δ - mvPowerSeries_5 i δ (finsuppAntidiagUniv_2 δ) (denInProof i)))
  rw [evalEqZero_45 δ (finsuppAntidiagUniv_2 δ) (by simp [denInProof]) hk, map_zero, ← pderiv_map] at h
  exact h.symm

private lemma isHomogeneousInProof_90 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) : (renameToRingHom_3 i δ).IsHomogeneous δ :=
  ((isHomogeneousInProof_55 δ).sub (isHomogeneousInProof_31 i _ _ hδ)).map _

theorem renameDenIdentity {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) :
    map (existsMatrixFull i δ u) (finsuppAntidiagUniv_2 δ) =
      renameToRingHom_3 i δ - mvPowerSeries_5 i δ (renameToRingHom_3 i δ) (renameDen i u) := by
  ext m
  have hB : (renameToRingHom_3 i δ).coeff m = rename some ((finsuppAntidiagUniv_2 δ).coeff m -
      (mvPowerSeries_5 i δ (finsuppAntidiagUniv_2 δ) (denInProof i)).coeff m) := by
    simp [renameToRingHom_3, coeff_map]
  rw [coeff_map, coeff_sub, hB, coeffEqFinsuppAntidiag]
  split_ifs with hm
  · simp [existsMatrixFull, matrixInProof_137]
  · rw [monomialEqZero_4 (isHomogeneousInProof_31 _ _ _ hδ) hm,
      monomialEqZero_4 (isHomogeneousInProof_31 _ _ _ hδ) hm]
    simp

theorem valueEqZero_609 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : IsHomogeneousSupportCondition δ Δ) {u : Fin 3 → ℤ} (hu : u i = 0) : existsMatrixFull i δ u (valueImpl Δ (finsuppAntidiagUniv_2 δ)) = 0 := by
  rw [← valueEqAlgebraMap, renameDenIdentity hδ]
  exact valueEqZero_398 hΔ _ (renameDen i u) i
    ((isHomogeneousInProof_90 i hδ).sub (isHomogeneousInProof_31 i _ _ hδ)) (renameDenEqOne hu)
    (evalEqZero_50 δ _ (renameDenEqOne hu)) fun k hk => evalEqZero_45 δ _ (renameDenEqOne hu) hk

private lemma evalMemIdeal_9 {i : Fin 3} (u : Fin 3 → ℤ) (p : SubfieldWittVectorCondition SubringOrderExponentTestData)
    (hp : eval (fun j => rename some (denInProof i j)) p = 0) :
    eval (renameDen i u) p ∈ Ideal.span {(X none : SubringOrderExponentTestData)} := by
  have h := evalMemIdeal p (fun j => rename some (denInProof i j)) (fun j => (u j : SubringOrderExponentTestData)) (X none)
  rwa [← renameDenEqRename, hp, sub_zero] at h

theorem renameMemIdeal_2 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) (p : CardSubmoduleCondition_2) :
    existsMatrixFull i δ u p - rename some (matrixInProof_137 i δ p) ∈ Ideal.span {(X none : SubringOrderExponentTestData)} := by
  set J : Ideal SubringOrderExponentTestData := Ideal.span {(X none : SubringOrderExponentTestData)}
  have hcoeff : ∀ m, (mvPowerSeries_5 i δ (renameToRingHom_3 i δ) (renameDen i u)).coeff m ∈ J := by
    intro m
    rw [mvPowerSeries_5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_C_mul]
    refine J.add_mem (J.mul_mem_right _ (evalMemIdeal_9 u _ (evalEqZero_140 i δ)))
      (J.sum_mem fun j hj => J.mul_mem_right _ (evalMemIdeal_9 u _ ?_))
    exact evalEqZero_202 δ (by simpa using hj)
  have key : (Ideal.Quotient.mk J).comp (existsMatrixFull i δ u) =
      (Ideal.Quotient.mk J).comp (((rename (some : SumEqAddSumComplCarrier → Option SumEqAddSumComplCarrier)).toRingHom).comp (matrixInProof_137 i δ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (j | m)
      · simp [existsMatrixFull, matrixInProof_137]
      · simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        simpa [existsMatrixFull, matrixInProof_137] using J.neg_mem (hcoeff m)
  have := congrArg (fun f => f p) key
  simp only [RingHom.comp_apply] at this
  rw [← Ideal.Quotient.eq]
  simpa using this

theorem evalIdentity_250 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    existsMatrixFull i δ u (eval (denInProof i) (finsuppAntidiagUniv_2 δ)) = - eval (renameDen i u) (renameToRingHom_3 i δ) +
      X none * ∑ j, (u j : SubringOrderExponentTestData) * eval (renameDen i u) (pderiv j (renameToRingHom_3 i δ)) := by
  rw [evalIdentity_141, denEqRename, renameDenIdentity hδ, map_sub, evalEqZero_140, evalIdentity_278,
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, hu, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have h1 : rename some (denInProof i i) = (1 : SubringOrderExponentTestData) := by simp [denInProof]
  rw [h1, one_pow, mul_one]
  have h2 : ∀ j, rename some (denInProof i j) - renameDen i u j * 1 = -(X none * (u j : SubringOrderExponentTestData)) := by
    intro j; simp [renameDen]
  simp only [one_pow, one_mul, h2]
  rw [zero_sub, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem evalIdentity_215 {i k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) (hk : k ≠ i) :
    existsMatrixFull i δ u (eval (denInProof i) (pderiv k (finsuppAntidiagUniv_2 δ))) =
      - eval (renameDen i u) (pderiv k (renameToRingHom_3 i δ)) := by
  rw [evalIdentity_141, denEqRename, ← pderiv_map, renameDenIdentity hδ, map_sub, map_sub,
    evalEqZero_202 δ hk, evalIdentity_177 δ _ _ _ hk]
  simp [denInProof]

end SumComplAddSumFinsuppAntidiagTheory

end Arithmetic.MilnorWood.PlaneCurves
