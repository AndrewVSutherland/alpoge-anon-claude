module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GramEqDet
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.HwEqZero
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.CardEqValue

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

namespace CharZeroMvPolynomialCondition_6

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aevalEqLam_2 (ω : LogForms ρ) {E C L : Type} [Field E] [Field C] [Field L] [Algebra k C]
    [Algebra E C] [Algebra k L] [Algebra C L] [Algebra E L] [IsScalarTower k C L] [IsScalarTower E C L]
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → L) (D : L → L) (i : Fin p) :
    ∑ l, aeval z (∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)) * D (z l) =
      ∑ a, lam i a • ω.value a o z D := by
  simp only [LogForms.value, map_sum, map_smul, aeval_map_algebraMap, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E C L, mul_assoc]

theorem valueEqEval (ω : LogForms ρ) {C L : Type} [Field C] [Field L] [Algebra k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] (a : Fin ω.g) (o : Fin (r + 1)) (y : Fin (r + 1) → C) (D' : C → C) (D : L → L)
    (h : ∀ f, D (algebraMap C L f) = algebraMap C L (D' f)) :
    ω.value a o (fun l => algebraMap C L (y l)) D = algebraMap C L (ω.value a o y D') := by
  simp only [LogForms.value, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algebraMap_apply]
  rfl

end CharZeroMvPolynomialCondition_6

theorem traceInProof : CharZeroMvPolynomialCondition_6 := by
  intro k _ _ r ι ρ hρ ω G hω E C K _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC p lam hlam
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨m, y, t, ht⟩ := CharZeroMvPolynomialCondition_6.derivationEqAlgebraMap_2 ω hω hξ hK hC lam hlam
  let q : Fin p → Fin (r + 1) → MvPolynomial (Fin (r + 1)) C := fun i l =>
    ∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)
  obtain ⟨C₁, _, _, _, x, hxs, hxD⟩ := CharZeroMvPolynomialCondition_6.hwEqZero hK q y t fun D i => by
    rw [CharZeroMvPolynomialCondition_6.aevalEqLam_2 ω lam o ξ D i]; exact ht D i
  letI : Algebra k C₁ := ((algebraMap C C₁).comp (algebraMap k C)).toAlgebra
  haveI : IsScalarTower k C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : ω.AevalCondition o x := by
    refine ⟨hξ.1, ?_, fun i => ?_⟩
    · have := hxs (X o - 1) (by simp [hξ.2.1])
      simpa [sub_eq_zero] using this
    · have := hxs (map (algebraMap k C) (ρ i)) (by rw [aeval_map_algebraMap]; exact hξ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  obtain ⟨s, o', matrixInProof_43, hs, hy, hvalImpl⟩ := CharZeroMvPolynomialCondition_6.cardEqValue (C := C) hρ G hx
  refine ⟨s.card, o', matrixInProof_43, hs, hy, fun D D' hDD' i => ?_⟩
  haveI : IsScalarTower k E (AlgebraicClosure C) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C (AlgebraicClosure C), IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨Dt, hDt⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := E) (C := C) (K := (AlgebraicClosure C)) D'
  have h1 : algebraMap C (AlgebraicClosure C) (∑ a, lam i a • ω.value a o' matrixInProof_43 D') =
      ∑ a, lam i a • ω.value a o' (fun l => algebraMap C (AlgebraicClosure C) (matrixInProof_43 l)) Dt := by
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      CharZeroMvPolynomialCondition_6.valueEqEval ω _ o' matrixInProof_43 D' Dt hDt]
  have h2 : ∀ σ : C₁ →ₐ[C] (AlgebraicClosure C), ∑ a, lam i a • ω.value a o (fun l => σ (x l)) Dt =
      ∑ j, algebraMap C (AlgebraicClosure C) (t i j) * Dt (algebraMap C (AlgebraicClosure C) (y j)) := fun σ => by
    rw [← CharZeroMvPolynomialCondition_6.aevalEqLam_2 (C := C) ω lam o (fun l => σ (x l)) Dt i, ← hxD (AlgebraicClosure C) σ Dt i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [comp_aeval_apply]
  have h3 : ∑ a, lam i a • ω.value a o' matrixInProof_43 D' = s.card • ∑ j, t i j * D' (y j) := by
    apply (algebraMap C (AlgebraicClosure C)).injective
    rw [h1, map_nsmul]
    have hvImpl := fun a => hvalImpl (Dt.restrictScalars k) a
    simp only [Derivation.coe_restrictScalars] at hvImpl
    simp only [hvImpl, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h2, Finset.sum_const, map_sum, map_mul, hDt]
  rw [h3, map_nsmul, ht D i]
  simp only [map_sum, map_mul, hDD']

end Corollaries.LogCotangent
