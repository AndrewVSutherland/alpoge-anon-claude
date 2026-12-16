import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.PositionExistsConstTheory
open GenusImpl GenusImpl.NormalForms

private def toFunAlgebraMap_3 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

private theorem arithmeticEq_22 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    toFunAlgebraMap_3 φ y = y.map φ := rfl

private theorem algebraMapIdentity_64 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (algebraMap R R⸨X⸩ a).map φ = algebraMap R' R'⸨X⸩ (φ a) := by
  rw [algebraMapEqHahnSeries, algebraMapEqHahnSeries]
  ext n
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem ringHomEqY {R : Type} [CommRing R] (y : R⸨X⸩) : y.map (RingHom.id R) = y := by
  ext; simp

private theorem algebraMapIdentity_170 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (X₀ : Fin 3 → R⸨X⸩) (i : Fin 3) :
    (((M.map (algebraMap R R⸨X⸩)) *ᵥ X₀) i).map φ =
      (((M.map φ).map (algebraMap R' R'⸨X⸩)) *ᵥ fun j => (X₀ j).map φ) i := by
  rw [← arithmeticEq_22]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, arithmeticEq_22, algebraMapIdentity_64]

theorem evalPderivMapGt (pointedInProof_2 : IsHomogeneousEvalCondition_3) {δ : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : SubfieldWittVectorCondition R}
    {X : Fin 3 → R⸨X⸩} (h : IsHomogeneousIsSmoothFormCondition_2 δ G X) (φ : R →+* R') :
    IsHomogeneousIsSmoothFormCondition_2 δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hsmImpl, hc, h0, h1, ρ, hb⟩ := h
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ σ x hx hd
    apply hsmImpl L (σ.comp φ) x
    · rwa [eval₂_map] at hx
    · intro i
      have := hd i
      rwa [pderiv_map, eval₂_map] at this
  · rw [coeff_map, hc, map_one]
  · ext n
    simp [h0, HahnSeries.coeff_single]
  · ext n
    simp [h1, HahnSeries.coeff_one]
  · refine ⟨ρ.map φ, ?_⟩
    have := ((pointedInProof_2 δ R G hG).2 _ X ρ hb).2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp

private theorem aevalIdentity_898 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (c : R) (G : SubfieldWittVectorCondition R) :
    map φ (C c * aeval (M.map C *ᵥ MvPolynomial.X) G) =
      C (φ c) * aeval ((M.map φ).map C *ᵥ MvPolynomial.X) (map φ G) := by
  rw [map_mul, map_C]
  congr 1
  rw [← bind₁, map_bind₁]
  change bind₁ _ _ = bind₁ _ _
  congr 2
  funext i
  simp [mulVec, dotProduct, map_sum]

private theorem algebraMapMemA {E : Type} [CommRing E] (A : Subalgebra E E⸨X⸩) (N : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E⸨X⸩) (c : E⸨X⸩) (h : ∀ j, c * v j ∈ A) (i : Fin 3) :
    c * ((N.map (algebraMap E E⸨X⸩)) *ᵥ v) i ∈ A := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact A.sum_mem fun j _ => by rw [mul_left_comm]; exact A.mul_mem (A.algebraMap_mem _) (h j)

theorem sumIdentity_278 (pointedInProof_2 : IsHomogeneousEvalCondition_3) (position : IsAlgClosedIdealCondition_2) {δ : ℕ} {F : Type} [Field F]
    [CharZero F] (G : SubfieldWittVectorCondition F) (x : Fin 3 → F) (hG : G.IsHomogeneous δ) (hsmImpl : IsSmoothFormImpl G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) :
    ∃ (G₀ : SubfieldWittVectorCondition F) (X₀ X : Fin 3 → F⸨X⸩) (ρ : F⸨X⸩) (l : Fin 3 → F), IsHomogeneousIsSmoothFormCondition_2 δ G₀ X₀ ∧ AevalCoeffCondition G x X ρ ∧
      ∑ i, l i * x i = 0 ∧ ∑ i, l i • X i ≠ 0 ∧
      ∀ (E : Type) [Field E] (φ : F →+* E), funcGtCardIdentity (fun i => (X i).map φ) = funcGtCardIdentity (fun i => (X₀ i).map φ) ∧
        ∀ c : E⸨X⸩, (∀ i, c * (X₀ i).map φ ∈ funcGtCardIdentity (fun i => (X₀ i).map φ)) →
          ∀ i, c * (X i).map φ ∈ funcGtCardIdentity (fun i => (X₀ i).map φ) := by
  have hunit : ∃ i, IsUnit (x i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨i, isUnit_iff_ne_zero.2 hi⟩
  have hfactImpl : IsUnit (((δ + 2).factorial : ℕ) : F) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨M, c, X₀, hAevalEqZero, hpos⟩ := position δ F G x hG hsmImpl hx hunit hfactImpl
  have hG₀ := hpos.1
  obtain ⟨ρ₀, hb₀⟩ := hpos.2.2.2.2.2
  obtain ⟨-, ρ, hb⟩ := ((pointedInProof_2 δ F _ hG₀).2 _ X₀ ρ₀ hb₀).2.2.2.1 M c G rfl
  rw [hAevalEqZero] at hb
  refine ⟨_, X₀, _, ρ, fun i => (M⁻¹ : GL (Fin 3) F).1 0 i, hpos, hb, ?_, ?_, ?_⟩
  · rw [← hAevalEqZero]
    change ((M⁻¹ : GL (Fin 3) F).1 *ᵥ (M.1 *ᵥ ![0, 1, 0])) 0 = 0
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    simp
  · simp_rw [algebraMapIdentity_7]
    change (((M⁻¹ : GL (Fin 3) F).1.map (algebraMap F F⸨X⸩)) *ᵥ (M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀)) 0 ≠ 0
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec,
      hpos.2.2.2.1]
    exact HahnSeries.single_ne_zero one_ne_zero
  · intro E _ φ
    have hX : (fun i => ((M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀) i).map φ) =
        ((M.1.map φ).map (algebraMap E E⸨X⸩)) *ᵥ fun j => (X₀ j).map φ := funext (algebraMapIdentity_170 φ M.1 X₀)
    rw [hX]
    have hCells_4 := evalPderivMapGt pointedInProof_2 hpos φ
    obtain ⟨hDivMemIdentity_3, hEMembership⟩ := hCells_4.2.2.2.2.2
    rw [aevalIdentity_898] at hEMembership hCells_4
    have hM : (Matrix.GeneralLinearGroup.map φ M).1 = M.1.map φ := rfl
    have hc : ((Units.map (φ : F →* E) c : Eˣ) : E) = φ c := rfl
    have hform : C (φ c) * aeval ((M.1.map φ).map C *ᵥ MvPolynomial.X) (map φ G) =
        C ((Units.map (φ : F →* E) c : Eˣ) : E) *
          aeval ((Matrix.GeneralLinearGroup.map φ M).1.map C *ᵥ MvPolynomial.X) (map φ G) := by
      rw [hM, hc]
    have hreg := (((pointedInProof_2 δ E _ hCells_4.1).2 _ _ hDivMemIdentity_3 hEMembership).2.2.2.1 (Matrix.GeneralLinearGroup.map φ M)
      (Units.map (φ : F →* E) c) (map φ G) hform).1
    rw [hM] at hreg
    refine ⟨hreg, ?_⟩
    intro c' hc' i
    rw [algebraMapIdentity_170 φ M.1 X₀ i]
    exact algebraMapMemA (funcGtCardIdentity fun j => (X₀ j).map φ) (M.1.map φ) (fun j => (X₀ j).map φ) c' hc' i

theorem isAdmissibleIdentity (pointedInProof_2 : IsHomogeneousEvalCondition_3) (pointedInProof_3 : PlaneModelImpl) (pointedInProof_4 : IsAlgClosedIsIntegrallyClosed)
    {δ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : SubfieldWittVectorCondition O} {X₀ : Fin 3 → O⸨X⸩}
    (h : IsHomogeneousIsSmoothFormCondition_2 δ G₀ X₀) :
    ∃ D : MvPolynomialPolynomialConstBallData O (genusImpl δ), D.IsAdmissibleImpl ∧ D.IsAlgClosedCondition (fun _ : Unit => 1) ∧
      ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = funcGtCardIdentity fun i => (X₀ i).map φ := by
  obtain ⟨D, hD, hring⟩ := pointedInProof_3 δ O G₀ X₀ h
  refine ⟨D, hD, ?_, hring⟩
  intro L _ _ ρ
  rw [hring L ρ]
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, exists_const, true_iff]
  exact (pointedInProof_4 δ L _ _ (evalPderivMapGt pointedInProof_2 h ρ)).1 ‹_›

theorem genusInProof_6 (cells : TopIntSmulSubData) (pointedInProof_2 : IsHomogeneousEvalCondition_3) (pointedInProof_3 : PlaneModelImpl)
    (pointedInProof_4 : IsAlgClosedIsIntegrallyClosed) (pointedInProof : IsDomainIsIntegrallyClosedCondition_2) {δ : ℕ} (hδ : 3 ≤ δ) {F : Type} [Field F] [CharZero F]
    {G₀ : SubfieldWittVectorCondition F} {X₀ : Fin 3 → F⸨X⸩} (h : IsHomogeneousIsSmoothFormCondition_2 δ G₀ X₀) : IsPointedCurve (genusImpl δ) (funcGtCardIdentity X₀) := by
  obtain ⟨D, hD, hdisc, hring⟩ := isAdmissibleIdentity pointedInProof_2 pointedInProof_3 pointedInProof_4 h
  have hidImpl : D.map (RingHom.id F) = D := by
    cases D
    simp only [MvPolynomialPolynomialConstBallData.map, ringHomEqY]
  have hDr : D.ring = funcGtCardIdentity X₀ := by
    have := hring F (RingHom.id F)
    simpa only [hidImpl, ringHomEqY] using this
  have hg : 0 < genusImpl δ := by
    unfold genusImpl
    exact Nat.choose_pos (by omega)
  have finsuppSingle_53 : IsUnit (small (genusImpl δ) : F) := by
    unfold small
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne')
  have hsmImpl := pointedInProof F (genusImpl δ) D hg finsuppSingle_53 hD hdisc
  rw [hDr] at hsmImpl
  obtain ⟨hordImpl, hMatrixBound, -⟩ := (cells.rootIff.extensionsInProof F (genusImpl δ) (funcGtCardIdentity X₀)).2 D hD hDr
  exact ⟨hsmImpl, hordImpl, hMatrixBound⟩

end Arithmetic.MilnorWood.PlaneCurves.PositionExistsConstTheory
