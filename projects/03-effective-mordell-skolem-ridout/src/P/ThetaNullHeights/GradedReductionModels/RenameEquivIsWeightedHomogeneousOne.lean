module
public import P.ThetaNullHeights.GradedReductionModels.ConeConditionCondition2
public import P.ThetaNullHeights.GradedReductionModels.InsertLeSpan

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts.OnBaseAlgebraMapEqInlTheory

open MvPolynomial

noncomputable abbrev coneInProof_35 : Cone where
  θ := Unit
  η := Empty
  Φ := Unit
  A := Unit
  wt := Empty.elim
  I := ⊥
  submoduleIdentity _ hG _ := by rw [Ideal.mem_bot.1 hG, map_zero]; exact zero_mem _
  integral y := y.elim
  k₁ := 0
  W _ := 1
  hIsWeightedHomogeneousGt _ := isWeightedHomogeneous_one _ _
  bound _ := ∅
  eqn _ _ := 0
  etaleCoordinatesElimMem _ _ := zero_mem _
  Δ _ := 1
  hIsWeightedHomogeneousGt_2 _ := ⟨0, isWeightedHomogeneous_one _ _⟩
  hMatrixDivisibility _ := by simp
  span _ _ hG := by rw [Ideal.mem_bot.1 hG, mul_zero]; exact zero_mem _

variable (k : Type) [Field k] [CharP k 2]

noncomputable def coneInProof_13 : coneInProof_35.XIdentityGetCondition (insertLeSpan k) where
  toBase := (renameEquiv ℤ (Equiv.sumEmpty Unit Empty)).toRingEquiv.toRingHom
  mvPolynomialRed := (renameEquiv k (Equiv.sumEmpty Unit Empty)).toAlgHom
  surjectiveIdealSpan := (renameEquiv ℤ _).surjective
  surjectiveInProof_6 := (renameEquiv k _).surjective
  hRingHomIdentity := (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv ℤ _).injective
  hRingHomEqCastRingHom := by
    rw [Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv k _).injective
  hRedEqCastRingHom G := map_rename _ _ G
  isHomogeneousIffClosure d c hc := by
    refine ⟨rename Sum.inl c, ?_, ?_⟩
    · have h : coneInProof_35.expBound = 1 := by
        funext l
        rcases l with _ | l
        exacts [rfl, l.elim]
      rw [h]
      exact IsHomogeneous.rename_isHomogeneous hc
    · exact (rename_rename _ _ c).trans (rename_id_apply c)
  index := Function.Embedding.refl _
  rootIff_2 _ _ := ()
  frame_eq _ _ := by simp
  mulEqDerivative _ := (map_one _).symm
  hCastRingHomEqZero φ h := (h ⟨φ, rfl⟩).elim
  covers _ _ x _ _ := elimCondition_10 k x
  regular x _ _ := ⟨regularInProof k _, (), by simp⟩

end Arithmetic.AbelianHeights.PDerivationLifts.OnBaseAlgebraMapEqInlTheory
