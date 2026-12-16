module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

open Classical in
private lemma xRepIdentity_20 (hpts : WeierstrassCurveVariableChange) (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) :
    ∃ e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r := by
  have hW : C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] :=
    map_variableChange W C _
  have h := hpts ℚ_[p] (W.baseChange ℚ_[p]) (C.baseChange ℚ_[p])
  rw [hW] at h
  exact h

open Classical in
private lemma nonsingularPointsIff (valuationAlgebraMap_5 : PrimeWeierstrassCurveCondition_23) (baseChangeInProof_6 : PrimeWeierstrassCurveCondition_19)
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r)
    (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    P ∈ nonsingularPoints (C • W) ↔ e P ∈ nonsingularPoints W := by
  cases P with
  | zero =>
    refine iff_of_true (zeroMemNonsingularPoints _) ?_
    convert zeroMemNonsingularPoints W
    exact map_zero e
  | some x y h =>
    have hNeInProof : e (.some x y h) ≠ 0 :=
      (map_ne_zero_iff e e.injective).2 (Affine.Point.some_ne_zero h)
    have hx := he _ (Affine.Point.some_ne_zero h)
    generalize e (.some x y h) = Q at hNeInProof hx ⊢
    cases Q with
    | zero => exact absurd rfl hNeInProof
    | some X Y h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
      obtain ⟨hEqImpl, hSing⟩ := baseChangeInProof_6 p W C x y X _ hx rfl
      rw [affineIff, affineIff, not_iff_not, hSing]
      have hXY := hEqImpl.1 h.1
      exact ⟨fun hs => valuationAlgebraMap_5 p W X _ X Y hXY h'.1 hs (by simp),
        fun hs => valuationAlgebraMap_5 p W X Y X _ h'.1 hXY hs (by simp)⟩

theorem himageNonsingularPoints : CorollariesCondition_384 := by
  classical
  intro hpts valuationAlgebraMap_5 baseChangeInProof_6 p _ W C
  obtain ⟨e, he⟩ := xRepIdentity_20 hpts W C
  have himage : e '' nonsingularPoints (C • W) = nonsingularPoints W := by
    ext Q
    refine ⟨fun ⟨P, hP, hPQ⟩ => hPQ ▸ (nonsingularPointsIff valuationAlgebraMap_5 baseChangeInProof_6 W C e he P).1 hP,
      fun hQ => ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    rw [nonsingularPointsIff valuationAlgebraMap_5 baseChangeInProof_6 W C e he, e.apply_symm_apply]
    exact hQ
  rw [localIndex, localIndex, ← himage, ← AddSubgroup.index_map_equiv _ e, AddMonoidHom.map_closure]
  rfl

end Corollaries
