import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open NumberFieldAbc.FinalStage

namespace EtaleCoordinatesEvalIdentity
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem leadIdentity {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem unfoldRingHomEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    adjugateEqPerm (M.map f) τ i l = f (adjugateEqPerm M τ i l) :=
  leadIdentity f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoordinates σ s s' r)
  (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem hahnSeriesMemForms : κ.formsImpl (z.map f) = (κ.formsImpl z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [EtaleCoordinates.formsImpl, PrimeSubfieldCondition.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem mvPolynomialIdentity_159 (i : Fin (s + r + 1)) : κ.mvPolynomialInProof_31 (z.map f) i = f (κ.mvPolynomialInProof_31 z i) := by
  unfold EtaleCoordinates.mvPolynomialInProof_31
  rw [hahnSeriesMemForms, leadIdentity]

omit [Fintype σ] [DecidableEq σ] in
theorem intermediateFieldEqAlgebraMap_2 : κ.algebraMapIdentity (z.map f) = f (κ.algebraMapIdentity z) := by
  unfold EtaleCoordinates.algebraMapIdentity
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem mapMatrixIdentity_3 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrixGtSnoc (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
        (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [PrimeSubfieldCondition.map]

end EtaleCoordinatesEvalIdentity

open EtaleCoordinatesEvalIdentity in
theorem etaleCoordinatesEvalIdentity : EtaleCoordinatesEvalIdentity := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨mvPolynomialIdentity_159 f κ z, intermediateFieldEqAlgebraMap_2 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [EtaleCoordinates.evalIdentity_2, mapMatrixIdentity_3, mvPolynomialIdentity_159, intermediateFieldEqAlgebraMap_2, hahnSeriesMemForms, unfoldRingHomEq, matrixGtSnoc, leadIdentity,
          apply_ite f, map_ofNat]
  · simp [EtaleCoordinates.mvPolynomialInProof_4, mapMatrixIdentity_3, mvPolynomialIdentity_159, map_prod]

end ExplicitBounds.NumberFieldAbc.ChartSizes
