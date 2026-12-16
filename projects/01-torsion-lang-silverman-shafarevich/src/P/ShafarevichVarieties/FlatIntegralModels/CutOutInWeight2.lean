import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
set_option autoImplicit false

namespace ProjectiveVarieties.W
open MvPolynomial SmoothHypersurfaces.EffectiveFormImpl

theorem cutOutInWeight_5 : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ModelCondition → IsDiscreteValuationRingSubmodule → CutOutInWeightImpl → IsHomogeneousGenCondition_2 → CharZeroIdealCondition_4 := by
  rintro o - bGt ⟨c, cc, hc⟩ cut ge
  refine ⟨c, cc, fun σ N n d a b K _ _ I l m => ?_⟩
  have derivationInProof_6 : d ≤ c σ := ((Nat.le_add_left d N).trans l).trans (hc σ).1
  refine ⟨((bGt N n K I).1 d a b m).2.2 _ derivationInProof_6, fun O natDegreeBound ⟨g, smImpl⟩ => ⟨g, ?_⟩⟩
  have m' : IdealMvPolynomialCutMoveData n d a b (move g I) := (o.smoothHypersurfaces_4 N n a b K I g).2 d m
  obtain ⟨J, hJImpl⟩ : ∃ J, J = (move g I).comap (map O.subtype) := ⟨_, rfl⟩
  have fg : (Submodule.restrictScalars O J ⊓ homogeneousSubmodule (Fin N) O (c σ)).FG :=
    Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous (c σ) := fun f => by rw [hG]; rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ J ∧ f.IsHomogeneous (c σ)} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  subst hJImpl
  obtain ⟨rk, on⟩ := (hc σ).2 N n d a b K O _ l m' smImpl q G natDegreeBound e
  obtain ⟨sc, st⟩ := cut N n d a b K O _ natDegreeBound m' smImpl q G (fun j => (g1 j).1) rk on
  refine ⟨fun f => ?_, smImpl.integral, ge N n (c σ) a b K O _ natDegreeBound (((bGt N n K _).1 d a b m').2.2 _ derivationInProof_6) smImpl q G (fun j => (g1 j).2)
    (((bGt N n O _).2 smImpl).2.2 inferInstance) sc st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm

end ProjectiveVarieties.W
