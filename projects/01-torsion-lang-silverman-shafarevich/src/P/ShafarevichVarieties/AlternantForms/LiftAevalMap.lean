import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.SubtypeInjectiveExistsLeKerOfLtTop

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial IsLocalRing

theorem liftAevalMap : InrGtFlowData → ValuationSubringAevalCondition_3 := by
  intro evalEqPow s N c d L _ O F g m hg ⟨F₀, e, r, I, u⟩
  subst e
  obtain ⟨g₀, e⟩ := IsStrictTotalOrderCondition.lift O g hg
  have constantCoeffEqAdd := evalEqPow.aevalInProof
  have m₀ : SupportElimInrCondition d F₀ := (support_map_of_injective F₀ O.subtype_injective).ge.trans m
  refine ⟨aevalInProof g₀.val F₀, by rw [((constantCoeffEqAdd s N O F₀).2.2.2.2.2.1 L _).1, e], (evalEqPow.smooth N c O _ _ _ _ g₀ ?_).1 r, ?_⟩
  · rw [← (evalEqPow.move N O ⊥ g₀).2.2.2.2.1]
    exact (Submodule.span_span_of_tower O _ _).symm.trans ((congrArg (fun V : Submodule O (AddSubmonoidSubmoduleCarrier N O) => Submodule.span (AddSubmonoidSubmoduleCarrier N O) (V : Set (AddSubmonoidSubmoduleCarrier N O)))
      (((evalEqPow.valueEqZero_11 s N d).2 O F₀ m₀).2.1 g₀)).trans (Submodule.span_span_of_tower O _ _))
  have dt : ∀ I (H : LieSubmoduleSubmoduleCondition_2 s N O), (matrixInProof_85 I (map (residue O) H)).det ≠ 0 ↔ IsUnit (matrixInProof_85 I H).det := fun I H => by
    rw [((constantCoeffEqAdd s N O H).2.2.2.2.2.1 _ _).2.2.1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  have e' : map (residue O) (aevalInProof g₀.val F₀) = aevalInProof (Matrix.GeneralLinearGroup.map (residue O) g₀).val (map (residue O) F₀) :=
    ((constantCoeffEqAdd s N O F₀).2.2.2.2.2.1 _ _).1 _
  simp only [← dt] at u ⊢
  rw [e']
  generalize Matrix.GeneralLinearGroup.map (residue O) g₀ = h
  generalize map (residue O) F₀ = H at u
  have z0 : ∀ α, (0 : LieSubmoduleSubmoduleCondition_2 s N (ResidueField O)).coeff α = 0 := fun _ => by simp
  refine IsStrictTotalOrderCondition.adjugateEqPerm (fun α r => matrixInProof_85 (fun _ => α) (aevalInProof h.val H) r r) fun y hy => _root_.funext fun q => ?_
  have a : instMulActionInProof (Matrix.of fun i j => y (i, j)) (aevalInProof h.val H) = 0 := MvPolynomial.ext _ _ fun α =>
    (((constantCoeffEqAdd s N _ (aevalInProof h.val H)).2.2.2.2.2.2.1 _ (fun _ => α) q).trans (hy α)).trans (z0 α).symm
  have b := congrArg (aevalInProof (h⁻¹).val) a
  rw [(constantCoeffEqAdd s N _ H).2.2.2.2.2.2.2.1, (constantCoeffEqAdd s N _ _).2.1, h.mul_inv, (constantCoeffEqAdd s N _ _).1, show aevalInProof (h⁻¹).val (0 : LieSubmoduleSubmoduleCondition_2 s N (ResidueField O)) = 0 from map_zero _] at b
  have t := Matrix.eq_zero_of_mulVec_eq_zero u (v := fun r => (h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val) r.1 r.2)
    (_root_.funext fun p => ((constantCoeffEqAdd s N _ H).2.2.2.2.2.2.1 _ I p).symm.trans (by rw [b]; exact z0 _))
  have t' : h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val = 0 := Matrix.ext fun i j => congrFun t (i, j)
  rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at t'
  exact congrFun (congrFun t' q.1) q.2

end ProjectiveVarieties
