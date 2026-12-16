import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap4
import P.ShafarevichVarieties.RegularPluriforms.FieldRangeEqTopTopUnique
import P.ShafarevichVarieties.DerivationsAtValuations.ValuationIdentitySatMap
import P.ShafarevichVarieties.DerivationsAtValuations.IntegralAlgebraicClosureMap
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.B
open MvPolynomial SmoothHypersurfaces PrimesSubCondition
theorem PrimesSubCondition.algebraicIndependentIdentity {N : ℕ} {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra L F] {O : ValuationSubring Ω} {π : O.comap (algebraMap L Ω)}
    [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π) {J : Ideal (AddSubmonoidSubmoduleCarrier N (O.comap (algebraMap L Ω)))} {y : Fin N → F} {V : ValuationSubring F} (g : ContinuousOnPtsCondition π J y V)
    {l : Fin N} (one : y l = 1) {σ : Ω → Ω} (i : ValuationCondition_2 O σ) {A : F ≃+* F} (hy : ∀ i, A (y i) = y i)
    (h : ∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L F c) = algebraMap L F c') : (∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V) ∧ ValuationCondition_2 V A := by
  have m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V := fun c hc => by simpa using (g.2.2.1 (C ⟨c, hc⟩) 0 l (isHomogeneous_C _ _)).1
  refine ⟨m, valuationLtOne_11 hy (fun c hc => ?_) (fun f r hf => by simpa only [one, one_pow, div_one] using g.2.2.1 f r l hf) g.2.2.2⟩
  obtain ⟨c', a, b⟩ := h c
  rw [b, ← map_sub]
  exact valuationLtOne_8 ir g.2.1.2.1 m (by rw [map_sub, ← a]; exact i _ hc)
theorem coneCondition_15 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → ConeCondition_2 → IdealIsSmoothCondition_2 → ValuationSubringIsDiscreteCondition_4 → NumberFieldIsAlgClosureCondition_3 := by
  intro o existsCastSubmatrix _ ge isUnitDet_2 tt N n d K Ω R _ _ _ _ _ _ _ _ S I I' x x' O σ α β valuationLtOne relativeInequalityAtValuation f f' u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [Nat.cast_mul, map_mul] at u
  have n1 := fun a : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O a)
  replace u := And.intro ((mvPolynomialIdentity O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_right' (n1 _))))) ((mvPolynomialIdentity O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_left' (n1 _)))))
  rcases (o.smoothHypersurfaces_5.2 K).1 (O.comap (algebraMap K Ω)) with e | ⟨v, e⟩
  · have s : ∀ c, σ c = c := fun c => (O.mem_or_inv_mem c).elim (fun a => sub_eq_zero.1 (triv e (i c a))) fun a => inv_injective ((map_inv₀ σ c).symm.trans (sub_eq_zero.1 (triv e (i _ a))))
    exact (PrimesSubCondition.ext (β := .refl R) f.2 (fun c => (h c).1.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).1)).trans
      (PrimesSubCondition.ext (β := .refl R) f'.2 (fun c => (h c).2.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).2)).symm
  have hvImpl : v ∉ S := fun m => (o.smoothHypersurfaces_5.2 K).2 S v m ((mvPolynomialIdentity _).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.2.1), natCast_mem _ _, by
    rw [← e, ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.2.2.2⟩)
  obtain ⟨J, z, l, m, smImpl, hMoveSmoothHypersurfaces, one, fx, t, hz⟩ := existsAdjoinRange o.move o.smoothHypersurfaces_4 o.bGt (fun _ _ a => CardCondition_7.submoduleMemSubring a) valuationLtOne hvImpl f (α := α) (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', subgroupZMod_6, -, one', fx', t', hz'⟩ := existsAdjoinRange o.move o.smoothHypersurfaces_4 o.bGt (fun _ _ a => CardCondition_7.submoduleMemSubring a) relativeInequalityAtValuation hvImpl f' (α := β) (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  rw [← e] at smImpl subgroupZMod_6
  obtain ⟨L, F, _, _, _, _, _, _, _, j, y, y', A, B, hj, ⟨rfl, ty, hA⟩, ⟨rfl, ty', hB⟩, hc, finrankEqSubmodule, fin⟩ := algebraMapIdentity_4 t t' h fx fx'
  have : NumberField L := NumberField.of_module_finite K L
  replace one : y l = 1 := j.injective (one.trans (map_one j).symm)
  replace one' : y' l' = 1 := j.injective (one'.trans (map_one j).symm)
  have natDegreeBound : IsDiscreteValuationRing (O.comap (algebraMap L Ω)) := by
    obtain ⟨w, q⟩ := ((o.smoothHypersurfaces_5.2 L).1 (O.comap (algebraMap L Ω))).resolve_left fun q => (isDiscreteValuationRingNeTop v).2 (by
      rw [← e, IsScalarTower.algebraMap_eq K L Ω, ← ValuationSubring.comap_comap, q]; rfl)
    rw [q]
    exact (isDiscreteValuationRingNeTop w).1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap L Ω))
  obtain ⟨a1, a2, a3⟩ := transitionMapImpl o.sat o.field o.closure o.bGt hj O m smImpl one ty hz
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := transitionMapImpl o.sat o.field o.closure o.bGt hj O m' subgroupZMod_6 one' ty' hz'
  obtain ⟨aevalLeMul, hGenField⟩ := PrimesSubCondition.generalTypeAdjoin o.gen o.field (valuationIdentitySatMap o.toCramerGeneratesSolutionsGlobalData o.toUniformBoundsValuationIffUniformData o.hMap_18) (integralAlgebraicClosureMap o.toCramerGeneratesSolutionsGlobalData o.toUniformBoundsValuationIffUniformData) existsCastSubmatrix m hMoveSmoothHypersurfaces (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨V, g⟩ := ge N n d L F _ π _ y natDegreeBound ir a1 a2 a3
  obtain ⟨V', g'⟩ := ge N n d L F _ π _ y' natDegreeBound ir b1Impl b2Impl b3Impl
  obtain rfl := isUnitDet_2 N n d L F _ π _ y natDegreeBound ir a1 a2 a3 d _ y' V V' b1Impl b2Impl b3Impl aevalLeMul hGenField g g'
  obtain ⟨rangeIff_2, iA⟩ := PrimesSubCondition.algebraicIndependentIdentity ir g one i hA fun c => (hc c).imp fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨-, iMemRules⟩ := PrimesSubCondition.algebraicIndependentIdentity ir g' one' i hB fun c => (hc c).imp fun _ a => ⟨a.1, a.2.2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  refine fin (tt F V _ _ _ g.1 g.2.1 ((hc π).elim fun c a => A.symm_apply_eq.2 (a.2.2.trans a.2.1.symm)) (isHomogeneousEqEval iA iMemRules) finrankEqSubmodule
    ((mvPolynomialIdentity V).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.1.1), natCast_mem _ _, ?_⟩))
  rw [← map_natCast (algebraMap L F), ← map_inv₀]
  exact rangeIff_2 _ (by rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.1.2.2)
end ProjectiveVarieties.B
