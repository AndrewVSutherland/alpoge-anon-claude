import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

section adjoinRoot_16

open Polynomial IsLocalRing

def toFunAlgebraMap_7 {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) : M.O →+* Γ.V where
  toFun c := ⟨algebraMap M.O M.K c, Γ.base c⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def toFunAdjoinRoot {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) {h : M.O[X]} {M' : ModelInProof}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) : Γ.V →+* W where
  toFun f := ⟨i (AdjoinRoot.of _ f.1), (hW f.1).2 f.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem isLocalHomInProof_4 {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) {h : M.O[X]} {M' : ModelInProof}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) :
    IsLocalHom (toFunAdjoinRoot Γ i W hW) := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨u, hu⟩ := hf
  let ι : M.K →+* M'.K := i.toRingHom.comp (AdjoinRoot.of (h.map (algebraMap M.O M.K)))
  have h1 : ι f.1 * (u⁻¹ : Wˣ).1.1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at this
    exact this
  have rEqZero : f.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ι f.1⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact (u⁻¹ : Wˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, (hW _).1 h2⟩, by ext; simp [rEqZero]⟩

theorem adjoinRootMemW {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) {h : M.O[X]} {M' : ModelInProof}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (hmonImpl : h.Monic) :
    i (AdjoinRoot.root _) ∈ W := by
  have hint : IsIntegral W (i (AdjoinRoot.root (h.map (algebraMap M.O M.K)))) := by
    refine ⟨h.map ((toFunAdjoinRoot Γ i W hW).comp (toFunAlgebraMap_7 Γ)), hmonImpl.map _, ?_⟩
    rw [eval₂_map]
    have e1 := hom_eval₂ h ((AdjoinRoot.of (h.map (algebraMap M.O M.K))).comp
      (algebraMap M.O M.K)) i.toRingHom (AdjoinRoot.root _)
    rw [← eval₂_map, AdjoinRoot.eval₂_root, map_zero] at e1
    exact e1.symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem algebraMapMemW_4 {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) {h : M.O[X]} {M' : ModelInProof}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (hmonImpl : h.Monic)
    (a : M'.O) : algebraMap M'.O M'.K a ∈ W := by
  obtain ⟨b, rfl⟩ := e.surjective a
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    change ((algebraMap M'.O M'.K).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ W
    rw [hom_eval₂, eval₂_eq_sum_range]
    refine sum_mem fun k _ => mul_mem ?_ (pow_mem ?_ _)
    · change algebraMap _ M'.K (e (AdjoinRoot.of h _)) ∈ W
      rw [he]
      exact (hW _).2 (Γ.base _)
    · change algebraMap _ M'.K (e (AdjoinRoot.root h)) ∈ W
      rw [hr]
      exact adjoinRootMemW Γ i W hW hmonImpl

def algebraMapCodRestrict_3 {M' : ModelInProof} (W : ValuationSubring M'.K)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : M'.O →+* W :=
  (algebraMap M'.O M'.K).codRestrict W hb

end adjoinRoot_16

section adjoinRoot_19

open Polynomial IsLocalRing

theorem isLocalHomInProof_5 {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) {h : M.O[X]} {M' : ModelInProof}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : IsLocalHom (algebraMapCodRestrict_3 W hb) := by
  have := isLocalHomInProof_4 Γ i W hW
  refine ((IsLocalRing.local_hom_TFAE _).out 4 1).mp ?_
  rw [← hmax, Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h1 : algebraMapCodRestrict_3 W hb (((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) m) =
      toFunAdjoinRoot Γ i W hW (toFunAlgebraMap_7 Γ m) := Subtype.ext (he m)
  rw [h1]
  intro hu
  have h2 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
  have h3 : Γ.ρ (toFunAlgebraMap_7 Γ m) = 0 := by
    rw [show toFunAlgebraMap_7 Γ m = ⟨_, Γ.base m⟩ from rfl, Γ.const,
      (residue_eq_zero_iff _).2 hm, map_zero]
  rw [h3] at h2
  exact not_isUnit_zero h2

theorem transcendentalResidue {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) {h : M.O[X]} {M' : ModelInProof}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmonImpl : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) [Algebra M'.AlgebraicClosureMvPolynomialCarrier (ResidueField W)]
    (halg : ∀ a : M'.O, algebraMap M'.AlgebraicClosureMvPolynomialCarrier (ResidueField W) (residue M'.O a) = residue W ⟨_, hb a⟩)
    (z : Γ.V) (htrImpl : Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ z)) :
    Transcendental M'.AlgebraicClosureMvPolynomialCarrier (residue W (toFunAdjoinRoot Γ i W hW z)) := by
  have := isLocalHomInProof_4 Γ i W hW
  let g : M.O →+* M'.O := (e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 3 1).mp (le_of_eq hmax)
  letI : Algebra M.AlgebraicClosureMvPolynomialCarrier M'.AlgebraicClosureMvPolynomialCarrier := (ResidueField.map g).toAlgebra
  letI : Algebra M.AlgebraicClosureMvPolynomialCarrier (ResidueField W) :=
    ((algebraMap M'.AlgebraicClosureMvPolynomialCarrier (ResidueField W)).comp (algebraMap M.AlgebraicClosureMvPolynomialCarrier M'.AlgebraicClosureMvPolynomialCarrier)).toAlgebra
  have : IsScalarTower M.AlgebraicClosureMvPolynomialCarrier M'.AlgebraicClosureMvPolynomialCarrier (ResidueField W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral M.AlgebraicClosureMvPolynomialCarrier (residue M'.O (e (AdjoinRoot.root h))) := by
    refine ⟨h.map (residue M.O), hmonImpl.map _, ?_⟩
    rw [eval₂_map]
    have h1 : (algebraMap M.AlgebraicClosureMvPolynomialCarrier M'.AlgebraicClosureMvPolynomialCarrier).comp (residue M.O) = (residue M'.O).comp g :=
      ResidueField.map_comp_residue g
    rw [h1]
    have h2 := hom_eval₂ h (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
      (AdjoinRoot.root h)
    rw [AdjoinRoot.eval₂_root, map_zero] at h2
    exact h2.symm
  have : Algebra.IsIntegral M.AlgebraicClosureMvPolynomialCarrier M'.AlgebraicClosureMvPolynomialCarrier := ⟨fun y => by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : residue M'.O (e (AdjoinRoot.mk h p)) ∈
          Algebra.adjoin M.AlgebraicClosureMvPolynomialCarrier {residue M'.O (e (AdjoinRoot.root h))} := by
        have h3 := hom_eval₂ p (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
          (AdjoinRoot.root h)
        rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
        change ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ _
        rw [h3]
        have h4 : ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)).comp (AdjoinRoot.of h) =
            (algebraMap M.AlgebraicClosureMvPolynomialCarrier M'.AlgebraicClosureMvPolynomialCarrier).comp (residue M.O) := (ResidueField.map_comp_residue g).symm
        rw [h4, ← eval₂_map, ← aeval_def]
        exact aeval_mem_adjoin_singleton _ _
      exact adjoin_le_integralClosure ht hmem⟩
  refine Transcendental.extendScalars_of_isIntegral (R := M.AlgebraicClosureMvPolynomialCarrier) M'.AlgebraicClosureMvPolynomialCarrier ?_
  have hkerImpl : RingHom.ker Γ.ρ ≤ RingHom.ker ((residue W).comp (toFunAdjoinRoot Γ i W hW)) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h5 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
    rw [hf] at h5
    exact not_isUnit_zero h5
  let castAddEqEval : Γ.L →+* ResidueField W := (Γ.ρ.liftOfSurjective Γ.gEqInl) ⟨_, hkerImpl⟩
  have hψ : ∀ f, castAddEqEval (Γ.ρ f) = residue W (toFunAdjoinRoot Γ i W hW f) :=
    fun f => RingHom.liftOfSurjective_comp_apply _ Γ.gEqInl ⟨_, hkerImpl⟩ f
  let ψ : Γ.L →ₐ[M.AlgebraicClosureMvPolynomialCarrier] ResidueField W :=
    { castAddEqEval with
      commutes' := fun r => by
        obtain ⟨m, rfl⟩ := residue_surjective r
        change castAddEqEval (algebraMap M.AlgebraicClosureMvPolynomialCarrier Γ.L (residue M.O m)) =
          algebraMap M'.AlgebraicClosureMvPolynomialCarrier (ResidueField W) (ResidueField.map g (residue M.O m))
        rw [← Γ.const m, hψ, ResidueField.map_residue, halg]
        congr 1
        exact Subtype.ext (he m).symm }
  have h6Impl : residue W (toFunAdjoinRoot Γ i W hW z) = ψ (Γ.ρ z) := (hψ z).symm
  rw [Transcendental, h6Impl, isAlgebraic_algHom_iff ψ castAddEqEval.injective]
  exact htrImpl

end adjoinRoot_19

section adjoinRoot_18

open Polynomial IsLocalRing

def letIResidueField {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) {h : M.O[X]} {M' : ModelInProof}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (hmonImpl : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hch : ∀ c ∈ M.valuationConditionIff, (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1),
      i (AdjoinRoot.of _ c.2)) ∈ M'.valuationConditionIff) : ModelValuationSubringFieldAdjoinData M' :=
  have hb := algebraMapMemW_4 Γ i W hW e he hr hmonImpl
  have := isLocalHomInProof_5 Γ i W hW e he hmax hb
  letI : Algebra M'.AlgebraicClosureMvPolynomialCarrier (ResidueField W) := (ResidueField.map (algebraMapCodRestrict_3 W hb)).toAlgebra
  { V := W
    L := ResidueField W
    ρ := residue W
    gEqInl := residue_surjective
    base := hb
    const := fun a => (ResidueField.map_residue (algebraMapCodRestrict_3 W hb) a).symm
    specIdentity := by
      obtain ⟨c, hc, hcVImpl, z, hz, htrImpl⟩ := Γ.specIdentity
      let S : Subalgebra M'.O M'.K := { W.toSubring with algebraMap_mem' := hb }
      refine ⟨_, hch c hc, fun x hx => ?_, toFunAdjoinRoot Γ i W hW z, ?_,
        transcendentalResidue Γ i W hW e he hmonImpl hmax hb
          (fun a => ResidueField.map_residue _ a) z htrImpl⟩
      · refine Algebra.adjoin_le (S := S) ?_ hx
        rintro _ ⟨f, hf, rfl⟩
        exact (hW f).2 (hcVImpl hf)
      · change i (AdjoinRoot.of _ z.1) = i (AdjoinRoot.of _ c.2)
        rw [hz] }

end adjoinRoot_18

theorem isLocalRingMaximalIdeal_2 : ModelConditionFilterCondition := by
  intro _ isTranscendenceBasisInProof_37 hMC hOne M Γ h hmonImpl hirr
  obtain ⟨M', e, i, he, hr, hch⟩ := hMC M h hmonImpl hirr
  obtain ⟨_, _, _, hMaxEqDivNonneg, _⟩ := isTranscendenceBasisInProof_37 M.O M.F h hmonImpl hirr
  have hmax : (IsLocalRing.maximalIdeal M.O).map
      ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) = IsLocalRing.maximalIdeal M'.O := by
    rw [← Ideal.map_map, hMaxEqDivNonneg,
      ← IsLocalRing.maximalIdeal_comap (e : AdjoinRoot h →+* M'.O)]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  refine ⟨M'.K, inferInstance, i, fun W W' hW hW' => ?_⟩
  have hV := hOne M' (letIResidueField Γ i W hW e he hr hmonImpl hmax hch)
    (letIResidueField Γ i W' hW' e he hr hmonImpl hmax hch)
  simpa only [letIResidueField] using hV

end Arithmetic.SmoothCurve
