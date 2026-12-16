import P.FunctionFieldValuations.ProperModelCharts.HomExtOfCompEq
import P.FunctionFieldValuations.ProperModelCharts.Ring

noncomputable section
namespace Arithmetic.FunctionFieldValuations.HomExtLimitsTheory
open AlgebraicFunctionFields.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → valuationSubringInProof K L} {d : Derivation K L L} {k : ℕ}
  {A : GenIndexLocRedData Q d k} (S : SpaceImpl A)

theorem specIdentity : spec S.X.ι ≫ S.X.X.fromSpecStalk (genericPoint S.X.X) ≫ S.π =
    spec (algebraMap K L) ≫ spec S.T.ι ≫ S.T.X.fromSpecStalk (genericPoint S.T.X) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec S.T.X).specializes (y := S.π (genericPoint S.X.X)) trivial)]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  have := S.compat (genericPoint S.X.X) a
  simpa [RingHom.algebraMap_toAlgebra] using this

theorem iffDivNeZeroIffMulMem {O : Subring L} {x y : L} (h : SubringCondition_4 O (x / y)) : SubringCondition_4 O x ↔ SubringCondition_4 O y := by
  obtain ⟨x0, y0Impl⟩ := div_ne_zero_iff.1 h.1
  refine ⟨fun u => ⟨y0Impl, ?_, ?_⟩, fun u => ⟨x0, ?_, ?_⟩⟩
  · convert mul_mem h.2.2 u.2.1 using 1; field_simp
  · convert mul_mem h.2.1 u.2.2 using 1; field_simp
  · convert mul_mem h.2.1 u.2.1 using 1; field_simp
  · convert mul_mem h.2.2 u.2.2 using 1; field_simp

section
variable {Δ : BaseRedAlgebraMapOnFunData K L m} {R : Subring K} {E : Type} [Field E]

theorem specIdentity_35 {M : Type} [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : ModelValuationSubringFieldAdjoinData Δ R Q E P)
    (g : Δ.ValuationCondition R Q d k) {Z T : Scheme.{0}} [Z.IsSeparated] (π : Z ⟶ T) (a : Spec (.of R) ⟶ T) [Mono a]
    (u : ∀ b, Spec (.of (Δ.ring R b)) ⟶ Z) (uo : ∀ b, IsOpenImmersion (u b))
    (inlInrSubmodule : ∀ b b', spec (Subring.subtype _) ≫ u b = spec (Subring.subtype _) ≫ u b')
    (sq : ∀ b, u b ≫ π = spec (algebraMap _ _) ≫ a) (cover : ∀ y, π y ∈ Set.range a → ∃ b q, u b q = y) :
    ∃ w : ∀ b, Spec (.of (ring φ b)) ⟶ pullback π (spec φ.ψ ≫ a), MvPolynomialSubmoduleSubgroupData _ w ∧
      (∀ b, w b ≫ pullback.fst _ _ = spec (finrankBound φ b) ≫ u b) ∧ ∀ b, w b ≫ pullback.snd _ _ = spec (isIntegralToSubring φ b) := by
  let t := spec φ.ψ ≫ a
  have pb : ∀ b, IsPullback (spec (isIntegralToSubring φ b)) (spec (finrankBound φ b)) t (u b ≫ π) := fun b => by
    rw [sq]
    simpa only [Category.comp_id] using (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushoutCommRingCat φ b)).paste_vert
      (.of_vert_isIso_mono (f := a) ⟨(Category.id_comp _).symm⟩)
  have ex : ∀ b, ∃ w : Spec (.of (ring φ b)) ⟶ pullback π t, w ≫ pullback.fst _ _ = spec (finrankBound φ b) ≫ u b ∧
      w ≫ pullback.snd _ _ = spec (isIntegralToSubring φ b) := fun b => ⟨pullback.lift (spec (finrankBound φ b) ≫ u b) (spec (isIntegralToSubring φ b))
        (by rw [Category.assoc, (pb b).w]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  choose w w1Impl w2Impl using ex
  have finrankEqSubmodule : ∀ b, IsPullback (w b) (spec (finrankBound φ b)) (pullback.fst π t) (u b) := fun b =>
    .of_right (by rw [w2Impl]; exact pb b) (w1Impl b) (IsPullback.of_hasPullback π t).flip
  obtain ⟨D, i, inj, hi⟩ := finrankEqWithTop φ g
  have agree : ∀ b b', spec (i b) ≫ u b = spec (i b') ≫ u b' := fun b b' => hom_ext_of_comp_eq _ inj (by
    have : ∀ b, ((RingHom.fst _ _).comp D.subtype).comp (i b) = Subring.subtype _ := fun b =>
      RingHom.ext fun y => congrArg Prod.fst (hi b y)
    rw [← Category.assoc, ← Category.assoc, specIdentity_6, specIdentity_6, this, this, inlInrSubmodule b b'])
  have evalEqFderiv : MvPolynomialSubmoduleSubgroupData (pullback π t) w := by
    refine ⟨fun b => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (finrankEqSubmodule b).flip (uo b), fun y => ?_,
      fun b b' => pullback.hom_ext ?_ ?_⟩
    · obtain ⟨b, q, hq⟩ := cover (pullback.fst π t y) (by
        rw [← Scheme.Hom.comp_apply, pullback.condition]
        exact ⟨(pullback.snd π t ≫ spec φ.ψ) y, by rw [← Scheme.Hom.comp_apply, Category.assoc]⟩)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (finrankEqSubmodule b) y q hq.symm
      exact ⟨b, z, hz⟩
    · have : ∀ b, (ring φ b).subtype.comp (finrankBound φ b) = ((RingHom.snd _ _).comp D.subtype).comp (i b) := fun b =>
        RingHom.ext fun y => (congrArg Prod.snd (hi b y)).symm
      rw [Category.assoc, Category.assoc, w1Impl, w1Impl, ← Category.assoc, ← Category.assoc, specIdentity_6, specIdentity_6, this, this,
        ← specIdentity_6 (i b), ← specIdentity_6 (i b'), Category.assoc, Category.assoc, agree b b']
    · rw [Category.assoc, Category.assoc, w2Impl, w2Impl, specIdentity_6, specIdentity_6, subtypeEqAlgebraMap_2, subtypeEqAlgebraMap_2]
  exact ⟨w, evalEqFderiv, w1Impl, w2Impl⟩

theorem finrankBoundIffToSubring {C : SmoothCurve E} {P : Set (ValuationSubring C.field)} (φ : ModelValuationSubringFieldAdjoinData Δ R Q E P) (b : Bool)
    (c : Spec (.of (ring φ b)) ⟶ C.X) [IsOpenImmersion c]
    (cg : C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ c) (q : PrimeSpectrum (ring φ b))
    {ch : EtaleCoordinates K L m} (hch : ch ∈ Δ.valuationConditionIff b) (h z : Δ.ring R b) (hh : h.1 = ch.val ch.h) (hz : z.1 = ch.existsMvPolynomialAeval_2 Q)
    (hr : finrankBound φ b h ∉ q.asIdeal) : finrankBound φ b z ∈ q.asIdeal ↔ ∃ O ∈ P, O.toSubring = localRing (c q) := by
  obtain ⟨-, l, hl⟩ := submoduleSubfield_10.dimensionInProof_2 E C
  have val := specIdentityRange.asIdealMembership_4 _ c (𝟙 _) (by rw [Category.comp_id, cg]) (c q) q rfl _ (hl (c q)).1
  have hx : ∀ y : C.field, y ∈ subringInProof_23 (⊤ : Subring E) y := fun y =>
    subringIffIsIntegral.2 (isIntegral_algebraMap (x := (⟨y, genMembership rfl⟩ : gen (⊤ : Subring E) {y})))
  have mk := φ.marks b ch hch h z (l (c q)).1 hh hz (l (c q)).2 (val ⟨_, hx _⟩).1
    (le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (val (finrankBound φ b h)).1)
      (not_lt.1 fun n => hr ((val (finrankBound φ b h)).2.2 n)))
  refine ((val (finrankBound φ b z)).2.trans mk).trans ⟨fun o => ⟨_, o, (hl _).1⟩, fun ⟨O, o, e⟩ => ?_⟩
  rwa [ValuationSubring.toSubring_injective ((hl _).1.trans e.symm)]

end

end HomExtLimitsTheory
open HomExtLimitsTheory CategoryTheory AlgebraicGeometry SmoothCurve Limits

theorem chartElimMono (_ : ProjectiveData_3) : CharZeroSmoothCurveCondition := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _ j hj E _ _ C P f φ hf
  obtain ⟨hV, hU, hπ⟩ := S.chartImpl j hj
  obtain ⟨a, maximalSubsetQ, ar, elimMono, -⟩ := isOpenImmersionIffAsIdeal S.T hV
  choose u uo algebraMapInProof_10 inlInrSubmodule mvPolynomialEqDet using fun b => isOpenImmersionIffAsIdeal S.X (hU b)
  have := embedInProof S.T.b
  have := embedInProof S.X.b
  have := embedInProof C.hom
  let t := spec φ.ψ ≫ a
  have := embedInProof (pullback.snd S.π t)
  have sq : ∀ b, u b ≫ S.π = spec (algebraMap _ _) ≫ a := fun b =>
    hom_ext_of_comp_eq (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% inlInrSubmodule, specIdentity, ← elimMono, ← Category.assoc, ← Category.assoc, specIdentity_6, specIdentity_6]; rfl)
  obtain ⟨w, evalEqFderiv, w1Impl, w2Impl⟩ := specIdentity_35 φ (A.good j hj) S.π a u uo (fun b b' => (inlInrSubmodule b).trans (inlInrSubmodule b').symm) sq
    fun y h => by
      have : y ∈ S.π ⁻¹ᵁ S.V j := ar.le h
      rw [hπ] at this
      exact this.elim (fun h => ⟨false, (algebraMapInProof_10 false).ge h⟩) fun h => ⟨true, (algebraMapInProof_10 true).ge h⟩
  obtain ⟨c, hc, cg⟩ := specIdentity_16 C φ.x φ.tr
  obtain ⟨e, he⟩ := hc.topEqAlg evalEqFderiv
  refine ⟨t, e.hom ≫ pullback.fst _ _, ?_, fun p => ?_⟩
  · have : e.hom ≫ pullback.snd _ _ = C.hom := hc.ext fun b => hom_ext_of_comp_eq (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% he, w2Impl, ← reassoc_of% cg, provedInProof_2.fromSpecStalkEqSpec, specIdentity_6, subtypeEqAlgebraMap_2])
    exact .of_iso_pullback ⟨by rw [← this, Category.assoc, Category.assoc, pullback.condition]⟩ e rfl this
  obtain ⟨b, q, rfl⟩ := hc.cover p
  have := hc.isOpen b
  have e1 : (e.hom ≫ pullback.fst _ _) (c b q) = u b (PrimeSpectrum.comap (finrankBound φ b) q) := by
    rw [← Scheme.Hom.comp_apply, reassoc_of% he, w1Impl]; rfl
  obtain ⟨ch, hch, h, z, hh, hz, hr, le⟩ := exists_etaleChart (A.good j hj) b _ (PrimeSpectrum.comap (finrankBound φ b) q).2.ne_top
  have un := hf j hj b ch hch _ (le _ (((hU b).2.2.2 _).1 ((algebraMapInProof_10 b).le ⟨_, rfl⟩)) ((mvPolynomialEqDet b _ h).2 hr).2.2)
  rw [one_mul] at un
  rw [e1, ← valuationIffCoeff, iffDivNeZeroIffMulMem (y := ch.existsMvPolynomialAeval_2 Q) un, ← hz, mvPolynomialEqDet, not_not]
  exact finrankBoundIffToSubring φ b (c b) (cg b) q hch h z hh hz hr

end Arithmetic.FunctionFieldValuations
