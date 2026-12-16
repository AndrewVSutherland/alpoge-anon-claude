import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap4
import P.ShafarevichVarieties.RegularPluriforms.FieldRangeEqTopTopUnique
import P.ShafarevichVarieties.DerivationsAtValuations.ValuationIdentitySatMap
import P.ShafarevichVarieties.DerivationsAtValuations.IntegralAlgebraicClosureMap
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.D
open MvPolynomial IntermediateField Set Matrix SmoothHypersurfaces ProjectiveVarieties.B ProjectiveVarieties.B.PrimesSubCondition BirationalCase
namespace PrimesIntegralIdentityCondition
variable {K Ω R : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] {N n d : ℕ}
theorem trdegEqCardinal (h : Algebra.trdeg Ω R = n) : ∃ w : Fin n → R, IsTranscendenceBasis Ω w := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis Ω R
  obtain ⟨e⟩ : Nonempty (Fin n ≃ s) := Cardinal.eq.1 ((Cardinal.mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b⟩
theorem mvPolynomialIffAeval (submoduleInProof_8 : IdealMoveCondition) (matrixInProof_8 : IdealMoveCondition_2) (lw : W.ModelCondition) {T : Finset K} {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} (valuationLtOne : SummandCompactnessTheory.IsSmoothIsSaturatedCondition n d T I) {O : ValuationSubring K} (hT : ∀ t ∈ T, t ∈ O)
    {x : Fin N → R} (f : IsFunctionField (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (AddSubmonoidSubmoduleCarrier N K)) (z : Fin N → R) (l : Fin N), IdealMvPolynomialCutMoveData n d 0 0 J ∧ SmoothCase.IsSmooth n (J.comap (MvPolynomial.map O.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField J x → GT.GeneralType K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, smImpl⟩ := valuationLtOne.2.2.2 O hT
  have m := (matrixInProof_8 N n 0 0 K I g).2 d ⟨valuationLtOne.2.1, valuationLtOne.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (valuationLtOne.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (submoduleInProof_8 N K I g).1, ← mul_inv_cancel g, ← (submoduleInProof_8 N K I g).2.2.1, (submoduleInProof_8 N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := valuationStrictBound submoduleInProof_8 f
  replace k := totalDegreeEqAeval (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 valuationLtOne.1).2.2 inferInstance)⟩
  have y0Impl : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, smImpl, fun R _ _ x f => valuationLtOne.2.2.1 R _ (valuationStrictBound submoduleInProof_8 f), inv_mul_cancel₀ y0Impl, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [CardCondition_7.submoduleMemSubring hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero y0Impl))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ y0Impl]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem algebraicIndependentIdentity {O : ValuationSubring Ω} {J : Ideal (AddSubmonoidSubmoduleCarrier N O)} {y : Fin N → R} {V : ValuationSubring R} (g : ComapAlgebraMapCondition_4 J y V) {l : Fin N} (one : y l = 1)
    {σ : Ω → Ω} (i : ValuationCondition_2 O σ) {α : R ≃+* R} (hy : ∀ i, α (y i) = y i) (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) :
    (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap Ω R c)) ∧ ∀ w ∈ V, V.valuation (α w - w) < 1 := by
  obtain ⟨e, a, b⟩ := g
  have m : ∀ c, algebraMap Ω R c ∈ V ↔ c ∈ O := fun c => by rw [← e]; rfl
  replace a := fun f r hf => a f r l hf
  simp only [one, one_pow, div_one] at a
  have u : ∀ (f : AddSubmonoidSubmoduleCarrier N O) r, f.IsHomogeneous r → f ∉ formallySmoothIsLocalRing J → V.valuation (aeval y (MvPolynomial.map O.subtype f)) = 1 := fun f r p q =>
    ((V.valuation_le_one_iff _).2 (a f r p).1).eq_of_not_lt fun s => q ((a f r p).2.1 s)
  refine ⟨fun w => ?_, valuationLtOne_11 hy (fun c hc => ?_) a fun w hw => ?_⟩
  · obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
    exact ⟨c, by rw [map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one]⟩
  · have s := i c hc
    rw [h, ← map_sub]
    refine ((V.valuation_le_one_iff _).2 ((m _).2 ((O.valuation_le_one_iff _).1 s.le))).lt_of_ne fun z => s.ne ?_
    obtain ⟨z0, z1Impl, z2Impl⟩ := (mvPolynomialIdentity V).1 z
    rw [← map_inv₀] at z2Impl
    exact (mvPolynomialIdentity O).2 ⟨fun t => z0 (by rw [t, map_zero]), (m _).1 z1Impl, (m _).1 z2Impl⟩
  obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
  rw [← V.valuation_le_one_iff, map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one, V.valuation_le_one_iff, m] at hw
  refine ⟨C ⟨c, hw⟩ * f, g, r, p.C_mul _, q, q', ?_⟩
  rw [map_mul, map_mul, map_C, aeval_C, mul_div_assoc]
  rfl
end PrimesIntegralIdentityCondition
open PrimesIntegralIdentityCondition in
theorem charZeroCharZeroOfInjectiveAlgebra_24 : IdealIdentitySummandData → BirationalCaseIsFunctionField → DerivationBirationalCaseCondition → CharZeroValuationSubringCondition_22 → ValuationSubringValuationCondition_5 → CharZeroIsAlgClosureCondition_3 := by
  intro o ga caImpl arithmeticActionDistBound tt N n d K Ω R _ _ _ _ _ _ _ _ T I I' x x' O σ α β valuationLtOne relativeInequalityAtValuation f f' hT u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨J, z, l, m, smImpl, hMoveSmoothHypersurfaces, one, fx, t, hz⟩ := mvPolynomialIffAeval o.move o.smoothHypersurfaces_4 o.bGt valuationLtOne (O := O.comap (algebraMap K Ω)) hT f (α := α)
    (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', subgroupZMod_6, -, one', fx', t', hz'⟩ := mvPolynomialIffAeval o.move o.smoothHypersurfaces_4 o.bGt relativeInequalityAtValuation (O := O.comap (algebraMap K Ω)) hT f' (α := β)
    (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  obtain ⟨a1, a2, a3⟩ := transitionMapImpl (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.bGt (fun _ => rfl) O m smImpl one t hz
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := transitionMapImpl (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.bGt (fun _ => rfl) O m' subgroupZMod_6 one' t' hz'
  rw [show O.comap (algebraMap Ω Ω) = O from ValuationSubring.ext _ _ fun _ => Iff.rfl] at a2 b2Impl
  obtain ⟨aevalLeMul, hGenField⟩ := PrimesSubCondition.generalTypeAdjoin o.gen o.field (valuationIdentitySatMap o.toCramerGeneratesSolutionsGlobalData o.toUniformBoundsValuationIffUniformData o.hMap_18) (integralAlgebraicClosureMap o.toCramerGeneratesSolutionsGlobalData o.toUniformBoundsValuationIffUniformData) o.effectiveInProof m hMoveSmoothHypersurfaces
    (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨w, hw⟩ := trdegEqCardinal aevalLeMul
  obtain ⟨D, hD⟩ := (o.vEqZero Ω R (CardCondition_7.intermediateFieldEqTop_2 a3.2) (Fin n) w hw).1.exists
  obtain ⟨V, g⟩ := ga N n d 0 0 Ω O _ a1 a2 R z a3
  obtain ⟨V', g'⟩ := ga N n d 0 0 Ω O _ b1Impl b2Impl R z' b3Impl
  obtain ⟨v, iA⟩ := algebraicIndependentIdentity g one i fx fun c => (h c).1
  obtain ⟨v', iMemRules⟩ := algebraicIndependentIdentity g' one' i fx' fun c => (h c).2
  obtain rfl : V = V' := arithmeticActionDistBound n Ω R O (fun b => cond b V V') w D hD hGenField fun b => by
    cases b
    exacts [⟨g'.1, caImpl N n d 0 0 Ω O _ b1Impl b2Impl R z' V' w D b3Impl g' hD, v'⟩, ⟨g.1, caImpl N n d 0 0 Ω O _ a1 a2 R z V w D a3 g hD, v⟩]
  obtain ⟨u0, -, primrecGtUnpair⟩ := (mvPolynomialIdentity O).1 u
  have e := tt Ω R V (AlgEquiv.ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)) _ v (isHomogeneousEqEval iA iMemRules) pow_card_eq_one' (by
    rw [← map_natCast (algebraMap Ω R)]
    refine (mvPolynomialIdentity V).2 ⟨(map_ne_zero _).2 u0, by rw [map_natCast]; exact natCast_mem _ _, ?_⟩
    rw [← map_inv₀]
    exact g.1.ge primrecGtUnpair)
  exact RingEquiv.ext fun a => (α.symm_apply_eq.1 (AlgEquiv.congr_fun e a)).symm
end ProjectiveVarieties.D
