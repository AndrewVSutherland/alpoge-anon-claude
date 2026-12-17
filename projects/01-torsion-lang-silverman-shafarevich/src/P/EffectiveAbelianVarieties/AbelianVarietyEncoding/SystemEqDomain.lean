import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Cover
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.EvalEqN
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.SpaceNeZero
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.KeyIntermediateField

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix GaloisIsCommMonObjOfIsProperOfTheory

open CategoryTheory in
private theorem xIdentityEqSpecMap_3 {K : snocLast} (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) :
    ∃ φ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) →* Module.End ℤ (Pt A (e.comp (algebraMap K AlgebraicNumbers))),
      ∀ σ P, (φ σ P).xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2 :=
  ⟨{ toFun σ := (Pt.map A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => AllData.Pt.ext (A := ThetaConstants.repEqZero.comapIffValuation A) (by
       change AllData.specMapImpl (RingHom.id ℂ) ≫ P.xIdentity_2 = _
       simp [AllData.specMapImpl]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => AllData.Pt.ext (A := ThetaConstants.repEqZero.comapIffValuation A) (by
       change AllData.specMapImpl ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.xIdentity_2 =
         AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ AllData.specMapImpl (τ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2
       simp [AllData.specMapImpl]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem xIdentityEqSpecMap_4 (K : snocLast) [NumberField K] {e : AlgebraicNumbers →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : ChartsAndUniformization.DimFinrankCondition e Λ f) (intermediateFieldAlgebraicNumbers : ∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : OverSpecGrpGaloisData K) (F : AlgebraicNumbersChartOpensComplex A e g) (c : MatrixLinearIndependentCondition A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, IdealSpanCondition e y (f z) → ∃ P, Pt.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : MatrixMvPolynomialMatrixZeroLocus A) y z, Pt.map A e rfl P = F.exp (T z) → (c.AevalIdentityCondition P.xIdentity_2 y ↔ IdealSpanCondition e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z', (F.exp (T z')).xIdentity_2 = specMapImpl σ ≫ (F.exp (T z)).xIdentity_2 →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.rangeIdentity_10 K fun σ hσ => by
    let τ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine existsFinrankBoundLaw tor (intermediateFieldAlgebraicNumbers τ).2 (fun w => ?_) (intermediateFieldAlgebraicNumbers τ).1
    obtain ⟨z, a, q⟩ := (intermediateFieldAlgebraicNumbers τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (ChartsAndUniformization.cNeZero_2 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((algebraMapAlgebraicNumbers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.aMemIntermediateField z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound c (algebraMap K AlgebraicNumbers) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := ChartsAndUniformization.injectiveTensorProduct B e ((AllData.Pt.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map c σ (hu.co z)
    obtain ⟨a, ha⟩ := (hu.co z').smul.1 (show c.IsHomogeneousCoordsOf (u z').xIdentity_2 _ from (congrArg (c.IsHomogeneousCoordsOf · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem SpacePtsConditionCondition.IsAdmissibleImpl.systemEqDomain {K : snocLast} [NumberField K] {g k m n q R : ℕ} {c : SpacePtsConditionCondition g k m} {ζ : AlgebraicNumbers}
    (v : c.IsAdmissibleImpl K n) (valuationBound_2 : c.AtTopMeasureCondition ζ q R) {e : AlgebraicNumbers →+* ℂ} (he : e ζ = ex (1 / (denseInProof_2 g k : ℂ) ^ 2)) :
    ∃ (A : OverSpecGrpGaloisData K) (F : AlgebraicNumbersChartOpensComplex A e g) (Y : SubgroupRingAutCoverCoverData g q m _ _),
      c.DenMinpolyCondition A ∧ F.IsThetaGenEvalIdentityActionData Y ∧ Y.ValueCondition e c := by
  have k₀ := v.ne_zero
  have M₀ : denseInProof_2 g k ≠ 0 := by
    unfold denseInProof_2 denseInProof
    positivity
  obtain ⟨Ω, κ, mvPowerSeriesPderiv, infinitePlaceInProof, table⟩ := valuationBound_2.table.evalEqN M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : nNeValuation (denseInProof_2 g k) (up (0 : toLexInProof (Fin g) (16 * k * denseInProof_2 g k))) = 0 :=
    (congrArg _ valueEqZero_40).trans (smul_zero _)
  have hy (b) : ExplicitAbelianVarieties.intermediateFieldInProof_3 8 Ω b = κ * e (c.intermediateFieldInProof_3 b) := by
    obtain ⟨b', q⟩ := existsMulLtMulOfPosLeftBotLt (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, valuationIdentityEqIntermediate mvPowerSeriesPderiv, algebraicIndependentEqZero, symEqZero, zero_add, wittVectorIdentity b', q,
      show weierstrassPIdentity ((2 * k) • up b) = (2 * k) • weierstrassPIdentity (up b) from map_nsmul (mkInProof g) _ _, ExplicitAbelianVarieties.intermediateFieldInProof_3, wittVectorIdentity]
    simp only [Complex.ofReal_zero, mul_zero, oneIdentity, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotientAddGroupMk mvPowerSeriesPderiv k₀ (L := c.iffLinearIndependentSubmodule) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existsIsAlgebraic_2 infinitePlaceInProof M₀ (dvd_mul_right _ _) (fun b => by
    rw [show ExplicitAbelianVarieties.intermediateFieldInProof_3 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinitePlaceInProof]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.genInProof.trans (by
      simp only [c.iffCastNeZeroSym k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.existsIsThetaCastSmulEqNsmul
  have cone := @h.sumIff _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  have mvPolynomialEqZero_2 : IdealSpanCondition e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, aMemIntermediateField, coord, conj⟩ := xIdentityEqSpecMap_4 K tor
    fun σ => ⟨mvPolynomialEqZero_2.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.mvPolynomialDistinct.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.mvPolynomialDistinct.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have gEqInl : Function.Surjective j := F.parameterExp.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans valuationBound_2.dvd
  have exponent (l) : j (q • weierstrassPIdentity l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := polynomialIdentity (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show up (0 : toLexInProof (Fin g) k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, valuationBound_2.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (mkInProof g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := UniformlyEncardCondition.actionNeZero mvPowerSeriesPderiv (left_ne_zero_of_mul (hr ▸ k₀)) j gEqInl (fun a ha => X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.AddSubmonoidModelCondition G ↔ X.AddSubmonoidModelCondition G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := xIdentityEqSpecMap_3 A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i => (theta.2 (s.isTheta i)).subsingletonElimInProof σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.genInProof)
      (keyIntermediateField _ _ _ _ X _ (theta.1 (UniformlyEncardCondition.evalIdentity_36 b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 mvPolynomialEqZero_2, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ := conj σ.1 (P a) (P a') ((congrArg Pt.xIdentity_2 q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (mapsToIdentity Ω a) = _ from hb, show f (mapsToIdentity Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have formsImpl (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.formsImpl, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := gEqInl (Pt.map A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (formsImpl y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (formsImpl y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : IdealSpanCondition e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (aMemIntermediateField _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end ExplicitAbelianVarieties
