import P.PadicFrobeniusMethod.FrobeniusDeformations.SubalgebraSubtypeCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.K1MemSetOf

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
section
variable {n l p : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : FlipCondition n A}
theorem constantCoeffDivisibility (f : SubmoduleSystemMatrixCondition 1 A) : X 0 ∣ f - C (constantCoeff f) := X_dvd_iff.2 fun m h => by
  obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp
theorem mvPowerSeriesIdentity_2 {φ₀ : A →+* A} {φ : SubmoduleSystemMatrixCondition 1 A →+* SubmoduleSystemMatrixCondition 1 A} (p0 : p ≠ 0) (h : LiftDerivationConditionCondition p φ₀ φ) : φ₀.comp constantCoeff = constantCoeff.comp φ :=
  RingHom.ext fun f => by
    obtain ⟨g, t⟩ := constantCoeffDivisibility f
    rw [sub_eq_iff_eq_add.1 t]; simp [h.2.2.1, h.2.2.2, p0]
theorem mulIdentity_639 (h : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → Y j b = 0) : coeffEqSum H μ (X' * Y) = coeffEqSum H μ X' * coeffEqSum H μ Y := by
  rw [coeffEqSum, coeffEqSum, coeffEqSum, ← det_mul]
  congr 1; ext a b
  rw [submatrix_apply, mul_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ H.wt i ⬝ᵥ μ = 1})) fun j _ => mul_eq_zero_of_right _ (h j b j.2 b.2), add_zero]
  rfl
theorem pointGtHIdentityGt (τ : A →+* B) : coeffEqSum H μ (G.map τ) = τ (coeffEqSum H μ G) := (τ.map_det _).symm
theorem isUnitInProof_19 {Λ φ} (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : IsRegularIsAdicCompleteCondition p A) (c : CommuteIsHomogeneousCondition φ G₁ G k) (u : submoduleInProof_38 p H μ Λ G₁) (a : IsUnit k.det)
    (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k) (h : IsUnit (coeffEqSum H μ G)) : IsUnit (coeffEqSum H μ G₁) := by
  have z : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → k j b = 0 := fun j b s t => f j b (by have := abs_le.1 (w j); omega)
  have i : IsUnit (coeffEqSum H μ k) := .of_mul_eq_one_right (coeffEqSum H μ k⁻¹) (by
    rw [← mulIdentity_639 z, nonsing_inv_mul _ a, coeffEqSum, submatrix_one _ Subtype.val_injective, det_one])
  have := (h.mul i).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  rw [← mulIdentity_639 z, c, ← pointGtHIdentityGt, Matrix.map_mul, mulIdentity_639, pointGtHIdentityGt (G := G₁)] at this
  · exact isUnitIdentity ((Ideal.span_singleton_le_iff_mem _).2 (FrobeniusMatrices.arithmeticEqMvPolynomial P)) (isUnit_of_mul_isUnit_right this)
  obtain ⟨g, -, rfl⟩ := u
  intro j b s _
  rw [map_apply, derivationSubmodule, diagonal_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
    (by have := abs_le.1 (w j); omega)))
end
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
variable (e) in
structure MvPowerSeriesIsReducedIdealRescale : Prop extends submoduleSubmonoidEnd e where
  finrankIdentityNeZero : PrimeLiftCondition
  bothIdealIdentity : ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition _ m R), a.SubringLamCondition p e.H e.μ ⊤ → ∀ (A : Type) [CommRing A] m' φ₀
    (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, LiftDerivationConditionCondition p φ₀ φ → IsReduced (A ⧸ Ideal.span {(p : A)}) → repEqZero p e.H a φ₀ x₀ G₀ →
    submoduleInProof_38 p e.H e.μ ⊤ G → DerivationSubmoduleDiagonalCondition e.H ⊤ k₀ → CommuteIsHomogeneousCondition φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × FlipCondition _ _,
    DerivationSubmoduleDiagonalCondition e.H ⊤ z.2 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ z.2 ∧ (∃ G₁, repEqZero p e.H a φ z.1 G₁ ∧ CommuteIsHomogeneousCondition φ G₁ G z.2) ∧
    ∃ Y, PrimrecPrimrecRelCondition e.H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
  mulEqSum : ∀ (r : subringPadicAlgCl e.toLoc) N (𝔞 : AdImpl r N), Pair p e.H e.μ ⊤ r.φ₁ N 𝔞.G 𝔞.G' 𝔞.Γ ∧ e.Wf ⊤ 𝔞.b 𝔞.h (𝔞.G.map constantCoeff) ∧
    e.Wf ⊤ 𝔞.b 𝔞.h' (𝔞.G'.map constantCoeff)
theorem subringInProof_199 (k : subringInProof_10 submoduleSubmonoidEnd) (finrankIdentityNeZero : PrimeLiftCondition) (bothIdealIdentity : DerivationConditionMvPowerSeries) : subringInProof_10 MvPowerSeriesIsReducedIdealRescale := (k.depGt ((laurentPolynomial bothIdealIdentity).depGt (laurentPolynomial (mulEqSum finrankIdentityNeZero)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, finrankIdentityNeZero, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.pW s).2.2 1 _ _ _ _ r.finrankEqSubmodule.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩
variable {L L' N d : ℕ} {r : subringPadicAlgCl e.toLoc} {𝔞 : AdImpl r N} {P P' Q Q' : Pt e}
theorem constantCoeffIdentity (r : subringPadicAlgCl e.toLoc) : e.toRingHomSubtype.comp constantCoeff = constantCoeff.comp r.φ₁ := mvPowerSeriesIdentity_2 mvPolynomialIsHomogeneous.ne_zero r.finrankEqSubmodule.1
theorem ringHomDFunLike (r : subringPadicAlgCl e.toLoc) : ExpExpSymCondition e (r.ι.comp C) r.φ := ⟨r.ringHomDFunLike.1, r.ringHomDFunLike.2.1, RingHom.ext fun c =>
  (DFunLike.congr_fun r.finrankEqSubmodule.2.1 (C c)).trans (congrArg r.ι (r.finrankEqSubmodule.1.2.2.2 c)), r.ringHomDFunLike.2.2.1⟩
theorem subInProof_41 {f} (h : ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ f) : IsUnit (r.ι f) := by
  obtain ⟨y, i, m, t⟩ := r.ringHomDFunLike.2.2.1.exists_inv fun z => h (r.ringHomDFunLike.2.2.2 f (Ideal.mem_span_singleton.1 z))
  exact isUnit_of_mul_isUnit_right (submoduleInProof_18.matrixBound_22 (z := y * r.ι f) r.ringHomDFunLike.1.2 (by rw [← t, sub_add_cancel_left]; exact neg_mem m))
theorem subringInProof_134 {a a' : EtaleCoordinates e.w 𝒞 e.s L} {x x'} (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q) :
    (∃ E, a.subringInProof_3 (e.ι.comp x) P.y E) ∧ ∃ E, a'.subringInProof_3 (e.ι.comp x') Q.y E :=
  let ⟨_, _, _, _, _, _, _, _, u, v, ⟨_, E, w, _⟩, ⟨_, E', w', _⟩, _⟩ := s; ⟨⟨E, u ▸ w⟩, E', v ▸ w'⟩
namespace MvPowerSeriesIsReducedIdealRescale
variable (κ : MvPowerSeriesIsReducedIdealRescale e)
include κ
theorem pS : IsRegularIsAdicCompleteCondition p (SubmoduleSystemMatrixCondition 1 e.W) := (κ.finrankIdentityNeZero p 1 _ _ mvPolynomialIsHomogeneous κ.pW κ.liftInProof).2.2.1
theorem liftInProof_8 (r : subringPadicAlgCl e.toLoc) : Lift p r.φ₁ := (κ.finrankIdentityNeZero p 1 _ _ mvPolynomialIsHomogeneous κ.pW κ.liftInProof).2.1 _ r.finrankEqSubmodule.1
theorem injectiveInProof_39 (r : subringPadicAlgCl e.toLoc) : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun f h =>
  vEqZero_14 κ.pS fun i => powDvdA r.ringHomDFunLike.2.2.2 r.ringHomDFunLike.1.1 i f (h ▸ dvd_zero _)
section
variable {a : EtaleCoordinates e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)} {f : a.R →+* SubmoduleSystemMatrixCondition 1 e.W}
include ha
theorem finrankBound_3 {x k₀} (w : submoduleInProof_38 p e.H e.μ ⊤ G) (h : MatrixLiftCondition_3 a e.toRingHomSubtype (G.map constantCoeff) x k₀) : ∃! z : (a.R →+* SubmoduleSystemMatrixCondition 1 e.W) × FlipCondition _ _,
    MatrixLiftCondition_3 a r.φ₁ G z.1 z.2 ∧ constantCoeff.comp z.1 = x ∧ z.2.map constantCoeff = k₀ := by
  obtain ⟨φ, l, u, v, G₀, fb, c⟩ := h
  have := (Ideal.isRadical_iff_quotient_reduced _).1 (κ.maximalIdealEqIdeal ▸ maximalIdeal.isMaximal e.W).isPrime.isRadical
  obtain ⟨z, ⟨h1, h2, h3, Y, t, s⟩, submoduleEqM⟩ := κ.bothIdealIdentity _ _ _ (submoduleInProof_18.phiReplace e ha l) _ 1 _ _ x G₀ G k₀ r.finrankEqSubmodule.1 this fb w u c
  have i := analyticAtGtDet (aevalIdentity_7 h1 constantCoeff)
  obtain ⟨rfl, rfl⟩ := κ.normLePadicAlgCl ha (κ.pderivEqTotalDegree κ.pW) t.1 (submoduleNilCons t) (by
    rw [← nonsing_inv_mul_cancel_left _ Y i, s]; exact mulEqSubmodule (insertDistinct (kerRange h2 _) i) v)
  refine ⟨z, ⟨⟨φ, l, h1, h2, h3⟩, rfl, mul_one (z.2.map constantCoeff) ▸ s⟩, fun z' ⟨g, g1, g2⟩ => ?_⟩
  obtain ⟨continuousLinearMapInProof, subgroupInProof_2, G₁, decayLog, liftExistsNatGe⟩ := topIff.1 g
  exact submoduleEqM z' ⟨continuousLinearMapInProof, subgroupInProof_2, ⟨G₁, κ.submodulePhiReplace ha κ.pS (κ.liftInProof_8 r) decayLog l, liftExistsNatGe⟩, 1, g1 ▸ κ.k.ackMembership (submoduleInProof_18.phiReplace e ha l) (κ.pderivEqTotalDegree κ.pW) _, (mul_one _).trans g2⟩
theorem constantCoeffIdentity_2 {c} (h : ∀ i, a.d i c = 0) : f c = C (constantCoeff (f c)) := by
  have q : ∀ (u : e.W) (g : SubmoduleSystemMatrixCondition 1 e.W) m, coeff m (rescale (fun _ => u) g) = u ^ m 0 * coeff m g := fun u g m => by
    rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_one]
  have := κ.coeffEqSupport ha (x := (rescale fun _ => 0).comp f) (x' := (rescale fun _ => (p : e.W)).comp f) (κ.pderivEqTotalDegree κ.pS) (fun s => by
    choose u hu using fun m : ℕ => sub_dvd_pow_sub_pow (p : e.W) 0 m
    refine Ideal.mem_span_singleton.2 ⟨fun m => u (m 0) * coeff m (f s), MvPowerSeries.ext fun m => ?_⟩
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, q, q, ← sub_mul, hu, ← map_natCast C, sub_zero, mul_assoc]
    exact (coeff_C_mul m (fun m => u (m 0) * coeff m (f s)) _).symm) h
  rw [← rescale_zero_apply]
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (coeff m) this
  rw [RingHom.comp_apply, RingHom.comp_apply, q, q] at this
  refine Eq.symm ((q 0 _ m).trans ?_)
  obtain z | z := eq_or_ne (m 0) 0
  · rw [z, pow_zero, one_mul]
  · rw [zero_pow z, zero_mul] at this ⊢
    exact ((κ.pW.1.pow _).left.mul_left_eq_zero_iff.1 this.symm).symm
theorem degreeOfEqMinpoly {y E} (o : a.subringInProof_3 (e.ι.comp (constantCoeff.comp f)) y E) {A : Type} [CommRing A] {i : SubmoduleSystemMatrixCondition 1 e.W →+* A} {I π z}
    (P : RangeIsAlgClosedCondition p I π) (m : distLeAdd (Ideal.span {π}) (i.comp f) z) : PrImpl e a (i.comp C) z :=
  ⟨_, y, E, o, fun _ h => ⟨_, rfl, (κ.coeffEqSupport ha P m h).symm.trans (congrArg i (κ.constantCoeffIdentity_2 ha h))⟩⟩
theorem existsIsUnit_2 (F : MatrixLiftCondition_3 a r.φ₁ G f k) (h : ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G) :
    ∃ G₁, MatrixLiftCondition e a r.φ (r.ι.comp f) G₁ ∧ IsUnit (coeffEqSum e.H e.μ G₁) :=
  let ⟨u, v, G₁, s, t⟩ := topIff.1 (famLoc F r.ι r.finrankEqSubmodule.2.1)
  ⟨G₁, s, isUnitInProof_19 (finsuppLeN e.tosubmoduleInProof_7) r.ringHomDFunLike.1 t (κ.submoduleInProof_116 ha r.ringHomDFunLike.1 r.ringHomDFunLike.2.1 s) (analyticAtGtDet u) v (pointGtHIdentityGt r.ι ▸ subInProof_41 h)⟩
end
variable {a a' c : EtaleCoordinates e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem haDvdMulRight (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q) {b b' : EtaleCoordinates e.w 𝒞 e.s (3 * L')} (hb : b ∈ e.𝒜 _) (hb' : b' ∈ e.𝒜 _) {η g α η' g' α' θ}
    (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α')
    (m : P'.a ∈ existsSingle D p 3) (m' : Q'.a ∈ existsSingle D p 3) (u : P'.y = algebraicIndependentEqZero α P.y ∧ P'.a = matrixInProof_10 p α * P.a * θ ∧ P'.E * idealEqFinrank α = P.E)
    (v : Q'.y = algebraicIndependentEqZero α' Q.y ∧ Q'.a = matrixInProof_10 p α' * Q.a * θ ∧ Q'.E * idealEqFinrank α' = Q.E) : 𝔞.MatrixTranslateIsSymmPhaseCases b b' (x.comp η) (x'.comp η') P' Q' := by
  obtain ⟨ha, ha', endInProof_4, mQ, f, k, f', k', rfl, rfl, ⟨F, W⟩, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have expLeNorm := dvd_mul_right 3 L
  refine ⟨hb, hb', m, m', f.comp η, _, f'.comp η', _, rfl, rfl, ⟨κ.mulIffMulAssoc ha κ.pS (κ.liftInProof_8 r) hb c h o F,
    by rw [Matrix.map_mul]; exact eIdentityMatrix κ.submoduleSubgroup expLeNorm h o W u.1 u.2.2⟩, ⟨κ.mulIffMulAssoc ha' κ.pS (κ.liftInProof_8 r) hb' c h' o' F',
    by rw [Matrix.map_mul]; exact eIdentityMatrix κ.submoduleSubgroup expLeNorm h' o' W' v.1 v.2.2⟩, z.comp η', _, κ.idealComapMulAssoc ha' (κ.pderivEqTotalDegree r.ringHomDFunLike.1) (t (.id _)).1 hb' o' t, ?_⟩
  have := zModValuationSubring_2 κ.submoduleSubgroup (mulMemExistsSingle mQ (existsSingleMembership κ.submoduleSubgroup endInProof_4)) (mulMemExistsSingle m' (existsSingleMembership κ.submoduleSubgroup m)) c (mul_assoc 3 _ _ ▸ mul_dvd_mul_left 3 l)
    (dvd_mul_right 3 L') h h' o o' (by
      have : θ = P.a⁻¹ * matrixInProof_10 p α⁻¹ * P'.a := by rw [u.2.1, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (matrixInProof_10 p α), matrixEqOne_8 h, mul_one,
        mulEqOne_5 κ.submoduleSubgroup endInProof_4.1, one_mul]
      rw [v.2.1, this, ← mul_assoc, mul_assoc _ P'.a, mulEqOne_4 κ.submoduleSubgroup m.1, mul_one, ← mul_assoc, mul_assoc _ _ (matrixInProof_10 p α), matrixEqOne_8 h, mul_one,
        mul_assoc]) ψ
  convert this using 1
  have i := mulEqOne_18 (g := g') (r.ι.comp f')
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_23 (g := g') f'), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g'.1.map z * (Y * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _)))
theorem haDvdMulRight_2 (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q) {k} (m : k ∈ existsSingle D p (3 * L)) : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P (Q.existsDetNatAbs k) :=
  let ⟨ha, ha', endInProof_4, mQ, f, k, f', k', h1, h2, T, T', z, Y, t, ψ⟩ := s
  ⟨ha, ha', endInProof_4, mulMemExistsSingle mQ (kMemExistsSingle_2 m (dvd_mul_right 3 L)), f, k, f', k', h1, h2, T, T', z, Y, t, matrixInProof_333 (normIff_2.2 fun q =>
    (mul_one Q.a ▸ (haPowZero (a := Q.a) (norm_nonneg _)).coeffMemW (normIff_2.1 m.2.1 q).symm (norm_nonneg _) (existsSingleNormNonneg mQ) (existsSingleNormNonneg m)).coeffMemW
      (haPowZero (norm_nonneg _)) (norm_nonneg _) (existsSingleNormNonneg mQ) (iffSubZeroCastOne.1 endInProof_4.2.2 q)) ψ⟩
theorem spanMembership_6 (etaleLamMatrix : SubalgebraSubtypeCondition (rfl : MatrixOverCondition_2 = subringInProof_10 _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.subringInProof_3 (e.ι.comp x'') Q.y E) (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x (x''.comp η) P Q) : 𝔞.MatrixTranslateIsSymmPhaseCases a c x x'' P Q := by
  obtain ⟨ha, ha', endInProof_4, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have expLeNorm := dvd_mul_right 3 L
  have wn := comapIdentity_4 (κ.mulEqSum r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have subfieldInProof_4 := famLoc F' constantCoeff (constantCoeffIdentity r)
  rw [e'] at subfieldInProof_4 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.finrankBound_3 (r := r) hc wn ((κ.mulIff_13 hc κ.pW κ.liftInProof ha' c1 botLtIdentity o).2 subfieldInProof_4)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.finrankBound_3 ha' wn subfieldInProof_4).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.mulIffMulAssoc hc κ.pS (κ.liftInProof_8 r) ha' c1 botLtIdentity o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (mulEqOne_23 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.pderivEqTotalDegree r.ringHomDFunLike.1
  obtain ⟨z, m, rfl⟩ := κ.generalTypeAdjoin_2 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.existsValuationBoundX hc pd m
  obtain rfl := κ.yIdentity_12 ha' pd (t (.id _)).1 (κ.idealComapMulAssoc hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.existsIsUnit_2 ha T.1 hs
  refine ⟨ha, hc, endInProof_4, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ eIdentitySubringSubtype κ.submoduleSubgroup expLeNorm expLeNorm o w W'⟩, z, Y₁, t₁,
    etaleLamMatrix L cp a ha _ _ _ (ringHomDFunLike r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.degreeOfEqMinpoly hc w pd m) ?_⟩
  convert ψ using 1
  have i := mulEqOne_18 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_23 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end MvPowerSeriesIsReducedIdealRescale
theorem depGtMono (k : subringInProof_10 MvPowerSeriesIsReducedIdealRescale) (etaleLamMatrix : MatrixOverCondition_2) : CoprimeMatrixCondition_3 := (k.depGt etaleLamMatrix).mono fun _ ⟨κ, u⟩ _ _ _ _ _ _ _ _ _ _ s cp =>
  ⟨fun _ _ _ hb _ hb' _ _ _ _ _ _ _ _ _ => κ.haDvdMulRight s hb hb', fun _ hc _ _ _ _ o t w => κ.spanMembership_6 u cp hc o w (t ▸ s), fun _ => κ.haDvdMulRight_2 s⟩

end PureShimura.PadicFrobenius.X
