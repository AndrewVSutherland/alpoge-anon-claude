module
public import P.VarietiesOverNumberFields.RegularFunctions.PointConditionCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace IsDedekindDomain
  Arithmetic.V.SchemeSetting Variety

namespace PointConditionCondition_10

variable {k : Type} [Field k] [NumberField k]

private def pNeTotalDegree (V : SchemeToBaseSpecToBaseData k) (b : Fin (V.M + 1))
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : V.K :=
  aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

omit [NumberField k] in
private theorem aevalIdentity_319 {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) {d : ℕ} (hG : G.IsHomogeneous d) (y : Fin n → K) (c : K) :
    aeval (fun i => y i / c) (G.map (algebraMap (𝓞 k) k)) =
      aeval y (G.map (algebraMap (𝓞 k) k)) / c ^ d := by
  classical
  simp only [aeval_def, eval₂_map]
  rw [eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdegImpl : ∑ i, α i = d := by
    have h := hG (mem_support_iff.1 hα)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]

omit [NumberField k] in
private theorem regAt_12 (V : SchemeToBaseSpecToBaseData k) {x : V.X} {b : Fin (V.M + 1)}
    (hx : x ∈ (V.chartImpl b).1) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    RegAt x (pNeTotalDegree V b g) := by
  refine (V.hChartIff b _).2 ?_ x hx
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

omit [NumberField k] in
private theorem regAtEqMvPolynomial (V : SchemeToBaseSpecToBaseData k) {F : Type} [Field F] [Algebra k F]
    (P : (toBaseDim_2 V).Point F) {n : ℕ} (t : Fin n → V.K) (ht : ∀ i, RegAt P.pt (t i))
    (p : MvPolynomial (Fin n) k) :
    RegAt P.pt (aeval t p) ∧ P.value (aeval t p) = aeval (fun i => P.value (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨regAtAlgebraMap (V := toBaseDim_2 V) P.pt a, P.schemeIdentity a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨(localRingImpl P.pt).add_mem hp.1 hq.1, by rw [P.valueIdentity_2 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨(localRingImpl P.pt).mul_mem hp.1 (ht i), by rw [P.mulDistinct hp.1 (ht i), hp.2]⟩

omit [NumberField k] in
private theorem valueEqAeval_6 (V : SchemeToBaseSpecToBaseData k) {F : Type} [Field F] [Algebra k F]
    (P : (toBaseDim_2 V).Point F) {b : Fin (V.M + 1)} (hP : P.pt ∈ (V.chartImpl b).1)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    P.value (pNeTotalDegree V b g) =
      aeval (fun i => P.value (V.coord i / V.coord b)) (g.map (algebraMap (𝓞 k) k)) :=
  (regAtEqMvPolynomial V P _ (fun i => (V.chartIffMvPolynomial b P.pt).1 hP i) _).2

omit [NumberField k] in
private theorem xMemChart (V : SchemeToBaseSpecToBaseData k) (b : Fin (V.M + 1)) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x, x ∉ Z → x ∈ (V.chartImpl b).1 := by
  refine ⟨⟨((V.chartImpl b).1 : Set V.X)ᶜ, (V.chartImpl b).1.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ (V.chartImpl b).1 :=
      (V.chartIffMvPolynomial b _).2 fun i => regAtGenericPoint _
    have : genericPoint V.X ∈ (⊤ : Closeds V.X) := trivial
    rw [← h] at this
    exact this hη
  · exact fun x hx => by_contra fun h => hx h

private theorem mvPolynomialMemIdealIdentity (V : SchemeToBaseSpecToBaseData k) (D : V.X.IdealSheafData) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (V.M + 1)) (𝓞 k)), (∀ i, V.AevalIdentityMatrixDependent D (g i)) ∧
      ∀ G, V.AevalIdentityMatrixDependent D G → G ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hsS, hspanImpl⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {G : MvPolynomial (Fin (V.M + 1)) (𝓞 k) | V.AevalIdentityMatrixDependent D G}).1
      (IsNoetherian.noetherian (Ideal.span {G | V.AevalIdentityMatrixDependent D G}))
  refine ⟨s.card, fun i => (s.equivFin.symm i : MvPolynomial _ _),
    fun i => hsS (s.equivFin.symm i).2, fun G hG => ?_⟩
  have hrange : Set.range (fun i => (s.equivFin.symm i : MvPolynomial (Fin (V.M + 1)) (𝓞 k))) =
      (s : Set _) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hmem : G ∈ Ideal.span {G | V.AevalIdentityMatrixDependent D G} := Ideal.subset_span hG
  rw [hrange]
  change G ∈ Submodule.span _ _ at hmem
  rw [hspanImpl] at hmem
  exact hmem

omit [NumberField k] in
private theorem valuationLeOne_5 {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F) (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (c : MvPolynomial (Fin n) (𝓞 k)) :
    w.valuation F (aeval z (c.map (algebraMap (𝓞 k) k))) ≤ 1 := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact w.valuation_le_one (K := F) ⟨algebraMap k F a, IsIntegral.algebraMap a.2⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz j)

omit [NumberField k] in
private theorem valuationLtOne_108 {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) (𝓞 k)) (G : MvPolynomial (Fin n) (𝓞 k))
    (hG : G ∈ Ideal.span (Set.range g)) (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F)
    (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (hg : ∀ i, w.valuation F (aeval z ((g i).map (algebraMap (𝓞 k) k))) < 1) :
    w.valuation F (aeval z (G.map (algebraMap (𝓞 k) k))) < 1 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuationLeOne_5 w z hz c)) hx

omit [NumberField k] in
private theorem heightOneSpectrumNeValuation_2 {F : Type} [Field F] [NumberField F] [Algebra k F] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) (e : ℕ) (hG : G.IsHomogeneous e) (y : Fin n → F)
    (hy : aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) :
    {w : HeightOneSpectrum (𝓞 F) | ∃ b, y b ≠ 0 ∧
      (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
      w.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1}.Finite := by
  set TopSubringTopEquivLeftInvEqRightData := aeval y (G.map (algebraMap (𝓞 k) k)) with polynomialEval_19
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) TopSubringTopEquivLeftInvEqRightData⁻¹).union
    (Set.finite_iUnion fun i => HeightOneSpectrum.Support.finite (𝓞 F) (y i))).subset ?_
  rintro w ⟨b, hb, -, hlt⟩
  by_contra hw
  simp only [Set.mem_union, Set.mem_iUnion, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at hw
  obtain ⟨h1, h2⟩ := hw
  rw [aevalIdentity_319 G hG y (y b), ← polynomialEval_19, map_div₀, map_pow] at hlt
  have hAevalNeLeftNeZeroOfMul_2 : 1 ≤ w.valuation F TopSubringTopEquivLeftInvEqRightData := by
    rw [map_inv₀] at h1
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).1 h1
  have hyb : w.valuation F (y b) ^ e ≤ 1 := pow_le_one' (h2 b) e
  have hpos : w.valuation F (y b) ^ e ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have : w.valuation F TopSubringTopEquivLeftInvEqRightData ≤ w.valuation F TopSubringTopEquivLeftInvEqRightData / w.valuation F (y b) ^ e := by
    rw [le_div_iff₀ (zero_lt_iff.2 hpos)]
    exact mul_le_of_le_one_right' hyb
  exact absurd (hAevalNeLeftNeZeroOfMul_2.trans this) (not_le.2 hlt)

private theorem placeIffMaximalIdeal {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (x y : F) :
    Place.norm (.inr w) x ≤ Place.norm (.inr w) y ↔
      w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  change w x ≤ w y ↔ _
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

omit [NumberField k] in
private theorem xNotMemSupport_3 (V : SchemeToBaseSpecToBaseData k) {D : V.X.IdealSheafData}
    {D' : (toBaseDim_2 V).Divisor} (hD : IsStrictNormalCrossingsDivisor D) (hCutEqMin : AffineOpensIdealCondition D' D) {x : V.X}
    (hx : x ∉ D'.supportIdentity_2) : x ∉ D.support := by
  intro hxD
  obtain ⟨-, U, hxU, n, f, J, -, hUeqImpl⟩ := hD x
  have hu := hCutEqMin U (∏ i ∈ J, f i) x hxU hUeqImpl
  have hx' : IsUnitAt (V := toBaseDim_2 V) x (D'.eqn x) := by
    simpa [Divisor.supportIdentity_2] using hx
  have hunit : IsUnitAt (V := toBaseDim_2 V) x
      (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU (∏ i ∈ J, f i))) := by
    have := hu.mul hx'
    rwa [div_mul_cancel₀ _ (Divisor.eqnNeZero _ _)] at this
  rw [algebraMapIffIsUnit] at hunit
  rw [D.mem_support_iff_of_mem hxU] at hxD
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 hxD _ (hUeqImpl ▸ Ideal.mem_span_singleton_self _)
    ((Scheme.mem_basicOpen _ _ x hxU).2 hunit)

private theorem existsRegAtEqn (V : SchemeToBaseSpecToBaseData k) {D : V.X.IdealSheafData}
    {D' : (toBaseDim_2 V).Divisor} (hD : IsStrictNormalCrossingsDivisor D) (hCutEqMin : AffineOpensIdealCondition D' D)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (hvImpl : V.AevalIdentityMatrixDependent D g) (x : V.X)
    (b : Fin (V.M + 1)) (hx : x ∈ (V.chartImpl b).1) :
    ∃ e : ℕ, RegAt x (pNeTotalDegree V b g ^ e / D'.eqn x) := by
  classical
  obtain ⟨-, U, hxU, n, f, J, -, hUeqImpl⟩ := hD x
  obtain ⟨s, hsbImpl, hxs⟩ := U.2.exists_basicOpen_le (V := (V.chartImpl b).1) ⟨x, hx⟩ hxU
  set U' : V.X.affineOpens := V.X.affineBasicOpen s with hU'
  have hAffineBasicOpenLeIdentity : U' ≤ U := V.X.affineBasicOpen_le s
  set h' : Γ(V.X, U'.1) :=
    (V.X.presheaf.map (CategoryTheory.homOfLE hAffineBasicOpenLeIdentity).op).hom (∏ i ∈ J, f i) with hh'
  have hideal_2 : D.ideal U' = Ideal.span {h'} := by
    rw [← D.map_ideal hAffineBasicOpenLeIdentity, hUeqImpl, Ideal.map_span, Set.image_singleton]
  have hxUImpl : x ∈ U'.1 := hxs
  have hChartIdentity_2 : ∀ z ∈ U'.1, z ∈ (V.chartImpl b).1 := fun z hz => hsbImpl hz
  have : Nonempty U'.1 := ⟨⟨x, hxUImpl⟩⟩
  obtain ⟨sq, hsq⟩ := (rangeIffRegAt U'.2 (pNeTotalDegree V b g)).2
    fun z hz => regAt_12 V (hChartIdentity_2 z hz) g
  have hradImpl : sq ∈ (Ideal.span {h'}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    let P : PrimeSpectrum Γ(V.X, U'.1) := ⟨p, hpp⟩
    have hz : U'.2.fromSpec P ∈ U'.1 := fromSpecMemU U'.2 P
    have hzDImpl : U'.2.fromSpec P ∈ D.support := by
      rw [D.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
      intro a ha hza
      rw [hideal_2] at ha
      have h1 : P ∈ U'.2.fromSpec ⁻¹ᵁ V.X.basicOpen a := hza
      rw [U'.2.fromSpec_preimage_basicOpen] at h1
      exact h1 (hp ha)
    obtain ⟨c, hc, hcqImpl⟩ := hvImpl.2 _ hzDImpl b (hChartIdentity_2 _ hz)
    let _ : Algebra Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) :=
      TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨U'.2.fromSpec P, hz⟩
    have : IsLocalization.AtPrime (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal :=
      U'.2.isLocalization_stalk' P hz
    have hgerm : algebraMap Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) sq = c := by
      apply injectiveAlgebraMap_3 (U'.2.fromSpec P)
      refine ((Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hz sq).trans hsq).trans ?_
      exact hcqImpl.symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal sq).1 (hgerm ▸ hc)
  obtain ⟨e, he⟩ := hradImpl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨e, ?_⟩
  have hEval_5 := hCutEqMin U' h' x hxUImpl hideal_2
  have hg : algebraMap _ V.K (V.X.presheaf.germ U'.1 x hxUImpl h') =
      V.X.germToFunctionField U'.1 h' :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hxUImpl h'
  have hq : pNeTotalDegree V b g ^ e =
      V.X.germToFunctionField U'.1 a * V.X.germToFunctionField U'.1 h' := by
    rw [← hsq, ← map_pow, ← ha, map_mul]
  rw [hq, mul_div_assoc, ← hg]
  exact (localRingImpl x).mul_mem ⟨V.X.presheaf.germ U'.1 x hxUImpl a,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hxUImpl a⟩ hEval_5.2.1

private theorem regAtEqPow (V : SchemeToBaseSpecToBaseData k) {A : (toBaseDim_2 V).Divisor}
    (hA : EqnConditionChartCondition V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) {x : V.X} {b : Fin (V.M + 1)} (hx : x ∈ (V.chartImpl b).1) :
    ∃ u : V.K, RegAt x u ∧ pNeTotalDegree V 0 g * A.eqn x ^ d = pNeTotalDegree V b g * u ^ d := by
  have h0 : V.coord 0 ≠ 0 := V.coordNeZero 0
  have hb : V.coord b ≠ 0 := V.coordNeZero b
  have hAx : A.eqn x ≠ 0 := A.eqnNeZero x
  have hu := hA b x hx
  refine ⟨A.eqn x / (V.coord 0 / V.coord b), ?_, ?_⟩
  · simpa [inv_div] using hu.2.2
  · have key : pNeTotalDegree V b g = pNeTotalDegree V 0 g / (V.coord b / V.coord 0) ^ d := by
      rw [pNeTotalDegree, pNeTotalDegree, ← aevalIdentity_319 g hg _ _]
      simp only [div_div_div_cancel_right₀ h0]
    rw [key]
    field_simp
    ring

private theorem regAtEqn (V : SchemeToBaseSpecToBaseData k)
    {D' A : (toBaseDim_2 V).Divisor} (hA : EqnConditionChartCondition V A)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ} (hg : g.IsHomogeneous d) (e : ℕ) (x : V.X)
    (h : RegAt x (pNeTotalDegree V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    RegAt x
      (pNeTotalDegree V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.hChartMembership x
  obtain ⟨u, hu, hAlgebraMapBound_10⟩ := regAtEqPow V hA g hg hb
  have hreg : RegAt x (pNeTotalDegree V 0 g * A.eqn x ^ d) := by
    rw [hAlgebraMapBound_10]
    exact (localRingImpl x).mul_mem (regAt_12 V hb g) ((localRingImpl x).pow_mem hu d)
  have : pNeTotalDegree V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ)) =
      pNeTotalDegree V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (pNeTotalDegree V 0 g * A.eqn x ^ d) := by
    simp only [zpow_natCast, add_mul, one_mul, pow_add, pow_one]
    ring
  rw [this]
  exact (localRingImpl x).mul_mem h hreg

private theorem existsRegAtEqn_2 (V : SchemeToBaseSpecToBaseData k) {D : V.X.IdealSheafData}
    {D' A : (toBaseDim_2 V).Divisor} (hD : IsStrictNormalCrossingsDivisor D) (hCutEqMin : AffineOpensIdealCondition D' D)
    (hA : EqnConditionChartCondition V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (hvImpl : V.AevalIdentityMatrixDependent D g) (x : V.X) :
    ∃ e : ℕ, RegAt x
      (pNeTotalDegree V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.hChartMembership x
  obtain ⟨e, he⟩ := existsRegAtEqn V hD hCutEqMin g hvImpl x b hb
  obtain ⟨u, hu, hAlgebraMapBound_10⟩ := regAtEqPow V hA g hg hb
  refine ⟨e, ?_⟩
  have : pNeTotalDegree V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) =
      pNeTotalDegree V b g ^ e / D'.eqn x * (u ^ d) ^ e := by
    rw [zpow_natCast, zpow_neg_one, pow_mul']
    have : pNeTotalDegree V 0 g ^ e * ((D'.eqn x)⁻¹ * (A.eqn x ^ d) ^ e) =
        (pNeTotalDegree V 0 g * A.eqn x ^ d) ^ e * (D'.eqn x)⁻¹ := by ring
    rw [this, hAlgebraMapBound_10]
    ring
  rw [this]
  exact (localRingImpl x).mul_mem he ((localRingImpl x).pow_mem ((localRingImpl x).pow_mem hu d) e)

omit [NumberField k] in
private theorem xMemRegAt_2 (V : SchemeToBaseSpecToBaseData k)
    {D' A : (toBaseDim_2 V).Divisor} (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (d e : ℕ) (x : V.X)
    (h : RegAt x (pNeTotalDegree V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U,
      RegAt y (pNeTotalDegree V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨U₁, hx₁, h₁⟩ := genericPointMemRegAt h
  obtain ⟨U₂, hx₂, h₂⟩ := D'.locally x
  obtain ⟨U₃, hx₃, h₃⟩ := A.locally x
  refine ⟨U₁ ⊓ U₂ ⊓ U₃, ⟨⟨hx₁, hx₂⟩, hx₃⟩, fun y hy => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, hOneStrictBound_7⟩ := hy
  obtain ⟨hDx, hDy, hAx, hAy⟩ : D'.eqn x ≠ 0 ∧ D'.eqn y ≠ 0 ∧ A.eqn x ≠ 0 ∧ A.eqn y ≠ 0 :=
    ⟨D'.eqnNeZero x, D'.eqnNeZero y, A.eqnNeZero x, A.eqnNeZero y⟩
  have : pNeTotalDegree V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)) =
      pNeTotalDegree V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (D'.eqn x / D'.eqn y) * ((A.eqn x / A.eqn y)⁻¹) ^ (e * d) := by
    rw [zpow_natCast, zpow_natCast, zpow_neg_one, zpow_neg_one, inv_div]
    have hn : A.eqn x ^ (e * d) ≠ 0 := pow_ne_zero _ hAx
    rw [div_pow]
    field_simp
  rw [this]
  exact (localRingImpl y).mul_mem ((localRingImpl y).mul_mem (h₁ y hy₁) (h₂ y hy₂).2.1)
    ((localRingImpl y).pow_mem (h₃ y hOneStrictBound_7).2.2 _)

private theorem existsRegAtEqn_3 (V : SchemeToBaseSpecToBaseData k) {D : V.X.IdealSheafData}
    {D' A : (toBaseDim_2 V).Divisor} (hD : IsStrictNormalCrossingsDivisor D) (hCutEqMin : AffineOpensIdealCondition D' D)
    (hA : EqnConditionChartCondition V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (hvImpl : V.AevalIdentityMatrixDependent D g) :
    ∃ e : ℕ, ∀ x, RegAt x
      (pNeTotalDegree V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  let R : ℕ → V.X → Prop := fun e y =>
    RegAt y (pNeTotalDegree V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)))
  let O : ℕ → Set V.X := fun e => {y | ∃ U : V.X.Opens, y ∈ U ∧ ∀ z ∈ U, R e z}
  have hO : ∀ e, IsOpen (O e) := fun e => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨U, hy, hU⟩ => ⟨U, fun z hz => ⟨U, hz, hU⟩, U.2, hy⟩
  have hmono : Monotone O := by
    refine monotone_nat_of_le_succ fun e y ⟨U, hy, hU⟩ => ⟨U, hy, fun z hz => ?_⟩
    exact regAtEqn V (D' := D') hA g hg e z (hU z hz)
  have hcover : (Set.univ : Set V.X) ⊆ ⋃ e, O e := fun x _ => by
    obtain ⟨e, he⟩ := existsRegAtEqn_2 V hD hCutEqMin hA g hg hvImpl x
    obtain ⟨U, hx, hU⟩ := xMemRegAt_2 V (D' := D') (A := A) g d e x he
    exact Set.mem_iUnion.2 ⟨e, U, hx, hU⟩
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨e, he⟩ := isCompact_univ.elim_directed_cover O hO hcover hmono.directed_le
  exact ⟨e, fun x => (he (Set.mem_univ x)).elim fun U ⟨hx, hU⟩ => hU x hx⟩

end PointConditionCondition_10

open PointConditionCondition_10 in
theorem submoduleSubfieldHspan : PointConditionCondition_10 := by
  intro hPL eqnInProof_4 withTopInProof_5 independentInProof_2 hSB hHG eqnInProof_5 k _ _ V D D' l hD hCutEqMin hl
  classical
  obtain ⟨A, hA, -⟩ := independentInProof_2 k V
  obtain ⟨submoduleSubfield_3, hlAImpl⟩ := withTopInProof_5 k (toBaseDim_2 V) A
  obtain ⟨r, g, hgvImpl, hspanImpl⟩ := mvPolynomialMemIdealIdentity V D
  choose d hd using fun i => (hgvImpl i).1
  choose e he using fun i => existsRegAtEqn_3 V hD hCutEqMin hA (g i) (hd i) (hgvImpl i)
  obtain ⟨ZcImpl, hZc, hEqn_10⟩ := xMemChart V 0
  have hsecImpl : ∀ i, ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F]
      [Algebra k F] (P : (toBaseDim_2 V).Point F) (w : Place F), P.pt ∉ Z → pNeTotalDegree V 0 (g i) ≠ 0 →
        Real.log (w.norm (P.value (pNeTotalDegree V 0 (g i) ^ e i))) ≤
          -l F P w + ((e i * d i : ℕ) : ℝ) * submoduleSubfield_3 F P w + Real.log (w.bound N) := by
    intro i
    by_cases h0 : pNeTotalDegree V 0 (g i) = 0
    · exact ⟨ZcImpl, 1, hZc, fun F _ _ _ P w _ h => absurd h0 h⟩
    obtain ⟨Z, N, hZImpl, hb⟩ := hSB k (toBaseDim_2 V) (Fin 2) ![D', A] ![l, submoduleSubfield_3]
      ![-1, ((e i * d i : ℕ) : ℤ)] (pNeTotalDegree V 0 (g i) ^ e i)
      (by intro j; fin_cases j <;> simpa) (pow_ne_zero _ h0)
      (by intro x; simpa [Fin.prod_univ_two] using he i x)
    refine ⟨Z, N, hZImpl, fun F _ _ _ P w hP _ => ?_⟩
    have := hb F P w hP
    simpa [Fin.sum_univ_two] using this
  choose ZsImpl AnalyticAtCondition_3 hZs hNsImpl using hsecImpl
  have hMvPolynomialIdentity_6 : ∀ x b, x ∈ (V.chartImpl b).1 → ∃ u : V.K, IsUnitAt (V := toBaseDim_2 V) x u ∧
      A.eqn x = V.coord 0 / V.coord b * u := by
    intro x b hx
    have h := hA b x hx
    refine ⟨(V.coord 0 / V.coord b / A.eqn x)⁻¹, h.fderivIdentity, ?_⟩
    have h1 : V.coord 0 / V.coord b ≠ 0 := div_ne_zero (V.coordNeZero 0) (V.coordNeZero b)
    rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1]
  obtain ⟨monoidAlgebraColIdentity, MulIdentityElimBoundCondition, CA, hZord, hgen⟩ := hHG k (toBaseDim_2 V) A submoduleSubfield_3 (V.M + 1)
    (fun j => V.coord j / V.coord 0) hlAImpl
    (by
      intro j x
      obtain ⟨b, hb⟩ := V.hChartMembership x
      obtain ⟨u, hu, tendstoAtTop_26⟩ := hMvPolynomialIdentity_6 x b hb
      have : V.coord j / V.coord 0 * A.eqn x ^ 1 = V.coord j / V.coord b * u := by
        rw [pow_one, tendstoAtTop_26]
        field_simp [V.coordNeZero 0, V.coordNeZero b]
      change RegAt x (V.coord j / V.coord 0 * A.eqn x ^ 1)
      rw [this]
      exact (localRingImpl x).mul_mem ((V.chartIffMvPolynomial b x).1 hb j) hu.2.1)
    (by
      intro x
      obtain ⟨b, hb⟩ := V.hChartMembership x
      obtain ⟨u, hu, tendstoAtTop_26⟩ := hMvPolynomialIdentity_6 x b hb
      refine ⟨b, ?_⟩
      have : V.coord b / V.coord 0 * A.eqn x = u := by
        rw [tendstoAtTop_26]
        field_simp [V.coordNeZero 0, V.coordNeZero b]
      rw [this]
      exact hu)
  obtain ⟨CharZeroSubmoduleCondition_2, hmaxIdx, hHmaxIdx⟩ := (eqnInProof_5 k (toBaseDim_2 V)).2.1 D'
  obtain ⟨SubmoduleMatrixCondition_2, hZ1, hBoundInProof_14⟩ := (eqnInProof_5 k (toBaseDim_2 V)).2.2 (Fin r) ZsImpl hZs
  obtain ⟨Z, hZImpl, hZLePow⟩ := (eqnInProof_5 k (toBaseDim_2 V)).2.2 (Fin 4) ![SubmoduleMatrixCondition_2, monoidAlgebraColIdentity, ZcImpl, CharZeroSubmoduleCondition_2]
    (by intro j; fin_cases j <;> simpa)
  have hEqn_8 : SubmoduleMatrixCondition_2 ≤ Z := by simpa using hZLePow 0
  have hEqn_4 : monoidAlgebraColIdentity ≤ Z := by simpa using hZLePow 1
  have hEqn_5 : ZcImpl ≤ Z := by simpa using hZLePow 2
  have hEqn_7 : CharZeroSubmoduleCondition_2 ≤ Z := by simpa using hZLePow 3
  refine ⟨Z, ∏ i, (MulIdentityElimBoundCondition ^ (e i * d i) * AnalyticAtCondition_3 i), hZImpl, ?_⟩
  intro F _ _ _ P c hAddLeZ hc
  have hP0 : P.pt ∈ (V.chartImpl 0).1 := hEqn_10 _ fun h => hAddLeZ (hEqn_5 h)
  have hdInProof : P.pt ∉ D'.supportIdentity_2 := fun h => hAddLeZ (hEqn_7 (hHmaxIdx h))
  have absoluteValueInProof_13 : P.pt ∉ monoidAlgebraColIdentity := fun h => hAddLeZ (hEqn_4 h)
  have hPs : ∀ i, P.pt ∉ ZsImpl i := fun i h => hAddLeZ (hEqn_8 (hBoundInProof_14 i h))
  set u : Fin (V.M + 1) → F := fun j => P.value (V.coord j / V.coord 0) with hu
  have hu0 : u 0 = 1 := by
    simp only [hu, div_self (V.coordNeZero 0)]
    rw [← map_one (algebraMap k V.K), Point.schemeIdentity, map_one]
  have hyuImpl : (c • fun i => P.value (V.coord i / V.coord 0)) = fun j => c * u j :=
    funext fun j => by simp [hu]
  rw [hyuImpl]
  refine ⟨?_, ?_⟩
  · have hxD : P.pt ∉ D.support := xNotMemSupport_3 V hD hCutEqMin hdInProof
    obtain ⟨G, hDLeG, hCoeffEqBy, hEqInProof_36, hIdealIdentityNotMem⟩ := eqnInProof_4 k V D P.pt hxD
    obtain ⟨cc, hcc, hEqn_9⟩ := hIdealIdentityNotMem 0 hP0
    have hGval : aeval u (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [← valueEqAeval_6 V P hP0 G, Point.valueIff]
      have : pNeTotalDegree V 0 G = algebraMap _ V.K cc := hEqn_9.symm
      rw [this]
      exact algebraMapIffIsUnit.2 hcc
    have hy : aeval (fun j => c * u j) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      intro h0
      apply hGval
      have := aevalIdentity_319 G hCoeffEqBy (fun j => c * u j) c
      simp only [mul_div_cancel_left₀ _ hc] at this
      rw [this, h0, zero_div]
    refine (heightOneSpectrumNeValuation_2 G hDLeG hCoeffEqBy _ hy).subset ?_
    intro w hw
    exact hw G hEqInProof_36
  · intro w hnot
    simp only [SchemeToBaseSpecToBaseData.ValuationAevalCondition_2] at hnot
    push Not at hnot
    obtain ⟨G, hEqInProof_36, hG⟩ := hnot
    set v := w.maximalIdeal.valuation F with hvImpl
    set wp : Place F := .inr w with hwp
    obtain ⟨b0Impl, -, hb0Impl⟩ := Finset.exists_max_image Finset.univ (fun j => v (c * u j))
      Finset.univ_nonempty
    have hy0 : c * u 0 ≠ 0 := by rw [hu0, mul_one]; exact hc
    have hMulti : c * u b0Impl ≠ 0 := by
      intro h
      have := hb0Impl 0 (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have hRightNeZeroOfMulDistinct_2 : u b0Impl ≠ 0 := right_ne_zero_of_mul hMulti
    have hG1Impl := hG b0Impl hMulti (fun j => hb0Impl j (Finset.mem_univ _))
    set z : Fin (V.M + 1) → F := fun j => c * u j / (c * u b0Impl) with hz
    have hPowerSeriesBound : ∀ j, v (z j) ≤ 1 := by
      intro j
      rw [hz, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hMulti))).2
        (hb0Impl j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (aeval z ((g i).map (algebraMap (𝓞 k) k))) := by
      by_contra hcon
      push Not at hcon
      exact absurd (valuationLtOne_108 g G (hspanImpl G hEqInProof_36) w.maximalIdeal z hPowerSeriesBound hcon)
        (not_lt.2 hG1Impl)
    obtain ⟨hmul, hbdImpl, -, -, -⟩ := hPL F
    have hNormIdentity_8 : ∀ x y, wp.norm (x * y) = wp.norm x * wp.norm y := fun x y => (hmul wp x y).1
    have hnpos : ∀ x, x ≠ 0 → 0 < wp.norm x := fun x hx =>
      lt_of_le_of_ne (hmul wp x x).2.2.1 (Ne.symm fun h => hx ((hmul wp x x).2.2.2.1.1 h))
    have hn1 : wp.norm 1 = 1 := map_one w
    have hNormIdentity_13 : ∀ x (m : ℕ), wp.norm (x ^ m) = wp.norm x ^ m := by
      intro x m
      induction m with
      | zero => simp [hn1]
      | succ m ih => rw [pow_succ, hNormIdentity_8, ih, pow_succ]
    have hLogIdentity_225 : ∀ N N' : ℕ+, Real.log (wp.bound (N * N')) =
        Real.log (wp.bound N) + Real.log (wp.bound N') := by
      intro N N'
      have h1 := (hbdImpl wp N N').1
      have h2 := (hbdImpl wp N' N).1
      rw [(hbdImpl wp N N').2.1, Real.log_mul (by linarith) (by linarith)]
    have hLogEqLogNonneg_92 : ∀ N : ℕ+, 0 ≤ Real.log (wp.bound N) := fun N => Real.log_nonneg (hbdImpl wp N N).1
    have hLogIdentity_104 : ∀ (N : ℕ+) (m : ℕ), Real.log (wp.bound (N ^ m)) = m * Real.log (wp.bound N) := by
      intro N m
      induction m with
      | zero =>
        have h := hLogIdentity_225 1 1
        rw [mul_one] at h
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ m ih => rw [pow_succ, hLogIdentity_225, ih]; push_cast; ring
    have hPowIdentity_219 : ∀ (f : V.K) (m : ℕ), RegAt P.pt f →
        P.value (f ^ m) = P.value f ^ m ∧ RegAt P.pt (f ^ m) := by
      intro f m hf
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), Point.schemeIdentity, map_one]
        · rw [pow_zero, ← map_one (algebraMap k V.K)]
          exact regAtAlgebraMap _ _
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, P.mulDistinct ih.2 hf, ih.1, pow_succ]
        · rw [pow_succ]
          exact (localRingImpl P.pt).mul_mem ih.2 hf
    have hzu : z = fun j => u j / u b0Impl := by
      ext j
      simp only [hz]
      exact mul_div_mul_left _ _ hc
    have hAevalDistinct_21 : aeval z ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := fun h => by
      rw [h, map_zero] at hi; exact absurd hi (by simp)
    have hgu : aeval u ((g i).map (algebraMap (𝓞 k) k)) =
        aeval z ((g i).map (algebraMap (𝓞 k) k)) * u b0Impl ^ d i := by
      rw [hzu, aevalIdentity_319 (g i) (hd i) u (u b0Impl), div_mul_cancel₀ _ (pow_ne_zero _ hRightNeZeroOfMulDistinct_2)]
    have hvalImpl : P.value (pNeTotalDegree V 0 (g i)) = aeval u ((g i).map (algebraMap (𝓞 k) k)) :=
      valueEqAeval_6 V P hP0 (g i)
    have hAevalDistinct_35 : aeval u ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [hgu]
      exact mul_ne_zero hAevalDistinct_21 (pow_ne_zero _ hRightNeZeroOfMulDistinct_2)
    have hPointDistinct : pNeTotalDegree V 0 (g i) ≠ 0 := ((Point.valueIff P).1 (hvalImpl ▸ hAevalDistinct_35)).1
    have hsbImpl := hNsImpl i F P wp (hPs i) hPointDistinct
    rw [(hPowIdentity_219 _ (e i) (regAt_12 V hP0 (g i))).1, hvalImpl, hNormIdentity_13, hgu, hNormIdentity_8, hNormIdentity_13,
      Real.log_pow, Real.log_mul (hnpos _ hAevalDistinct_21).ne' (pow_pos (hnpos _ hRightNeZeroOfMulDistinct_2) _).ne',
      Real.log_pow] at hsbImpl
    have hLogEqBy_283 : 0 ≤ Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) := by
      apply Real.log_nonneg
      rw [← hn1]
      exact (placeIffMaximalIdeal w 1 _).2 (by rw [map_one]; exact hi)
    have hNormEqBy_29 : ∀ j, wp.norm (u j) ≤ wp.norm (u b0Impl) := by
      intro j
      have h := (placeIffMaximalIdeal w (c * u j) (c * u b0Impl)).2 (hb0Impl j (Finset.mem_univ _))
      have hcpos := hnpos c hc
      change wp.norm (c * u j) ≤ wp.norm (c * u b0Impl) at h
      rw [hNormIdentity_8, hNormIdentity_8] at h
      exact le_of_mul_le_mul_left h hcpos
    have hsup : (⨆ j, wp.norm (u j)) = wp.norm (u b0Impl) :=
      le_antisymm (ciSup_le hNormEqBy_29)
        (le_ciSup (f := fun j => wp.norm (u j)) (Set.finite_range _).bddAbove b0Impl)
    have hA' := ((hgen F P absoluteValueInProof_13).1 wp)
    change |submoduleSubfield_3 F P wp - Real.log (⨆ j, wp.norm (u j))| ≤ _ at hA'
    rw [hsup] at hA'
    have hAEqLeTrans := (abs_le.1 hA').2
    have hprodImpl : Real.log (wp.bound (MulIdentityElimBoundCondition ^ (e i * d i) * AnalyticAtCondition_3 i)) ≤
        Real.log (wp.bound (∏ i, (MulIdentityElimBoundCondition ^ (e i * d i) * AnalyticAtCondition_3 i))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        hLogIdentity_225 (MulIdentityElimBoundCondition ^ (e i * d i) * AnalyticAtCondition_3 i)]
      linarith [hLogEqLogNonneg_92 (∏ j ∈ Finset.univ.erase i, (MulIdentityElimBoundCondition ^ (e j * d j) * AnalyticAtCondition_3 j))]
    rw [hLogIdentity_225, hLogIdentity_104] at hprodImpl
    have key : ((e i * d i : ℕ) : ℝ) * submoduleSubfield_3 F P wp ≤ ((e i * d i : ℕ) : ℝ) *
        (Real.log (wp.norm (u b0Impl)) + Real.log (wp.bound MulIdentityElimBoundCondition)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hcast : ((e i * d i : ℕ) : ℝ) = (e i : ℝ) * d i := by push_cast; ring
    rw [hcast] at key hprodImpl hsbImpl
    have hLogIdentity_257 : 0 ≤ (e i : ℝ) * Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) :=
      mul_nonneg (Nat.cast_nonneg _) hLogEqBy_283
    change l F P wp ≤ _
    nlinarith [hsbImpl, key, hprodImpl, hLogIdentity_257]

end Arithmetic.CompleteVarieties
