import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SpaceAnalyticAtCondition

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

section Map

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem algebraMapMemSubmodule {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S : Set W} {y : W}
    (hy : y ∈ Submodule.span (V.comap (algebraMap F K)) S) : M y ∈ Submodule.span V (M '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | smul c z _ hz =>
    have hc : algebraMap F K c ∈ V := c.2
    have h1 : c • z = (c : F) • z := (algebraMap_smul F c z).symm
    have h2 : algebraMap F K c • M z = (⟨algebraMap F K c, hc⟩ : V) • M z :=
      algebraMap_smul K (⟨algebraMap F K c, hc⟩ : V) (M z)
    rw [h1, hM, h2]
    exact Submodule.smul_mem _ _ hz

theorem submoduleIdentity_258 {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S T : Set W}
    (h : Submodule.span (V.comap (algebraMap F K)) S = Submodule.span (V.comap (algebraMap F K)) T) :
    Submodule.span V (M '' S) = Submodule.span V (M '' T) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact algebraMapMemSubmodule V M hM (h ▸ Submodule.subset_span hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact algebraMapMemSubmodule V M hM (h.symm ▸ Submodule.subset_span hs)

variable (F K) in
def toFunAlgebraMap_4 (ρ : ℕ) : submoduleAddSubmonoid F ρ →+ submoduleAddSubmonoid K ρ where
  toFun g := (fun j => algebraMap F K (g.1 j), algebraMap F K g.2)
  map_zero' := Prod.ext (funext fun j => by simp) (by simp)
  map_add' g g' := Prod.ext (funext fun j => by simp) (by simp)

theorem algebraMapIdentity_177 {ρ : ℕ} (c : F) (g : submoduleAddSubmonoid F ρ) : toFunAlgebraMap_4 F K ρ (c • g) = algebraMap F K c • toFunAlgebraMap_4 F K ρ g :=
  Prod.ext (funext fun j => by simp [toFunAlgebraMap_4, Algebra.smul_def]) (by simp [toFunAlgebraMap_4, Algebra.smul_def])

variable (F K) in
def addMonoidHomProdMap_2 : F × F →+ K × K :=
  AddMonoidHom.prodMap (algebraMap F K).toAddMonoidHom (algebraMap F K).toAddMonoidHom

theorem algebraMapIdentity_457 (c : F) (g : F × F) : addMonoidHomProdMap_2 F K (c • g) = algebraMap F K c • addMonoidHomProdMap_2 F K g :=
  Prod.ext (by simp [addMonoidHomProdMap_2, Algebra.smul_def]) (by simp [addMonoidHomProdMap_2, Algebra.smul_def])

end Map

section LatticeIndexCardCarrierCoordinate

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem valuationEqSup {ρ : ℕ} {P Q : Set (Fin ρ → Ω)} {G : Finset (submoduleAddSubmonoid F ρ)} {V : ValuationSubring F} {u x σ : F}
    (h : DepTauCardDepData P Q G V u x σ) : V.valuation σ = G.sup fun g => V.valuation g.2 := by
  obtain ⟨p, -, -, w, hs⟩ := h
  let π := LinearMap.snd V (Fin ρ → F) F
  have h1 : ∀ g ∈ G, V.valuation g.2 ≤ V.valuation σ := by
    intro g hg
    have hg' : g ∈ Submodule.span V (G : Set (submoduleAddSubmonoid F ρ)) := Submodule.subset_span hg
    rw [hs] at hg'
    have h2 : π g ∈ (Submodule.span V ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})).map π :=
      Submodule.mem_map_of_mem hg'
    rw [Submodule.map_span] at h2
    have h3 : Submodule.span V (π '' ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})) ≤
        Submodule.span V ((({σ} : Finset F)) : Set F) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨e, -, rfl⟩ | hz
      · simp [π, up]
      · rcases hz with rfl | rfl
        · simp [π, up]
        · exact Submodule.subset_span (by simp [π])
    have h4 := (valuationIff_18 V {σ} g.2).1 (h3 h2)
    simpa using h4
  have h5 : (w, σ) ∈ Submodule.span V (G : Set (submoduleAddSubmonoid F ρ)) := by
    rw [hs]; exact Submodule.subset_span (Or.inr (by simp))
  have h6Impl : π (w, σ) ∈ (Submodule.span V (G : Set (submoduleAddSubmonoid F ρ))).map π := Submodule.mem_map_of_mem h5
  rw [Submodule.map_span] at h6Impl
  have h7 : π '' (G : Set (submoduleAddSubmonoid F ρ)) = ((G.image Prod.snd : Finset F) : Set F) := by
    simp [π, Finset.coe_image]
  rw [h7] at h6Impl
  have h8Impl := (valuationIff_18 V (G.image Prod.snd) σ).1 h6Impl
  rw [Finset.sup_image] at h8Impl
  exact le_antisymm h8Impl (Finset.sup_le h1)

end LatticeIndexCardCarrierCoordinate

end Arithmetic.Parshin.CanonicalClassInequality.SpaceAnalyticAtCondition

namespace Arithmetic.Parshin.CanonicalClassInequality.SpaceAnalyticAtCondition

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

section Gen

variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra F K]

theorem generalPositionGtAlgebraMap (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : (fun i : s => g i.1) ≠ 0) {u : F}
    (hu : (V.comap (algebraMap F K)).valuation u = s.sup fun i => (V.comap (algebraMap F K)).valuation (g i)) :
    GeneralPositionImpl (idealInclusion (algebraMap F K ∘ fun i : s => g i.1)) V (algebraMap F K u) := by
  have hNeInProof : (algebraMap F K ∘ fun i : s => g i.1) ≠ 0 := by
    intro h; apply hg; funext i; simpa using congrFun h i
  rw [(hG K V).2.2.2 _ _ _ hNeInProof]
  obtain ⟨a, -, h1, h2⟩ := supEqComap V (algebraMap F K) s g
  rw [(comapIffValuation_16 V (algebraMap F K) u a).1 (hu.trans h1), ← h2, Finset.univ_eq_attach]
  exact (Finset.sup_attach s _).symm

theorem generalPositionIffValuation (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] [Algebra Ω K] (V : ValuationSubring K) (t : Ω) (c : K) :
    GeneralPositionImpl (ringHomBound K t) V c ↔ V.valuation c = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [ringHomBound, (hG K V).2.2.2 _ _ _ (by intro h; simpa using congrFun h 0)]
  simp [Fin.univ_succ]

variable [Algebra Ω F] [Algebra Ω K] [IsScalarTower Ω F K]

theorem algebraMapIdentity_174 {ρ : ℕ} (c : F) (e : Fin ρ → Ω) :
    toFunAlgebraMap_4 F K ρ (c • up F e) = algebraMap F K c • up K e := by
  rw [algebraMapIdentity_177]
  congr 1
  exact Prod.ext (funext fun j => by simp [toFunAlgebraMap_4, up, IsScalarTower.algebraMap_apply Ω F K]) (by simp [toFunAlgebraMap_4, up])

theorem aevalIdentity_31 {ρ : ℕ} (κ : Fin ρ → Ω) (g : submoduleAddSubmonoid F ρ) : matrixZMod κ (toFunAlgebraMap_4 F K ρ g) = addMonoidHomProdMap_2 F K (matrixZMod κ g) :=
  Prod.ext (by simp [matrixZMod, toFunAlgebraMap_4, addMonoidHomProdMap_2, Algebra.smul_def, map_sum, IsScalarTower.algebraMap_apply Ω F K]) rfl

theorem matrixIdentityEqAlgebraMap_5 {a a' : F → F} {A A' : K → K}
    (h : ∀ φ, A (algebraMap F K φ) = algebraMap F K (a φ) ∧ A' (algebraMap F K φ) = algebraMap F K (a' φ))
    (s φ : F) : addMonoidHomProdMap_2 F K (s • matrixIdentity_10 a a' φ) = algebraMap F K s • matrixIdentity_10 A A' (algebraMap F K φ) :=
  Prod.ext (by simp [addMonoidHomProdMap_2, matrixIdentity_10, (h φ).1, Algebra.smul_def]) (by simp [addMonoidHomProdMap_2, matrixIdentity_10, (h φ).2, Algebra.smul_def])

end Gen

end Arithmetic.Parshin.CanonicalClassInequality.SpaceAnalyticAtCondition

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction SpaceAnalyticAtCondition
open scoped NNReal Classical Matrix

theorem letIToRingHom : FamIndepCondition := by
  intro k prodEqZero hG contDiffAtInProof_18 logHeightInProof_8 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n d ν hA hF gam_3 hball
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := k.algebraMapIff_4 hB
  have hAdm : IntegralIdentityLogCondition E n d := (hF b₀).adm
  obtain ⟨⟨hAlgebraMapNeZero, -⟩, hH⟩ := contDiffAtInProof_18 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hAdm
  have hcomap : ∀ (b : FieldPointAbsoluteValueStrictData L t) (V : ValuationSubring K), ValuationConditionConjCondition b.1 V → ValuationConditionConjCondition b.1 (V.comap (algebraMap F K)) :=
    fun b V hV a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV a ha
  have key : ∀ (b : FieldPointAbsoluteValueStrictData L t) (V : ValuationSubring K), ValuationConditionConjCondition b.1 V → ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧
      GeneralPositionImpl (continuousGtFderiv K d) V (algebraMap F K u) ∧
      GeneralPositionImpl (algebraMapInProof t K E) V (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ∧
      GeneralPositionImpl (-polynomialInProof_5 t K E d) V (algebraMap F K x) ∧ algebraMap F K x ∈ V ∧
      DepTauCardDepData {v | ν b v ≤ 1} (mvPolynomialSubring d) (((valuationLtIsAlgebraic d).image (toFunAlgebraMap_4 F K ρ) : Finset (submoduleAddSubmonoid K ρ)) : Set (submoduleAddSubmonoid K ρ)) V
        (algebraMap F K u) (algebraMap F K x) (algebraMap F K σ) ∧
      (V.comap (algebraMap F K)).valuation σ = mvPolynomialPolynomial_3 d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation u = injectiveIdentity d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation σ ^ 3 * mapDomainEqDegree t E (V.comap (algebraMap F K)) =
        (V.comap (algebraMap F K)).valuation (x * u) ^ 3 * E.l.sup (V.comap (algebraMap F K)).valuation := by
    intro b V hV
    obtain ⟨u, x, σ, hu, hx0, hσ, hsuImpl, hxV, hsh, heq⟩ := (hF b).valuationBound_2 _ (hcomap b V hV)
    obtain ⟨-, hgen, hpowImpl, -⟩ := hG K V
    have hlast := valuationEqSup hsh
    rw [valuationLtIsAlgebraic, Finset.sup_image] at hlast
    have explicitBounds_11 : GeneralPositionImpl (continuousGtFderiv K d) V (algebraMap F K u) := generalPositionGtAlgebraMap hG V d (fun i => i.s) hs0 hsuImpl
    have univIdentityMemSpan : GeneralPositionImpl (idealInclusion (algebraMap F K ∘ fun i : d => i.1.g.2)) V (algebraMap F K σ) :=
      generalPositionGtAlgebraMap hG V d (fun i => i.g.2) hg0 hlast
    obtain ⟨a, -, ha1Impl, -⟩ := supEqComap V (algebraMap F K) E.l fun q => q
    have existsCastSubmatrix : GeneralPositionImpl (idealInclusion (algebraMap F K ∘ fun q : E.l => q.1)) V (algebraMap F K a) :=
      generalPositionGtAlgebraMap hG V E.l (fun q => q) hAlgebraMapNeZero ha1Impl.symm
    have httImpl : algebraMap Ω F t ∈ V.comap (algebraMap F K) ↔ algebraMap Ω K t ∈ V := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    let τ : F := if algebraMap Ω F t ∈ V.comap (algebraMap F K) then 1 else algebraMap Ω F t
    have inlInProof_57 : τ ≠ 0 := by
      simp only [τ]
      split_ifs with h
      · exact one_ne_zero
      · exact fun h0 => h (h0 ▸ (V.comap (algebraMap F K)).zero_mem)
    have hτ' : (V.comap (algebraMap F K)).valuation τ =
        max 1 ((V.comap (algebraMap F K)).valuation (algebraMap Ω F t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, max_eq_left (((V.comap (algebraMap F K)).valuation_le_one_iff _).2 h)]
      · exact (max_eq_right (le_of_lt (not_le.1 (mt ((V.comap (algebraMap F K)).valuation_le_one_iff _).1 h)))).symm
    have hτ : V.valuation (algebraMap F K τ) = max 1 (V.valuation (algebraMap Ω K t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 (httImpl.1 h))]
      · rw [← IsScalarTower.algebraMap_apply]
        exact (max_eq_right (le_of_lt (not_le.1 (mt (V.valuation_le_one_iff _).1 (mt httImpl.2 h))))).symm
    have dualNumberModel : GeneralPositionImpl (ringHomBound K t) V (algebraMap F K τ) := (generalPositionIffValuation hG V t _).2 hτ
    have htwImpl : mapDomainEqDegree t E (V.comap (algebraMap F K)) = (V.comap (algebraMap F K)).valuation τ ^ E.k := by
      rw [hτ']; rfl
    have heq' : (V.comap (algebraMap F K)).valuation (σ ^ 3 * τ ^ E.k) =
        (V.comap (algebraMap F K)).valuation ((x * u) ^ 3 * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← htwImpl, ← ha1Impl]
      exact heq
    have hFractionRingIdentity := (comapIffValuation_16 V (algebraMap F K) _ _).1 heq'
    simp only [map_mul, map_pow] at hFractionRingIdentity
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hfσ : algebraMap F K σ ≠ 0 := (map_ne_zero _).2 hσ
    have hfτ : algebraMap F K τ ≠ 0 := (map_ne_zero _).2 inlInProof_57
    have g1 : GeneralPositionImpl (idealInclusion (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • ringHomBound K t) V
        (algebraMap F K a / algebraMap F K τ ^ E.k) := ((hgen _ _ existsCastSubmatrix).2.2.2 _ _ ((hpowImpl _ _ E.k).1 dualNumberModel)).2
    have g2 : GeneralPositionImpl (idealInclusion (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • ringHomBound K t) V
        ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      refine ((hgen _ _ g1).2.2.1 _).2 ?_
      rw [map_pow, map_div₀, map_div₀, map_mul, map_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hfu) ((map_ne_zero _).2 hfx)))
          (pow_ne_zero _ ((map_ne_zero _).2 hfτ)), hFractionRingIdentity, mul_pow, mul_pow]
      ac_rfl
    have continuousLinearMapInProof : GeneralPositionImpl (((3 : ℕ) : ℚ) • algebraMapInProof t K E) V ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      rw [algebraMapInProof, smul_smul]
      norm_num
      exact g2
    have continuousLinearMapProj_3 := (hpowImpl _ _ 3).2 (by norm_num) continuousLinearMapInProof
    have subgroupInProof_2 := ((hgen _ _ explicitBounds_11).2.2.2 _ _ continuousLinearMapProj_3).1
    have decayLog : GeneralPositionImpl (polynomialInProof_5 t K E d) V _ := ((hgen _ _ subgroupInProof_2).2.2.2 _ _ univIdentityMemSpan).2
    have liftExistsNatGe := (hgen _ _ decayLog).2.1
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) / algebraMap F K σ =
        (algebraMap F K x)⁻¹ := by
      field_simp
    rw [hθ, inv_inv] at liftExistsNatGe
    refine ⟨u, x, σ, hu, hx0, hσ, explicitBounds_11, continuousLinearMapProj_3, liftExistsNatGe, hxV, ?_, hlast.trans rfl, hsuImpl, heq⟩
    obtain ⟨p, hp, hp₀, w, hs⟩ := hsh
    have hTailGtEqHball : tailGt b.1 d = {v | ν b v ≤ 1} := Set.ext fun v => (hball b v).symm
    refine ⟨p, hTailGtEqHball ▸ hp, hp₀, fun j => algebraMap F K (w j), ?_⟩
    have h := submoduleIdentity_258 V (toFunAlgebraMap_4 F K ρ) algebraMapIdentity_177 hs
    rw [Finset.coe_image, h, Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton, hTailGtEqHball]
    simp only [algebraMapIdentity_174, map_div₀]
    rfl
  refine ⟨⟨1, one_ne_zero, fun V hV u' hu' => ?_⟩, (valuationLtIsAlgebraic d).image (toFunAlgebraMap_4 F K ρ), ⟨gam_3, ?_, ?_, ?_⟩⟩
  ·
    obtain ⟨b, hb⟩ := (prodEqZero.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, -, -, equivFinInProof, hxV, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have impLieMem := (hgen _ _ equivFinInProof).2.1
    rw [neg_neg] at impLieMem
    have hvImpl := ((hgen _ _ impLieMem).2.2.1 u').1 hu'
    rw [← V.valuation_le_one_iff, map_div₀, map_one, hvImpl, map_inv₀, one_div, inv_inv]
    exact (V.valuation_le_one_iff _).2 hxV
  · intro b V hV
    obtain ⟨u, x, σ, hu, hx0, -, explicitBounds_11, continuousLinearMapProj_3, equivFinInProof, hxV, hsh, -⟩ := key b V hV
    refine ⟨_, _, _, explicitBounds_11, continuousLinearMapProj_3, equivFinInProof, hxV, ?_⟩
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) * algebraMap F K x =
        algebraMap F K σ := by
      field_simp
    rw [hθ]
    exact hsh
  · refine hNNInProof (logHeightInProof_8 L Ω F t hB hg ρ r E η ξ hE n d hAdm) fun b hb V hV => ?_
    obtain ⟨hInjectiveIdentityEqISupNonneg, hNatDegreeNeMulNeZero, hpe⟩ := hb.2.2.2.2 _ (hcomap b V hV)
    obtain ⟨u, x, σ, -, -, -, -, -, equivFinInProof, -, -, hsg, hsuImpl, heq⟩ := key b V hV
    have hValueNonneg_99 : mapDomainEqDegree t E (V.comap (algebraMap F K)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hZImpl : mvPolynomialPolynomial_3 d (V.comap (algebraMap F K)) ^ 3 * mapDomainEqDegree t E (V.comap (algebraMap F K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hNatDegreeNeMulNeZero) hValueNonneg_99
    rw [hsg, map_mul, mul_pow, hsuImpl, mul_assoc, ← hpe] at heq
    have h3 : (V.comap (algebraMap F K)).valuation (x ^ 3) = (V.comap (algebraMap F K)).valuation 1 := by
      rw [map_pow, map_one]
      exact mul_right_cancel₀ hZImpl (heq.symm.trans (one_mul _).symm)
    have hExpEqExpLeExp_4 := (comapIffValuation_16 V (algebraMap F K) _ _).1 h3
    rw [map_pow, map_one, map_pow] at hExpEqExpLeExp_4
    obtain ⟨-, hgen, hpowImpl, -⟩ := hG K V
    have impLieMem := (hgen _ _ equivFinInProof).2.1
    rw [neg_neg] at impLieMem
    have subDep_3 : GeneralPositionImpl (((3 : ℕ) : ℚ) • polynomialInProof_5 t K E d) V (1 ^ 3) := by
      refine ((hgen _ _ ((hpowImpl _ _ 3).1 impLieMem)).2.2.1 _).2 ?_
      rw [one_pow, map_one, map_pow, map_inv₀, inv_pow, hExpEqExpLeExp_4, map_one, inv_one]
    exact (hpowImpl _ _ 3).2 (by norm_num) subDep_3
  · refine ⟨(d.image ExplicitConstantsFormCarrier.φ).image (algebraMap F K), fun V hV u' hu' g hg => ?_⟩
    obtain ⟨b, hb⟩ := (prodEqZero.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, explicitBounds_11, -, -, -, -, -, hsuImpl, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hu0 := (hgen _ _ hu').1
    have hvImpl := ((hgen _ _ explicitBounds_11).2.2.1 u').1 hu'
    obtain ⟨g0Impl, hg0, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg0
    have differentiableOnEqExp := (hF b).log _ (hcomap b V hb) i hi
    have hm := algebraMapMemSubmodule V (addMonoidHomProdMap_2 F K) algebraMapIdentity_457 differentiableOnEqExp
    rw [aevalIdentity_31]
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
    rw [matrixIdentityEqAlgebraMap_5 hA]
    have hle : V.valuation (algebraMap F K i'.s) ≤ V.valuation u' := by
      rw [hvImpl]
      refine (comapIffValuation_18 V (algebraMap F K) _ _).1 ?_
      rw [hsuImpl]
      exact Finset.le_sup (f := fun i => (V.comap (algebraMap F K)).valuation i.s) hi'
    have hmem : algebraMap F K i'.s / u' ∈ V := (comapIffValuation_5 V hu0).1 hle
    have he : algebraMap F K i'.s • matrixIdentity_10 A A' (algebraMap F K i''.φ) =
        (algebraMap F K i'.s / u') • (u' • matrixIdentity_10 A A' (algebraMap F K i''.φ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hu0]
    rw [he]
    exact submoduleMembership_6 hmem (Submodule.subset_span ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi'')), rfl⟩)

end Arithmetic.Parshin.CanonicalClassInequality
