import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationIdentity
import P.EffectiveAbelianVarieties.CoordinateChartHeights.FactorialConditionNumberField
import P.EffectiveAbelianVarieties.RationalPeriodLattices.AddSubgroup2
import P.EffectiveAbelianVarieties.CoordinateChartHeights.AlgebraicNumbersIff
import P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory
open private toRingHomEqAlgebraMap from P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic2

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k N m : ℕ}

section
variable {c δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

open Matrix in
private theorem MatrixLinearFormSymData.injectiveRingHom (h : MatrixLinearFormSymData Ω Ω' T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a e => ?_
  have e' := h.form a (-a.2, a.1)
  rw [e] at e'
  simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
  have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

private theorem ChartOpensParameterLinearData.valuationIdentityNeForm_2 {σ : K →+* ℂ} (X : ChartOpensParameterLinearData A σ g k N m) (N₀ : N ≠ 0)
    (hN : Even N) (h : MatrixLinearFormSymData X.Ω Ω' T) (δ₀ : δ ≠ 0) (exponent : ∀ l, δ • weierstrassPIdentity l ∈ addSubgroupInProof_33 T) :
    ∃ f Λ, AddSubgroupDifferentiableData f Λ ∧ (∀ a, mapsToIdentity Ω' a ∈ Λ ↔ X.valuationIdentity_6 (T a) = 0) ∧
      ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · (T a)) = κ • f (mapsToIdentity Ω' a) := by
  obtain ⟨f, Λ, E, mem, value⟩ := X.valuationIdentityNeForm N₀ hN
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  obtain ⟨Q, hQ⟩ := h.pNeEval.algebraMapEqAeval
  obtain ⟨M, hM⟩ := h.linear
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := M.mulVecLin.toContinuousLinearMap
  have hB (a) : B (mapsToIdentity Ω' a) = mapsToIdentity X.Ω (T a) := (hM a).symm
  have mem' (a) : B (mapsToIdentity Ω' a) ∈ Λ ↔ X.valuationIdentity_6 (T a) = 0 := hB a ▸ mem _
  refine ⟨f ∘ B, Λ.comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ q => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (k * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem',
    fun a => by simpa only [Function.comp_apply, hB] using value (T a)⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at q
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.matrixIsSymm _ _ _ q
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, map_eq_zero_iff _ h.injectiveRingHom] at e
    rw [e, map_zero]
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < k * δ := by have := X.ne_zero; positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((k : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((k : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      refine mul_le_of_le_one_right p.le (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le
    · obtain ⟨l, hl⟩ := addSubgroupIff_11.1 (exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      have e : a - (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)) =
          weierstrassPIdentity (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋) := by ext <;> simp [weierstrassPIdentity]
      rw [← map_sub, ← smul_sub, e, hQ]
      refine (mem' _).2 ?_
      rw [mul_smul, map_smul, Nat.cast_smul_eq_nsmul ℝ δ, hl, X.valuationIdentityEqZero_13]

end

private theorem ChartOpensParameterLinearData.mvPolynomialIdentity_10 (X : ChartOpensParameterLinearData A (e.comp (algebraMap K AlgebraicNumbers)) g k N m) {y : Fin m → AlgebraicNumbers} {x}
    (h : IdealSpanCondition e y (X.form · x)) : ∃ P : MatrixMvPolynomialMatrixZeroLocus A, X.valuationConditionIff.AevalIdentityCondition P.xIdentity_2 y := by
  obtain ⟨u, u₀, q⟩ := h
  let c := X.valuationConditionIff
  let d : ChartsAndUniformization.OverSpecOpensData A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  exact (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound d (algebraMap K AlgebraicNumbers) e (P := (X.valuationIdentity_6 x).hom) ((ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul d (X.valueIdentity x)).2
    ⟨Units.mk0 u⁻¹ (inv_ne_zero u₀), (eq_inv_smul_iff₀ u₀).2 q.symm⟩)).imp fun _ => And.left

theorem ChartOpensParameterLinearData.qMemRange [NumberField K] (X : ChartOpensParameterLinearData A (e.comp (algebraMap K AlgebraicNumbers)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {p : V (Fin g) →ₗ[ℝ] V (Fin g)} {δ : ℕ} (hp : MatrixLinearAdjointSymData X.Ω p) (ne : p ≠ LinearMap.id)
    (δ₀ : δ ≠ 0) (mvPolynomialDistinct : ∀ l, ∃ l', δ • p (weierstrassPIdentity l) = weierstrassPIdentity l')
    (intermediateFieldAlgebraicNumbers : ∀ (τ : RingAut ℂ) h x, ∃ x', Pt.map A (τ : ℂ →+* ℂ) h (X.valuationIdentity_6 (p x)) = X.valuationIdentity_6 (p x')) :
    ∃ (B : OverSpecGrpGaloisData K) (φ : MatrixMvPolynomialMatrixZeroLocus B →+ MatrixMvPolynomialMatrixZeroLocus A), InjectiveCondition_6 φ ∧ dim B < g ∧
      ∀ (Q : MatrixMvPolynomialMatrixZeroLocus A) x, Pt.map A e rfl Q = X.valuationIdentity_6 (p x) → Q ∈ φ.range := by
  obtain ⟨c, le, Ω', T, hT, range⟩ := hp.matrixEqLinearMap X.pNeEval δ₀ mvPolynomialDistinct
  have lt : c < g := le.lt_of_ne fun q => by
    subst q
    refine ne (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range p := range ▸ LinearMap.injective_iff_surjective.1 hT.injectiveRingHom x
    exact hp.idempotent y
  obtain ⟨f, Λ, embeds, mem, value⟩ := X.valuationIdentityNeForm_2 N₀ hN hT δ₀ (hT.addSubgroupIdentity_2 hp δ₀ mvPolynomialDistinct range).1
  obtain ⟨W, hW⟩ := hT.pNeEval.algebraMapEqAeval
  rw [← hW] at mem value
  have rep {y : Fin m → AlgebraicNumbers} (a) : IdealSpanCondition e y (X.form · (T a)) ↔ IdealSpanCondition e y (f (W a)) := by
    obtain ⟨κ, infinitePlaceInProof, q⟩ := value a
    exact ⟨fun ⟨u, u₀, r⟩ => ⟨κ⁻¹ * u, by positivity, by rw [mul_smul, ← r, q, inv_smul_smul₀ infinitePlaceInProof]⟩,
      fun ⟨u, u₀, r⟩ => ⟨κ * u, by positivity, by rw [mul_smul, ← r, q]⟩⟩
  have point (P : MatrixMvPolynomialMatrixZeroLocus A) (a) (h : Pt.map A e rfl P = X.valuationIdentity_6 (T a)) : ∃ y, IdealSpanCondition e y (f (W a)) :=
    (X.factorialBound_3 P).imp fun y k => (rep a).1 ((X.valuationIdentityIffForm e rfl k _).1 h)
  have conj {τ : RingAut ℂ} {h} {a a'} (q : Pt.map A (τ : ℂ →+* ℂ) h (X.valuationIdentity_6 (T a)) = X.valuationIdentity_6 (T a')) :
      ∃ t : ℂ, τ ∘ f (W a) = t • f (W a') := by
    obtain ⟨u, u₀, r⟩ := (X.valuationIdentityIffForm _ h (P := X.valuationIdentity_6 (T a)) (X.valueIdentity (T a)) _).1 q
    obtain ⟨κ, infinitePlaceInProof, s⟩ := value a
    obtain ⟨κ', -, s'⟩ := value a'
    have := (map_ne_zero τ).2 infinitePlaceInProof
    refine ⟨κ' / (u * τ κ), funext fun i => ?_⟩
    have := congrFun (s'.symm.trans (r.trans (congrArg (u • τ ∘ ·) s))) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at this ⊢
    rw [div_mul_eq_mul_div, this]
    field_simp
  obtain ⟨B, F, ch, S, ker, aMemIntermediateField, coord, -⟩ := algebraicNumbersIff_3 K (e := e) embeds (fun n z n₀ q => by
      obtain ⟨a, rfl⟩ := W.surjective z
      rw [← map_nsmul, mem, map_nsmul, map_nsmul] at q
      obtain ⟨P, hP⟩ := AllData.pIdentity_3 (A := ThetaConstants.repEqZero.comapIffValuation A) (AllData.isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl n₀ q
      exact point P a hP) fun σ => by
    have h : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) = e.comp (algebraMap K AlgebraicNumbers) :=
      RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩
    refine ⟨map_zero W ▸ conj (h := h) (by simp only [map_zero]), fun z => ?_⟩
    obtain ⟨a, rfl⟩ := W.surjective z
    obtain ⟨x, hx⟩ : T a ∈ LinearMap.range p := range ▸ ⟨a, rfl⟩
    obtain ⟨x', q⟩ := intermediateFieldAlgebraicNumbers σ.1 h x
    obtain ⟨a', ha'⟩ : p x' ∈ LinearMap.range T := range ▸ ⟨x', rfl⟩
    exact ⟨W a', conj (hx ▸ ha' ▸ q)⟩
  have inj (C : OverSpecGrpGaloisData K) : Function.Injective (Pt.map C (i := algebraMap K AlgebraicNumbers) e rfl) :=
    AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation C) e rfl
  have param (R : MatrixMvPolynomialMatrixZeroLocus B) : ∃ a, Pt.map B e rfl R = F.exp (S (W a)) :=
    ((F.parameterExp.surj.comp (S.surjective.comp W.surjective)) _).imp fun _ => Eq.symm
  obtain ⟨u, hu⟩ := toRingHomEqAlgebraMap ch X.valuationConditionIff fun y R k => (param R).elim fun a ha =>
    X.mvPolynomialIdentity_10 ((rep a).2 ((coord R y _ ha).1 k))
  let φ (R : MatrixMvPolynomialMatrixZeroLocus B) : MatrixMvPolynomialMatrixZeroLocus A := Additive.ofMul (R.hom ≫ u)
  have key {R : MatrixMvPolynomialMatrixZeroLocus B} {a} (h : Pt.map B e rfl R = F.exp (S (W a))) : Pt.map A e rfl (φ R) = X.valuationIdentity_6 (T a) := by
    obtain ⟨y, k⟩ : ∃ y, ch.AevalIdentityCondition R.xIdentity_2 y :=
      ChartsAndUniformization.OverSpecOpensData.existsRelativeInequalityAt ⟨ch.1, ch.2, ch.3, ch.4, ch.5, ch.6, ch.7, ch.8⟩ R.xIdentity_2
    have r := (rep a).2 ((coord R y _ h).1 k)
    obtain ⟨P, k'⟩ := X.mvPolynomialIdentity_10 r
    rw [show φ R = P from hu y R P k k']
    exact (X.valuationIdentityIffForm e rfl k' _).2 r
  refine ⟨B, .mk' φ fun R R' => inj A ?_, ⟨(injective_iff_map_eq_zero _).2 fun R q => inj B ?_, u, fun _ => rfl⟩,
    F.dim_eq ▸ lt, fun P x h => ?_⟩
  · obtain ⟨a, ha⟩ := param R
    obtain ⟨a', ha'⟩ := param R'
    rw [map_add, key ha, key ha', key (a := a + a') (by simp only [map_add, ha, ha']), map_add, map_add]
  · obtain ⟨a, ha⟩ := param R
    rw [ha, map_zero, ker, mem, ← key ha]
    exact (congrArg _ q).trans (map_zero _)
  · obtain ⟨a, ha⟩ : p x ∈ LinearMap.range T := range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := point P a (ha ▸ h)
    obtain ⟨R, hR⟩ := aMemIntermediateField y _ hy
    exact ⟨R, inj A ((key hR).trans (ha ▸ h.symm))⟩

end ExplicitAbelianVarieties
