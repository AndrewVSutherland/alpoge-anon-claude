import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.ValueNeZero
import P.PointedCurveHeights.SmoothPlaneCurves.SumEqFinitePlace
import P.PointedCurveHeights.SmoothPlaneCurves.ValueNeCoeff
import P.PointedCurveHeights.SmoothPlaneCurves.ValueLeCoeff
import P.PointedCurveHeights.SmoothPlaneCurves.Subalgebra

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves
open GenusImpl NatCastSumXMulPderivTheory FinsumSetCoeEqFinsumMemOneLeZpowTheory FinprodDefFinsumMemEqZeroOfForallTheory











set_option maxHeartbeats 800000 in
theorem fIdentityMeasureTor : CellDataCondition_3 := by
  intro fIdentity gIdentity_8 metricStrictBound gb measureTor fs inf pointed δ r ε B hδ hε0 hSubMemPow coeffInProof_61 F _ _ hF G x hG hs hx0
  obtain ⟨Δ, hΔ⟩ := metricStrictBound δ (by omega)
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    have := hs F (RingHom.id F) ![1, 0, 0] (by simp) (by simp)
    exact one_ne_zero (congrFun this 0)
  set equivFinInProof : G.support → F := fun m => G.coeff m with constantHImpl
  have hFInProof_3 : 0 ≤ Height.logHeight equivFinInProof := Height.logHeight_nonneg _
  have hLdNonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hLe_58 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (4 : ℝ) ≤ ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have hsmImpl : (0 : ℝ) ≤ (small (genusImpl δ) : ℝ) := Nat.cast_nonneg _
  by_cases hx : x = 0
  · subst hx
    rw [Height.logHeight_zero, mul_zero]
    have : (0 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genusImpl δ)) := by positivity
    positivity

  have hAlgebraMapIdentity_24 : valueImpl Δ G ≠ 0 := valueNeZero_188 (by omega) hΔ G hG hs
  obtain ⟨X, ρ, hbrImpl, hpc, hgood, hHgoodPointed⟩ := pointed δ Δ hδ hΔ F G x hG hs hx0 hx
  have hSupportIdentity_23 : ∀ f : AbsoluteValue F ℝ, ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) :=
    fun f => coeffBound_5 f G hG0Impl
  choose mF isHomogeneousGt finitePlace_31 using hSupportIdentity_23
  set a : AbsoluteValue F ℝ → F := fun f => (G.coeff (mF f))⁻¹ with ha
  have hcF : ∀ f, G.coeff (mF f) ≠ 0 := fun f => MvPolynomial.mem_support_iff.mp (isHomogeneousGt f)
  have mulBoundInProof_34 : ∀ (f : AbsoluteValue F ℝ) m, f (a f * G.coeff m) ≤ 1 := by
    intro f m
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (finitePlace_31 f m) (f.nonneg _)
  set N : ℕ := 3 * (δ - 1) ^ 2 with hN
  set D : FinitePlace F → F := fun w => valueImpl Δ (C (a w.1) * G) with denInProof_12
  have hD : ∀ w, D w ≠ 0 := fun w => by
    simp only [denInProof_12, valueIdentity_26 hΔ]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hcF _))) hAlgebraMapIdentity_24
  have hDle : ∀ w : FinitePlace F, w (D w) ≤ 1 := fun w =>
    valueLeOne_3 w.1 (fun s t => w.add_le s t) Δ _ fun m => by rw [coeff_C_mul]; exact mulBoundInProof_34 w.1 m
  set g := genusImpl δ with hg
  have hsm0 : (small g : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  set S1 : Set (FinitePlace F) := {w | w (small g : F) ≠ 1} with hPts_2
  set S2Impl : Set (FinitePlace F) := {w | w (D w) < 1} with hPtsBivariate
  have hS1 : S1.Finite := FinitePlace.hasFiniteMulSupport hsm0
  have hS2 : S2Impl.Finite := by
    have hU : (⋃ m ∈ (G.support : Set (Fin 3 →₀ ℕ)),
        Function.mulSupport fun w : FinitePlace F => w (G.coeff m)).Finite :=
      Set.Finite.biUnion G.support.finite_toSet fun m hm =>
        FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    refine ((FinitePlace.hasFiniteMulSupport hAlgebraMapIdentity_24).union hU).subset ?_
    intro w hw
    by_contra h
    have h1 : w (valueImpl Δ G) = 1 := by
      by_contra h'
      exact h (Or.inl h')
    have h2 : ∀ m ∈ G.support, w (G.coeff m) = 1 := fun m hm => by
      by_contra h'
      exact h (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hm) h'))
    have ha1Impl : w (a w.1) = 1 := by
      change w.1 (G.coeff (mF w.1))⁻¹ = 1
      rw [map_inv₀]
      have := h2 _ (isHomogeneousGt w.1)
      change w.1 _ = 1 at this
      rw [this, inv_one]
    have : w (D w) = 1 := by
      change w.1 (valueImpl Δ (C (a w.1) * G)) = 1
      rw [valueIdentity_26 hΔ, map_mul, map_pow]
      change w (a w.1) ^ _ * w (valueImpl Δ G) = 1
      rw [ha1Impl, h1, one_pow, one_mul]
    exact (ne_of_lt hw) this
  set S := (hS1.union hS2).toFinset with hSdef
  have hZModDistinct_3 : ∀ w ∉ S, GoodReduction g (funcGtCardIdentity X) w.1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    refine hgood w (a w.1) (not_not.mp hw.1) (fun m => mulBoundInProof_34 w.1 m) ?_
    exact le_antisymm (hDle w) (not_lt.mp hw.2)
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hSupportEqBy_4, hsum⟩ := coeffInProof_61 F hF (funcGtCardIdentity X) S hpc hZModDistinct_3

  set φ : F →+* E := algebraMap F E with hDerivativeIdentity_4
  have hφ : Function.Injective φ := φ.injective
  set algebraMapInl_3 : Fin 3 → E := φ ∘ x with finitePlace_28
  have hxE : algebraMapInl_3 ≠ 0 := fun h => hx (funext fun i => hφ ((congrFun h i).trans (map_zero φ).symm))
  set inlInProof_2 : G.support → E := φ ∘ equivFinInProof with inlSupport
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty] : G.support ≠ ∅)
  have hgEImpl : inlInProof_2 ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hm0)
    (hφ ((congrFun h ⟨m0, hm0⟩).trans (map_zero φ).symm))
  set ackBound_4 := ρ.coeff 0 with ackBoundCoeff
  have kInProof : ackBound_4 ≠ 0 := hbrImpl.2.2.2.1.ne_zero
  set etaleCoordinates_4 := map φ G with etaleCoordinates_20
  have hGE : etaleCoordinates_4.IsHomogeneous δ := hG.map φ
  have insertInProof_7 : IsSmoothFormImpl etaleCoordinates_4 := isSmoothForm_2 φ G hs
  have hEtaleCoordinatesEqCoeff : ∀ m, etaleCoordinates_4.coeff m = φ (G.coeff m) := fun m => coeff_map φ G m
  have hAevalEqAlgebraMap_9 : ∀ t : E, valueImpl Δ (C t * etaleCoordinates_4) = t ^ N * φ (valueImpl Δ G) := fun t => by
    rw [valueIdentity_26 hΔ, etaleCoordinates_20, valueEqAlgebraMap]
  set lx : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ i, f (algebraMapInl_3 i)) with hLogLeLx
  set logLeNatAbs : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ m, f (inlInProof_2 m)) with hlg
  set logDiscr : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ (valueImpl Δ G))) with hOneLeLogDiscr
  set lR : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ ackBound_4)) with logInProof_159
  set b : AbsoluteValue E ℝ → ℝ := fun f => N * logLeNatAbs f - logDiscr f with hb
  have hAevalEqZero : ∀ f : AbsoluteValue E ℝ, 0 < ⨆ i, f (algebraMapInl_3 i) := fun f => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxE
    exact lt_of_lt_of_le (f.pos hj) (le_ciSup (f := fun i => f (algebraMapInl_3 i)) (Set.finite_range _).bddAbove j)
  have hcomapInProof_2 : ((δ - 3 : ℕ) : ℝ) = (δ : ℝ) - 3 := by rw [Nat.cast_sub hδ]; norm_num
  have realInProof_33 : (N : ℝ) = 3 * ((δ : ℝ) - 1) ^ 2 := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ δ)]; ring
  have hSupportMembership_5 : ∀ (f : AbsoluteValue E ℝ) (m₀ : Fin 3 →₀ ℕ), m₀ ∈ G.support →
      (∀ m, f (φ (G.coeff m)) ≤ f (φ (G.coeff m₀))) → (⨆ m, f (inlInProof_2 m)) = f (φ (G.coeff m₀)) := by
    intro f m₀ hm₀ hmax
    have : Nonempty G.support := ⟨⟨m₀, hm₀⟩⟩
    exact le_antisymm (ciSup_le fun m => hmax m) (le_ciSup (f := fun m : G.support => f (inlInProof_2 m))
      (Set.finite_range _).bddAbove ⟨m₀, hm₀⟩)

  set C₁ : ℝ := (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 with hC₁
  have hinf : ∀ v : InfinitePlace E, ((δ : ℝ) - 3) * lx v.1 + Real.log (v (μ v)) + lR v.1 + logLeNatAbs v.1 ≤
      b v.1 / 2 + Real.log C₁ / 2 ∧ -b v.1 ≤ Real.log (2 ^ (3 * δ) ^ 5) := by
    intro v
    obtain ⟨ι, hι⟩ := hμ v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', hLamBound_4, hy1, hz1Impl, hyWImpl, hzWImpl, hc, hcXImpl, hH, hHImpl, hNeInProof, heq⟩ :=
      hHgoodPointed E v.1 ι (μ v) hι
    have hEtaleCoordinatesNeMapInjective : etaleCoordinates_4 ≠ 0 := fun h => hG0Impl (map_injective φ hφ (by rw [← etaleCoordinates_20, h, map_zero]))
    obtain ⟨mv, algebraMapInProof_147, hCoeffBoundEtaleCoordinates⟩ := coeffBound_5 v.1 etaleCoordinates_4 hEtaleCoordinatesNeMapInjective
    have hcvImpl : etaleCoordinates_4.coeff mv ≠ 0 := MvPolynomial.mem_support_iff.mp algebraMapInProof_147
    have hSupportEqBy_25 : mv ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact hcvImpl (by rw [hEtaleCoordinatesEqCoeff, h, map_zero])
    have hbdImpl := DerivativeIterateCoeffCrossProductTheory.valueLeCoeff hδ hΔ gb inf v etaleCoordinates_4 hGE insertInProof_7 (etaleCoordinates_4.coeff mv)⁻¹
      (inv_ne_zero hcvImpl) (fun m => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hCoeffBoundEtaleCoordinates m) (v.1.nonneg _))
      algebraMapInl_3 hxE X' ρ' c y z n H H' hb' hy1 hz1Impl hyWImpl hzWImpl hc hcXImpl hH hHImpl hNeInProof heq
    rw [hAevalEqAlgebraMap_9, map_mul, map_pow] at hbdImpl
    have hμ0 : μ v ≠ 0 := hι.1
    have hA0Impl : 0 < v (etaleCoordinates_4.coeff mv) := v.pos_iff.mpr hcvImpl
    have hA : 0 < v (etaleCoordinates_4.coeff mv)⁻¹ := v.pos_iff.mpr (inv_ne_zero hcvImpl)
    have hV : 0 < v (φ (valueImpl Δ G)) := v.pos_iff.mpr ((map_ne_zero φ).mpr hAlgebraMapIdentity_24)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [hLamBound_4]; exact v.pos_iff.mpr (mul_ne_zero hμ0 ((map_ne_zero φ).mpr kInProof))
    have hValueNonneg_30 : Real.log (v (ρ'.coeff 0)) = Real.log (v (μ v)) + lR v.1 := by
      rw [hLamBound_4, map_mul, Real.log_mul (v.pos_iff.mpr hμ0).ne' (v.pos_iff.mpr ((map_ne_zero φ).mpr kInProof)).ne']
      rfl
    have hsup : (⨆ m, v.1 (inlInProof_2 m)) = v (etaleCoordinates_4.coeff mv) := by
      rw [hSupportMembership_5 v.1 mv hSupportEqBy_25 fun m => by rw [← hEtaleCoordinatesEqCoeff, ← hEtaleCoordinatesEqCoeff]; exact hCoeffBoundEtaleCoordinates m, hEtaleCoordinatesEqCoeff]
      rfl
    have hlg : logLeNatAbs v.1 = -Real.log (v (etaleCoordinates_4.coeff mv)⁻¹) := by
      rw [map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hlb := logIdentity_6 (δ - 3) N (hAevalEqZero v.1) hP hA hV hbdImpl.2
    have hLogEqBy_78 := Real.log_le_log (by positivity) hbdImpl.1
    rw [Real.log_mul (by positivity) hV.ne', Real.log_pow] at hLogEqBy_78
    rw [hcomapInProof_2] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (algebraMapInl_3 i)) := rfl
    have e2 : logDiscr v.1 = Real.log (v (φ (valueImpl Δ G))) := rfl
    have e3Impl : b v.1 = N * logLeNatAbs v.1 - logDiscr v.1 := rfl
    have e5 : Real.log C₁ = Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) := rfl
    have e6 : b v.1 = -(N * Real.log (v (etaleCoordinates_4.coeff mv)⁻¹)) - logDiscr v.1 := by rw [e3Impl, hlg]; ring
    rw [e1, e6, e5, hlg, e2]
    constructor <;> linarith
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ CoversAndRothBounds.aevalEqZero_3 E {w} := by
    intro v
    have : v ∈ CoversAndRothBounds.aevalEqZero_3 E (Set.univ : Set (FinitePlace F)) := by rw [(gIdentity_8.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, w, rfl, hw⟩
  have htrImpl := (gIdentity_8.2.2.1 F E).2.2
  set q : FinitePlace E → ℝ := fun v => ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + logLeNatAbs v.1 with hq
  set bindEqAlgebraMap : FinitePlace E → ℝ := fun v => b v.1 with hbF
  have hFinitePlace_2 : ∀ w v, v ∈ CoversAndRothBounds.aevalEqZero_3 E {w} → bindEqAlgebraMap v = -Real.log (v (φ (D w))) ∧
      q v ≤ -Real.log (v (φ (D w))) / 2 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0) := by
    intro w v hvImpl
    obtain ⟨ι, hι⟩ := hν v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', hLamBound_4, hy1, hz1Impl, hyWImpl, hzWImpl, hc, hcXImpl, hH, hHImpl, hNeInProof, heq⟩ :=
      hHgoodPointed E v.1 ι (ν v) hι
    have hbdImpl := NumberFieldMvPolynomialCondition_88.valueNeCoeff hδ hΔ gIdentity_8 fs measureTor w v hvImpl G hG hs (a w.1) (mulBoundInProof_34 w.1)
      algebraMapInl_3 hxE X' ρ' c y z hb' hc hcXImpl hyWImpl hzWImpl
    have hc0 : φ (G.coeff (mF w.1)) ≠ 0 := (map_ne_zero φ).mpr (hcF _)
    have hpos : 0 < v (φ (G.coeff (mF w.1))) := FinitePlace.pos_iff.mpr hc0
    have hvle : ∀ m, v (φ (G.coeff m)) ≤ v (φ (G.coeff (mF w.1))) := fun m => by
      have h1 := ((htrImpl w v hvImpl (a w.1 * G.coeff m)).1).mpr (mulBoundInProof_34 w.1 m)
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at h1
      rwa [inv_mul_le_one₀ hpos] at h1
    have hsup : (⨆ m, v.1 (inlInProof_2 m)) = v (φ (G.coeff (mF w.1))) := hSupportMembership_5 v.1 (mF w.1) (isHomogeneousGt w.1) hvle
    have hA : 0 < v (φ (a w.1)) := by rw [map_inv₀, map_inv₀]; exact inv_pos.mpr hpos
    have hlg : logLeNatAbs v.1 = -Real.log (v (φ (a w.1))) := by
      rw [map_inv₀, map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have realInProof_32 : ν v ≠ 0 := hι.1
    have hV : 0 < v (φ (valueImpl Δ G)) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr hAlgebraMapIdentity_24)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [hLamBound_4]; exact FinitePlace.pos_iff.mpr (mul_ne_zero realInProof_32 ((map_ne_zero φ).mpr kInProof))
    have hValueNonneg_30 : Real.log (v (ρ'.coeff 0)) = Real.log (v (ν v)) + lR v.1 := by
      rw [hLamBound_4, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr realInProof_32).ne'
        (FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr kInProof)).ne']
      rfl
    have hDv : v (φ (D w)) = v (φ (a w.1)) ^ N * v (φ (valueImpl Δ G)) := by
      change v (φ (valueImpl Δ (C (a w.1) * G))) = _
      rw [valueIdentity_26 hΔ, map_mul, map_pow, map_mul, map_pow]
    have hLogIdentity_288 : Real.log (v (φ (D w))) = N * Real.log (v (φ (a w.1))) + Real.log (v (φ (valueImpl Δ G))) := by
      rw [hDv, Real.log_mul (by positivity) hV.ne', Real.log_pow]
    have h1 := hbdImpl.1
    rw [show v (algebraMap F E (valueImpl Δ (C (a w.1) * G))) = v (φ (a w.1)) ^ N * v (φ (valueImpl Δ G)) from hDv] at h1
    have hlb := logIdentity_6 (C := 1) (δ - 3) N (hAevalEqZero v.1) hP hA hV h1
    rw [hcomapInProof_2, Real.log_one] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (algebraMapInl_3 i)) := rfl
    have e2 : logDiscr v.1 = Real.log (v (φ (valueImpl Δ G))) := rfl
    have e3Impl : bindEqAlgebraMap v = N * logLeNatAbs v.1 - logDiscr v.1 := rfl
    have e4 : q v = ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + logLeNatAbs v.1 := rfl
    refine ⟨by rw [e3Impl, hLogIdentity_288, hlg, e2]; ring, by rw [e4, hLogIdentity_288, e1, hlg]; linarith, fun hs2Impl => ?_⟩
    have hLogNonposIdentity := logNonpos (δ - 3) (hAevalEqZero v.1) hP hA (hbdImpl.2 hs2Impl)
    rw [hcomapInProof_2] at hLogNonposIdentity
    rw [e4, e1, hlg]
    linarith

  have hEqInProof_46 : φ ackBound_4 ≠ 0 := (map_ne_zero φ).mpr kInProof
  have hTotalDegreeLeE : φ (valueImpl Δ G) ≠ 0 := (map_ne_zero φ).mpr hAlgebraMapIdentity_24
  have hsx : (Function.support fun v : FinitePlace E => lx v.1).Finite := supportGtLog_5 algebraMapInl_3 hxE
  have hsg : (Function.support fun v : FinitePlace E => logLeNatAbs v.1).Finite := supportGtLog_5 inlInProof_2 hgEImpl
  have zMod_271 : (Function.support fun v : FinitePlace E => Real.log (v (ν v))).Finite :=
    hSupportEqBy_4.subset fun v hvImpl h1 => hvImpl (by show Real.log (v (ν v)) = 0; rw [show v (ν v) = 1 from h1, Real.log_one])
  have hSMemR : (Function.support fun v : FinitePlace E => lR v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport hEqInProof_46).subset fun v hvImpl h1 =>
      hvImpl (by change Real.log (v (φ ackBound_4)) = 0; rw [show v (φ ackBound_4) = 1 from h1, Real.log_one])
  have boundedDegree_140 : (Function.support fun v : FinitePlace E => logDiscr v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport hTotalDegreeLeE).subset fun v hvImpl h1 =>
      hvImpl (by change Real.log (v (φ (valueImpl Δ G))) = 0; rw [show v (φ (valueImpl Δ G)) = 1 from h1, Real.log_one])
  have hSupportIdentity_10 : (Function.support fun v : FinitePlace E => ((δ : ℝ) - 3) * lx v.1).Finite :=
    hsx.subset (Function.support_mul_subset_right _ _)
  have hsg' : (Function.support fun v : FinitePlace E => (N : ℝ) * logLeNatAbs v.1).Finite :=
    hsg.subset (Function.support_mul_subset_right _ _)
  have hUnionIdentity := (hSupportIdentity_10.union zMod_271).subset (Function.support_add _ _)
  have hUnionIdentity_14 := (hUnionIdentity.union hSMemR).subset (Function.support_add _ _)
  have hsq : (Function.support q).Finite := (hUnionIdentity_14.union hsg).subset (Function.support_add _ _)
  have hsbImpl : (Function.support bindEqAlgebraMap).Finite := (hsg'.union boundedDegree_140).subset (Function.support_sub _ _)
  have hIdealIdentity_2 : ∑ᶠ v, q v = ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 + ∑ᶠ v : FinitePlace E, Real.log (v (ν v)) +
      ∑ᶠ v : FinitePlace E, lR v.1 + ∑ᶠ v : FinitePlace E, logLeNatAbs v.1 := by
    rw [mul_finsum, ← finsum_add_distrib hSupportIdentity_10 zMod_271, ← finsum_add_distrib hUnionIdentity hSMemR, ← finsum_add_distrib hUnionIdentity_14 hsg]
  have modelInProof_49 : ∑ᶠ v, bindEqAlgebraMap v = N * ∑ᶠ v : FinitePlace E, logLeNatAbs v.1 - ∑ᶠ v : FinitePlace E, logDiscr v.1 := by
    rw [mul_finsum, ← finsum_sub_distrib hsg' boundedDegree_140]
  have hacc := finrankLeSum gIdentity_8 q bindEqAlgebraMap hsq hsbImpl D hD hDle hS2 (fun w v hvImpl => (hFinitePlace_2 w v hvImpl).1)
    (fun w v hvImpl => (hFinitePlace_2 w v hvImpl).2.1) (fun w v hvImpl => (hFinitePlace_2 w v hvImpl).2.2) ε hε0
  set toLexInProof := ∑ v : InfinitePlace E, (v.mult : ℝ) * lx v.1
  set subringInProof_21 := ∑ v : InfinitePlace E, (v.mult : ℝ) * logLeNatAbs v.1
  set LiftSubringCondition := ∑ v : InfinitePlace E, (v.mult : ℝ) * logDiscr v.1
  set IR := ∑ v : InfinitePlace E, (v.mult : ℝ) * lR v.1
  set infinitePlaceMult_15 := ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))
  set T := ∑ v : InfinitePlace E, (v.mult : ℝ) * b v.1
  set L := Real.log (2 ^ (3 * δ) ^ 5 : ℝ)
  have hme : (∑ v : InfinitePlace E, (v.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hT : T = N * subringInProof_21 - LiftSubringCondition := by
    simp only [T, subringInProof_21, LiftSubringCondition, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hb]; ring
  have hExpEqBy_21 : -(finrank ℚ E * L) ≤ T := by
    rw [← hme, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by nlinarith [(hinf v).2, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hIq : ((δ : ℝ) - 3) * toLexInProof + infinitePlaceMult_15 + IR + subringInProof_21 ≤ T / 2 + finrank ℚ E * (Real.log C₁ / 2) := by
    rw [← hme, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [(hinf v).1, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hhx : Height.logHeight algebraMapInl_3 = toLexInProof + ∑ᶠ v : FinitePlace E, lx v.1 := heightEqInfinitePlace algebraMapInl_3 hxE
  have hMulEqOne_3 : Height.logHeight inlInProof_2 = subringInProof_21 + ∑ᶠ v : FinitePlace E, logLeNatAbs v.1 := heightEqInfinitePlace inlInProof_2 hgEImpl
  have hValueEqZero_17 : IR + ∑ᶠ v : FinitePlace E, lR v.1 = 0 := infinitePlaceEqZero_2 (φ ackBound_4) hEqInProof_46
  have hpD : LiftSubringCondition + ∑ᶠ v : FinitePlace E, logDiscr v.1 = 0 := infinitePlaceEqZero_2 (φ (valueImpl Δ G)) hTotalDegreeLeE
  have hex : Height.logHeight algebraMapInl_3 = finrank F E * Height.logHeight x := fIdentity F E (Fin 3) x
  have equivFinInProof_5 : Height.logHeight inlInProof_2 = finrank F E * Height.logHeight equivFinInProof := fIdentity F E G.support equivFinInProof

  set finrankInProof_39 : ℝ := (finrank F E : ℝ) with finrankInProof_35
  set natStarIdentityGt : ℝ := (finrank ℚ F : ℝ) with hHcoordEachIdentity
  set contDiffAtInProof : ℝ := (finrank ℚ E : ℝ) with hSubmoduleIdentity_3
  have hMulIdentity_366 : contDiffAtInProof = natStarIdentityGt * finrankInProof_39 := by
    rw [hSubmoduleIdentity_3, hHcoordEachIdentity, finrankInProof_35, ← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hFinrankPosIdentity_2 : 0 < finrankInProof_39 := by rw [finrankInProof_35]; exact_mod_cast Module.finrank_pos
  set ld := Real.log |(NumberField.discr F : ℝ)| with logNumberField_5
  set pS := primeSum ((S : Set (FinitePlace F))) with logIdealFinitePlace_2
  set hPowOne := primeSum S1 with logIdeal_16
  set logIdealFinitePlace_3 := primeSum {w : FinitePlace F | w (D w) < 1} with logIdealFinitePlace
  have hSc : ((S : Set (FinitePlace F))) = S1 ∪ S2Impl := Set.Finite.coe_toFinset _
  have hpS : pS ≤ hPowOne + logIdealFinitePlace_3 := by
    have hU := logIdealBound_7 gIdentity_8 hS1 hS2
    rw [logIdealFinitePlace_2, hSc]
    exact hU
  have hLogEqSmall : hPowOne ≤ natStarIdentityGt * Real.log (small g) := logIdealLeFinrank (small g) (Nat.factorial_pos _)
  have hSumEqHeight : ∑ᶠ v, bindEqAlgebraMap v = N * Height.logHeight inlInProof_2 - T := by
    rw [modelInProof_49, hMulEqOne_3, hT]; linear_combination (-1 : ℝ) * hpD
  rw [hSumEqHeight] at hacc
  have h3 : ((δ : ℝ) - 3) * Height.logHeight algebraMapInl_3 = ((δ : ℝ) - 3) * toLexInProof + ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 := by
    rw [hhx, mul_add]
  have hY : ((δ : ℝ) - 3) * Height.logHeight algebraMapInl_3 + Height.logHeight inlInProof_2 ≤ T / 2 + contDiffAtInProof * (Real.log C₁ / 2) +
      (1 + ε) * (N * Height.logHeight inlInProof_2 - T) - finrankInProof_39 * (1 + ε) * logIdealFinitePlace_3 + finrankInProof_39 * ((1 + ε) * (pS + ld) + B) := by
    linarith [hIq, hacc, hsum, hValueEqZero_17, hIdealIdentity_2, hMulEqOne_3, h3]
  set Z : ℝ := (1 + ε) * N * Height.logHeight equivFinInProof + natStarIdentityGt * ((1 / 2 + ε) * L + Real.log C₁ / 2) +
    (1 + ε) * (natStarIdentityGt * Real.log (small g) + ld) + B with hZImpl
  have key : finrankInProof_39 * (((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight equivFinInProof) ≤ finrankInProof_39 * Z := by
    have colIdentityMemValuationSubring := mul_le_mul_of_nonneg_left hExpEqBy_21 (by positivity : (0 : ℝ) ≤ 1 / 2 + ε)
    have BinaryPolynomialImpl := mul_le_mul_of_nonneg_left hpS (by positivity : (0 : ℝ) ≤ finrankInProof_39 * (1 + ε))
    have subIff := mul_le_mul_of_nonneg_left hLogEqSmall (by positivity : (0 : ℝ) ≤ finrankInProof_39 * (1 + ε))
    rw [hex, equivFinInProof_5, hMulIdentity_366] at hY
    rw [hMulIdentity_366] at colIdentityMemValuationSubring
    rw [hZImpl]
    ring_nf at hY colIdentityMemValuationSubring BinaryPolynomialImpl subIff ⊢
    linarith
  have h1 : ((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight equivFinInProof ≤ Z := le_of_mul_le_mul_left key hFinrankPosIdentity_2

  have hsm1 : (1 : ℝ) ≤ (small g : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hRBound_5 : natStarIdentityGt ≤ r := by rw [hHcoordEachIdentity]; exact_mod_cast hF
  rw [hZImpl, realInProof_33] at h1
  exact expBound_8 δ r hδ ε B hε0 hSubMemPow (small g) hsm1 _ _ ld natStarIdentityGt hLdNonneg (by positivity) hRBound_5 h1

end Arithmetic.MilnorWood.PlaneCurves
