import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace powerSeriesCoeffZeroEq

theorem powEqPowerSeries {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (c : PowerSeries k) (b : k)
    (hb : b ≠ 0) (hc : PowerSeries.constantCoeff c = b ^ 2) :
    ∃ s : PowerSeries k, s ^ 2 = c ∧ PowerSeries.constantCoeff s = b := by
  have h1 : Polynomial.eval (PowerSeries.C b) (Polynomial.X ^ 2 - Polynomial.C c) ∈
      Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [hc]
  have h3 : IsUnit ((Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k)}))
      (Polynomial.eval (PowerSeries.C b)
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C c)))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hb]
    rw [one_add_one_eq_two]
    exact h2
  obtain ⟨s, hs, hsbImpl⟩ := HenselianRing.is_henselian
    (I := Ideal.span {(PowerSeries.X : PowerSeries k)})
    (Polynomial.X ^ 2 - Polynomial.C c) (Polynomial.monic_X_pow_sub_C c two_ne_zero)
    (PowerSeries.C b) h1 h3
  refine ⟨s, ?_, ?_⟩
  · have := hs.eq_zero
    simpa [sub_eq_zero] using this
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hsbImpl
    simpa [sub_eq_zero] using hsbImpl

theorem hahnSeriesIdentity_3 {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have hNeInProof : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists hNeInProof).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def ratFunc_39 (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem ratFuncEqHahnSeries_2 {k : Type} [Field k] (p : k[X]) :
    ratFunc_39 k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (ratFunc_39 k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ratFunc_39, LaurentSeries.algebraMap_apply]
    · simp [ratFunc_39]
  exact DFunLike.congr_fun e p

theorem injectiveRatFunc {k : Type} [Field k] : Function.Injective (ratFunc_39 k) := by
  intro p q h
  rw [ratFuncEqHahnSeries_2, ratFuncEqHahnSeries_2] at h
  exact Polynomial.coe_injective k (HahnSeries.ofPowerSeries_injective h)

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (ratFunc_39 k).comp (Polynomial.aeval (X + C a))

theorem injectiveShift {k : Type} [Field k] (a : k) : Function.Injective (shift a) := by
  intro p q h
  have h' := injectiveRatFunc h
  have e : ∀ r : k[X], (Polynomial.aeval (X + C a) r).comp (X - C a) = r := by
    intro r
    rw [← Polynomial.comp_eq_aeval, Polynomial.comp_assoc]
    simp
  rw [← e p, ← e q]
  exact congrArg _ h'

theorem shiftEqWittVector {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, ratFuncEqHahnSeries_2, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem intermediateFieldEqShift {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (hx : Transcendental k x) (a : k) :
    ∃ φ : k⟮x⟯ →ₐ[k] k⸨X⸩, φ (IntermediateField.AdjoinSimple.gen k x) = shift a X := by
  have hφ : nonZeroDivisors k[X] ≤ (nonZeroDivisors k⸨X⸩).comap (shift a) := by
    intro p hp
    refine mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero hp ?_
    exact injectiveShift a (h.trans (map_zero _).symm)
  refine ⟨(RatFunc.liftAlgHom (shift a) hφ).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : k⟮x⟯ →ₐ[k] RatFunc k), ?_⟩
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, RatFunc.algEquivOfTranscendental_symm_gen,
    RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, map_one, div_one]

end powerSeriesCoeffZeroEq

theorem powerSeriesCoeffZeroEq : EvalConditionSubalgebraCondition_4 := by
  intro hN k K _ _ _ G x y h2 hsep hdegImpl hH a b hb hab
  have hfin := (hN k K G x y h2 hsep hdegImpl hH).1
  obtain ⟨hx, hy2, htop⟩ := hH
  obtain ⟨φ, hφ⟩ := powerSeriesCoeffZeroEq.intermediateFieldEqShift x hx a
  obtain ⟨s, hs2Impl, hs0⟩ := powerSeriesCoeffZeroEq.powEqPowerSeries h2
    ((G.comp (X + C a) : k[X]) : PowerSeries k) b hb (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simp [hab])
  set S := HahnSeries.ofPowerSeries ℤ k s with hSdef
  set g : k⟮x⟯ := aeval (IntermediateField.AdjoinSimple.gen k x) G with hgdef
  have hg : algebraMap k⟮x⟯ K g = aeval x G := by
    rw [hgdef, ← Polynomial.aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hφg : φ g = powerSeriesCoeffZeroEq.shift a G := by
    rw [hgdef, ← Polynomial.aeval_algHom_apply, hφ, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply]
  have hS : S ^ 2 = powerSeriesCoeffZeroEq.shift a G := by
    rw [hSdef, ← map_pow, hs2Impl, ← powerSeriesCoeffZeroEq.ratFuncEqHahnSeries_2]
    simp [powerSeriesCoeffZeroEq.shift, Polynomial.comp_eq_aeval]
  have hyg : aeval y (X ^ 2 - C g : (k⟮x⟯)[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hg, hy2, sub_self]
  have hIsIntegralIdentity_2 : IsIntegral k⟮x⟯ y := ⟨X ^ 2 - C g, monic_X_pow_sub_C g two_ne_zero, hyg⟩
  have hadj : IntermediateField.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact htop
  obtain ⟨pb, hgen⟩ : ∃ pb : PowerBasis k⟮x⟯ K, pb.gen = y :=
    ⟨(IntermediateField.adjoin.powerBasis hIsIntegralIdentity_2).map
      ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv), rfl⟩
  have hminImpl : minpoly k⟮x⟯ y = X ^ 2 - C g := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hIsIntegralIdentity_2)
      (monic_X_pow_sub_C g two_ne_zero) (minpoly.dvd _ y hyg) ?_).symm
    rw [natDegree_X_pow_sub_C, ← hgen, pb.natDegree_minpoly, ← pb.finrank, hfin]
  let _ : Algebra k⟮x⟯ k⸨X⸩ := φ.toRingHom.toAlgebra
  have oneLeExpExp : aeval S (minpoly k⟮x⟯ pb.gen) = 0 := by
    rw [hgen, hminImpl, map_sub, map_pow, aeval_X, aeval_C, hS]
    show powerSeriesCoeffZeroEq.shift a G - φ g = 0
    rw [hφg, sub_self]
  have hjy : pb.lift S oneLeExpExp y = S := by
    have := pb.lift_gen S oneLeExpExp
    rwa [hgen] at this
  have hAlgebraMapIdentity_12 : pb.lift S oneLeExpExp x = φ (IntermediateField.AdjoinSimple.gen k x) := by
    have e := (pb.lift S oneLeExpExp).commutes (IntermediateField.AdjoinSimple.gen k x)
    rwa [IntermediateField.AdjoinSimple.algebraMap_gen] at e
  have hordImpl := powerSeriesCoeffZeroEq.hahnSeriesIdentity_3 s (by rw [hs0]; exact hb)
  have hcomm : ∀ r : k, pb.lift S oneLeExpExp (algebraMap k K r) = algebraMap k k⸨X⸩ r := by
    intro r
    rw [IsScalarTower.algebraMap_apply k k⟮x⟯ K r, AlgHom.commutes]
    exact φ.commutes r
  refine ⟨{ toRingHom := (pb.lift S oneLeExpExp).toRingHom, commutes' := hcomm }, ?_, ?_, ?_, hb⟩
  · show pb.lift S oneLeExpExp x = _
    rw [hAlgebraMapIdentity_12, hφ, powerSeriesCoeffZeroEq.shiftEqWittVector]
  · show (pb.lift S oneLeExpExp y).order = 0
    rw [hjy]
    exact hordImpl.1
  · show (pb.lift S oneLeExpExp y).coeff 0 = b
    rw [hjy, hordImpl.2, hs0]

end Arithmetic.MilnorWood.SharpnessExamples
