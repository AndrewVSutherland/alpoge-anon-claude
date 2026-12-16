import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleFinrankCondition
import P.EllipticTranscendence.IsogenyEstimates.PowerSeries
import P.EllipticTranscendence.IsogenyEstimates.NLePow
import P.EllipticTranscendence.IsogenyEstimates.Trunc

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.L.ZmultiplesFiniteZmultiplesTheory

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem mvPolynomialIdentity_26 {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem mvPolynomialIdentity_45 (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, MvPolynomial.pderiv_X]

theorem mvPolynomialIdentity_617 (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, mvPolynomialIdentity_45 n]

theorem mvPolynomialIdentity_644 (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mvPolynomialIdentity_617, ih]

theorem mvPolynomialIdentity_435 {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : CharpolyCarrier ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    mvPolynomialIdentity_644, MvPolynomial.aeval_map_algebraMap]

theorem valuationSubringEqOne_2 {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem mvPolynomialEqZero_91 (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : CharpolyCarrier ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from oneIdentity_50 ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem nLePow_22 {F : Type} [Field F] [NumberField F] (N M : ℕ) (analyticAtInProof : F) (y : Fin 5 → F)
    (coreInProof_101 : Core.IntermediateFieldSubmoduleMatrixData y M) (hy0 : y 0 = analyticAtInProof) (coreAnalyticAt rationalInProof_9 rationalInProof_10 : PowerSeries F) (powerSeries_60 : Fin 5 → PowerSeries F)
    (hPowerSeriesIdentity_9 : coreAnalyticAt = PowerSeries.C analyticAtInProof + PowerSeries.X)
    (hT : (weierstrassCurveSubmodule (laurentSeries coreAnalyticAt)).toAffine.Nonsingular (laurentSeries rationalInProof_9) (laurentSeries rationalInProof_10))
    (hordImpl : addOrderOf (Point.some _ _ hT) = N) (extInProof_19 : 5 ≤ N)
    (laurentSeries_10 : ∀ i, laurentSeries (powerSeries_60 i) = elimGt (laurentSeries coreAnalyticAt) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (hPowerSeriesIdentity_27 : ∀ i, powerSeries_60 i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := laurentSeries coreAnalyticAt
  let toAffinePoint_51 : (weierstrassCurveSubmodule ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have hMaxEqAdd : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C analyticAtInProof + Polynomial.X) = ℓ := by
      simp only [g, ℓ, hPowerSeriesIdentity_9, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C analyticAtInProof + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, hMaxEqAdd, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, laurentSeries rationalInProof_9, laurentSeries rationalInProof_10}
  have hMem_41 : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : laurentSeries rationalInProof_9 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have isAlgebraicInProof_148 : laurentSeries rationalInProof_10 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, hMem_41⟩
  let algebraMapInl_3 : E := ⟨laurentSeries rationalInProof_9, hxE⟩
  let normBoundInProof : E := ⟨laurentSeries rationalInProof_10, isAlgebraicInProof_148⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (weierstrassCurveSubmodule lE).toAffine.Nonsingular algebraMapInl_3 normBoundInProof := by
    have := map_nonsingular (weierstrassCurveSubmodule lE).toAffine (f := φ) Subtype.val_injective algebraMapInl_3 normBoundInProof
    rw [show (weierstrassCurveSubmodule lE).toAffine.map φ = weierstrassCurveSubmodule ℓ by ext <;> simp [weierstrassCurveSubmodule, arrIdentity, φ, lE]] at this
    exact this.1 hT
  let SubmonoidEndIntermediateField_4 : (weierstrassCurveSubmodule lE).toAffine.Point := Point.some algebraMapInl_3 normBoundInProof hE
  obtain ⟨m, hinj, hptImpl⟩ := IsogenyEstimates.C.submoduleToAffine E (LaurentSeries F) φ lE
  have hMulLeT : m SubmonoidEndIntermediateField_4 = toAffinePoint_51 := by
    obtain ⟨h', e⟩ := hptImpl algebraMapInl_3 normBoundInProof hE
    rw [e]; rfl
  have hAddOrderOfIdentity_8 : addOrderOf SubmonoidEndIntermediateField_4 = N := by
    rw [← addOrderOf_injective m hinj SubmonoidEndIntermediateField_4, hMulLeT]; exact hordImpl
  have hAddSubgroupIdentity_3 : (AddSubgroup.zmultiples SubmonoidEndIntermediateField_4).map m = AddSubgroup.zmultiples toAffinePoint_51 := by
    rw [AddMonoidHom.map_zmultiples, hMulLeT]; rfl
  haveI : Finite (AddSubgroup.zmultiples SubmonoidEndIntermediateField_4) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, hAddOrderOfIdentity_8 ▸ addOrderOf_nsmul_eq_zero SubmonoidEndIntermediateField_4⟩).finite_zmultiples
  have hElimGtIdentity_2 : ∀ i, φ (elimGt lE (AddSubgroup.zmultiples SubmonoidEndIntermediateField_4) i) = elimGt ℓ (AddSubgroup.zmultiples toAffinePoint_51) i := by
    intro i
    rw [← elimGtIdentity φ lE m hptImpl hinj, hAddSubgroupIdentity_3]; rfl
  have hLENeZero : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, pointSubmodule SubmonoidEndIntermediateField_4, IsogenyEstimates.V.pointSubmodule_2 SubmonoidEndIntermediateField_4} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine nLePow_11 hLENeZero SubmonoidEndIntermediateField_4 N M hAddOrderOfIdentity_8 (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, hG0Impl, differentiableAtInProof_33, hGj⟩ := coreInProof_101 i hi
  refine ⟨G, hG0Impl, differentiableAtInProof_33, ?_⟩
  apply φ.injective
  rw [map_zero, mvPolynomialIdentity_26 φ]
  have hfunImpl : φ ∘ ![lE, elimGt lE (AddSubgroup.zmultiples SubmonoidEndIntermediateField_4) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![coreAnalyticAt, powerSeries_60 i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hElimGtIdentity_2 i]; exact (laurentSeries_10 i).symm
  rw [hfunImpl, ← mvPolynomialIdentity_26]
  suffices hps : MvPolynomial.aeval ![coreAnalyticAt, powerSeries_60 i] G = 0 by rw [hps, map_zero]
  let α : CharpolyCarrier ℚ →+* F := (MvPolynomial.aeval y : CharpolyCarrier ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (IsogenyEstimates.G.powerSeriesCoeffDerivative (CharpolyCarrier ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have hXIdentity_4 : Ψ (MvPolynomial.X 0) = coreAnalyticAt := by
    rw [hΨ, hPowerSeriesIdentity_9]
    ext j
    simp only [IsogenyEstimates.G.powerSeries_11, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from oneIdentity_50 ℚ]
    · rw [mvPolynomialEqZero_91, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have hMvPolynomialIdentity_105 : Ψ (MvPolynomial.X i) = powerSeries_60 i := by
    rw [hΨ, hPowerSeriesIdentity_27 i]
    unfold IsogenyEstimates.G.powerSeries_11
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [mvPolynomialIdentity_435]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [IsogenyEstimates.G.powerSeries_11, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [hGj j, smul_zero]
  rw [mvPolynomialIdentity_26 Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![coreAnalyticAt, powerSeries_60 i] by
    funext k; fin_cases k
    · exact hXIdentity_4
    · exact hMvPolynomialIdentity_105] at hz

end

end IsogenyEstimates.L.ZmultiplesFiniteZmultiplesTheory

namespace IsogenyEstimates.L

open Polynomial IntermediateField WeierstrassCurve.Affine ZmultiplesFiniteZmultiplesTheory

theorem analyticAtValuationSubring : SubmoduleFinrankCondition := by
  intro F _ _ _ N M analyticAtInProof x1 y1Impl h hAlgebraMapNeZero hl1Impl extInProof_19 hordImpl coreInProof_101
  classical
  have hU : ValuationAnalyticAtCondition (⊤ : ValuationSubring F) analyticAtInProof N :=
    ⟨valuationSubringEqOne_2 _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), valuationSubringEqOne_2 _ three_ne_zero,
      valuationSubringEqOne_2 _ hAlgebraMapNeZero, valuationSubringEqOne_2 _ (sub_ne_zero.2 (Ne.symm hl1Impl))⟩
  obtain ⟨⟨DA, hDA, hLamEqBy_22, hZmultiplesAnalyticAt⟩, hallImpl⟩ := zmultiplesInProof_2 F analyticAtInProof x1 y1Impl h N ⊤ extInProof_19 hordImpl hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top y1Impl)
  have H := hallImpl DA hDA hLamEqBy_22 hZmultiplesAnalyticAt
  dsimp only at H
  obtain ⟨-, hPowerSeriesIdentity_9, hT, hValuationIdentityEqNegNeg, laurentSeries_10, hPowerSeriesIdentity_27⟩ := H
  exact nLePow_22 N M analyticAtInProof _ coreInProof_101 rfl _ _ _ _ hPowerSeriesIdentity_9 hT hValuationIdentityEqNegNeg extInProof_19 laurentSeries_10 hPowerSeriesIdentity_27
