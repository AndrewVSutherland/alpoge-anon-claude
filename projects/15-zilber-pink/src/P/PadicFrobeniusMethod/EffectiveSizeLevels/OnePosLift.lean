import P.PadicFrobeniusMethod.EffectiveSizeLevels.StarIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.R2Impl
open MvPowerSeries IsLocalRing
theorem onePosLift (psImpl : PrimeLiftCondition) (cp : AddSubmonoidProjCondition) (wt : SubringCountableCondition) : MvPolynomialTopCondition_39 := fun _ => ⟨1, one_pos, fun p e _ _ => by
  have hp := e.v.hp.1
  obtain ⟨-, pW, -, liftInProof, -⟩ := wt.2 p e
  obtain ⟨⟨φ₁, finrankEqSubmodule, -⟩, natDegreeEqQ, pS, -, uS, mvPolynomialBound_4, -⟩ := psImpl p 1 e.W e.toRingHomSubtype hp pW liftInProof
  obtain ⟨O, _, ι, φ, valuationSubringInProof_12, canInProof, cm, ⟨τ, hτ⟩, d1, d2, un⟩ := cp p _ φ₁ (X 0) hp pS.1 (natDegreeEqQ _ finrankEqSubmodule)
  let π : SubmoduleSystemMatrixCondition 1 e.W →+* PowerSeries (ResidueField e.W) :=
    (renameEquiv _ finOneEquiv).toRingEquiv.toRingHom.comp (MvPowerSeries.map (residue e.W))
  have πX : π (X 0) = PowerSeries.X := (congrArg _ (map_X _ _)).trans (rename_X _ _)
  have πs : Function.Surjective π := (renameEquiv _ finOneEquiv).surjective.comp fun F => by
    choose c h using fun m => residue_surjective (coeff m F)
    exact ⟨c, MvPowerSeries.ext h⟩
  have hMapNatCastIff : ∀ s, π s = 0 ↔ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ s := fun s => ⟨fun h => map_natCast (C (σ := Fin 1) (R := e.W)) p ▸ mvPowerSeriesIff fun m =>
    (isUnitIff_4 wt _).1 ((residue_eq_zero_iff _).1 (congrArg (coeff m) ((map_eq_zero_iff _ (renameEquiv _ finOneEquiv).injective).1 h))),
    fun ⟨c, h⟩ => by
      rw [h, map_mul, map_natCast, ← map_natCast (PowerSeries.C.comp (residue e.W)), RingHom.comp_apply,
        (residue_eq_zero_iff _).2 ((isUnitIff_4 wt _).2 dvd_rfl), map_zero, zero_mul]⟩
  let κ := HahnSeries.ofPowerSeries ℤ (ResidueField e.W)
  have p0 : (p : LaurentSeries (ResidueField e.W)) = 0 := by
    rw [← map_natCast (κ.comp π), RingHom.comp_apply, (hMapNatCastIff _).2 dvd_rfl, map_zero]
  have x0 : κ PowerSeries.X ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  obtain ⟨ρ, hρ, -⟩ := un (LaurentSeries _) (κ.comp π) (by rw [p0, Ideal.span_singleton_zero]; infer_instance)
    (by rw [RingHom.comp_apply, πX]; exact x0.isUnit)
  have hAlgebraMapIdentity_4 : ∀ s, ρ (ι s) = κ (π s) := RingHom.congr_fun hρ
  have hMulEqMulLeMulOfNonnegRight_5 : ρ τ = κ PowerSeries.X := by rw [hτ, hAlgebraMapIdentity_4, πX]
  have ackBound_4 : ∀ y, (p : O) ∣ y → ρ y = 0 := fun _ ⟨c, h⟩ => by rw [h, map_mul, map_natCast, p0, zero_mul]
  have st : IsSaturatedImpl p ι := fun s h => (hMapNatCastIff s).1 (HahnSeries.ofPowerSeries_injective (((hAlgebraMapIdentity_4 s).symm.trans (ackBound_4 _ h)).trans (map_zero κ).symm))
  have hPowerSeries_6 : ∀ y, ρ y = 0 → (p : O) ∣ y := fun y h => by
    obtain ⟨a, k, q⟩ := d1 y
    have := ackBound_4 _ q
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, hAlgebraMapIdentity_4, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, hMapNatCastIff] at this
    rwa [dvd_sub_left (by simpa only [map_natCast] using map_dvd ι this), ← hτ, (τ.isUnit.pow k).dvd_mul_left] at q
  have sj : Function.Surjective ρ := fun x => by
    obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (ResidueField e.W)) x
    obtain ⟨s, rfl⟩ := πs f
    refine ⟨ι s * τ⁻¹.1 ^ j, mul_right_cancel₀ (pow_ne_zero j x0) (Eq.trans ?_ q.symm)⟩
    rw [← hMulEqMulLeMulOfNonnegRight_5, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one, hAlgebraMapIdentity_4]; rfl
  choose θ hθ using fun d : ℕ => ((psImpl p 1 _ φ₁ hp pS (natDegreeEqQ _ finrankEqSubmodule)).2.2.2.2.1 O _ valuationSubringInProof_12.2 ι (fun _ => p * τ⁻¹.1 ^ d)
    fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩).exists
  obtain ⟨s, hs, -⟩ := un O (ι.comp (MvPowerSeries.map e.toRingHomSubtype)) valuationSubringInProof_12.2 (by rw [RingHom.comp_apply, map_X, ← hτ]; exact τ.isUnit)
  have cs : (MvPowerSeries.map e.toRingHomSubtype).comp φ₁ = φ₁.comp (MvPowerSeries.map e.toRingHomSubtype) :=
    (uS _ _ mvPolynomialBound_4 (C.comp (e.toRingHomSubtype.comp e.toRingHomSubtype)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [finrankEqSubmodule.2.2.2], fun i => by simp [finrankEqSubmodule.2.2.1]⟩ ⟨RingHom.ext fun x => by simp [finrankEqSubmodule.2.2.2], fun i => by
        simp [finrankEqSubmodule.2.2.1]⟩
  exact ⟨⟨O, ι, φ₁, φ, τ, ρ, fun d => (θ d).range, ⟨finrankEqSubmodule, cm, hτ⟩, ⟨valuationSubringInProof_12, canInProof, (show RingHom.ker ρ = _ from Ideal.ext fun y =>
      (Iff.intro (hPowerSeries_6 y) (ackBound_4 y)).trans Ideal.mem_span_singleton.symm) ▸ RingHom.ker_isMaximal_of_surjective ρ sj, st⟩,
    ⟨sj, ackBound_4 _ dvd_rfl, hMulEqMulLeMulOfNonnegRight_5.trans (HahnSeries.ofPowerSeries_X ..), fun y => ⟨fun ⟨f, q⟩ => (πs f).imp fun s t => hPowerSeries_6 _ (by
      rw [map_sub, hAlgebraMapIdentity_4, t, ← q, sub_self]), fun ⟨s, q⟩ => ⟨π s, ((sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (ackBound_4 _ q))).trans (hAlgebraMapIdentity_4 s)).symm⟩⟩⟩,
    fun d => ⟨θ d, (hθ d).1, (hθ d).2 0, rfl⟩, s, hs, (un O ((s.comp φ).comp ι) valuationSubringInProof_12.2 (by
      rw [RingHom.comp_apply, ← hτ]; exact τ.isUnit.map _)).unique rfl (by
        rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, cm, RingHom.comp_assoc, ← cs, RingHom.comp_assoc, cm,
          ← RingHom.comp_assoc _ ι s, hs, RingHom.comp_assoc])⟩⟩⟩
theorem onePosLift_2 (psImpl : PrimeLiftCondition) : MvPolynomialTopCondition_62 := fun _ => ⟨1, one_pos, fun p e _ _ r => by
  have hp := e.v.hp.1
  obtain ⟨pW, liftInProof, xMembership_2, subalgebraMatrixGt⟩ := r.finrankEqSubmodule.1
  obtain ⟨-, natDegreeEqQ, pS, -, u1, c1, -⟩ := psImpl p 1 e.W e.toRingHomSubtype hp pW liftInProof
  obtain ⟨-, -, -, -, primrecGtUnpair, c2, -⟩ := psImpl p 2 e.W e.toRingHomSubtype hp pW liftInProof
  obtain ⟨-, -, -, -, -, -, -, -, ψ, -, hPowerSeries_17, hPowerSeries_15⟩ := psImpl p 1 _ r.φ₁ hp pS (natDegreeEqQ _ r.finrankEqSubmodule.1)
  let ε := (MvPowerSeries.finSuccEquiv e.W 1).toRingEquiv
  have hFinSuccEquivCIdentity : ∀ c, ε (C c) = .C (C c) := finSuccEquiv_C
  have ε0 : ε (X 0) = .X := finSuccEquiv_X_zero
  have hMulLeftCancelIdentity : ε (X 1) = .C (X 0) := finSuccEquiv_X_succ 0
  let φ₂ := ε.symm.toRingHom.comp (ψ.comp ε.toRingHom)
  have h2 : ∀ F, ε (φ₂ F) = ψ (ε F) := fun F => ε.apply_symm_apply _
  have mvPolynomialInl : ∀ i, φ₂ (X i) = X i ^ p := Fin.forall_fin_two.2 ⟨ε.injective (by rw [h2, map_pow, ε0, hPowerSeries_17]),
    ε.injective (by rw [h2, map_pow, hMulLeftCancelIdentity, hPowerSeries_15, xMembership_2, map_pow])⟩
  have maxInProof_7 : ∀ x, φ₂ (C x) = C (e.toRingHomSubtype x) := fun x => ε.injective (by rw [h2, hFinSuccEquivCIdentity, hFinSuccEquivCIdentity, hPowerSeries_15, subalgebraMatrixGt])
  have m1 : ∀ i k : Fin 2, (if i = k then 0 else X 0 : SubmoduleSystemMatrixCondition 1 e.W) ∈ Ideal.span (Set.range X) := fun i k => by
    split_ifs
    exacts [zero_mem _, Ideal.subset_span ⟨0, rfl⟩]
  choose axImpl ofRealIdentity_2 mvPolynomialInr using fun i => (primrecGtUnpair _ _ c1 C _ (m1 i)).exists
  choose pr boundedDegreeMvPolynomial_6 mvPolynomialBound_3 using fun j : Fin 2 => (u1 _ _ c2 C (fun _ => X j.rev) fun _ => Ideal.subset_span (Set.mem_range_self _)).exists
  have hRingHomIdentity_12 : ∀ i x, axImpl i (C x) = C x := fun i => RingHom.congr_fun (ofRealIdentity_2 i)
  have hRingHomIdentity_15 : ∀ i x, pr i (C x) = C x := fun i => RingHom.congr_fun (boundedDegreeMvPolynomial_6 i)
  have a0 : PowerSeries.constantCoeff.comp ε.toRingHom = axImpl 0 := (primrecGtUnpair _ _ c1 C _ (m1 0)).unique
    ⟨RingHom.ext fun x => by simp [hFinSuccEquivCIdentity], Fin.forall_fin_two.2 ⟨by simp [ε0], by simp [hMulLeftCancelIdentity]⟩⟩ ⟨ofRealIdentity_2 0, mvPolynomialInr 0⟩
  refine ⟨φ₂, axImpl, pr, (PowerSeries.map r.ι).comp ε.toRingHom, ⟨pW, liftInProof, mvPolynomialInl, maxInProof_7⟩, fun F ⟨G, q⟩ => ?_,
    RingHom.ext fun F => by rw [← a0]; rfl, fun c => by simp [hFinSuccEquivCIdentity], fun φ' x c => RingHom.ext fun F => ?_, fun i => ⟨?_, ?_, boundedDegreeMvPolynomial_6 i, fun j => ?_⟩⟩
  · have : C (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ (ε F : MvPowerSeries Unit _) := mvPowerSeriesIff fun m => r.ringHomDFunLike.2.2.2 _ ⟨coeff m G, (congrArg (coeff m) q).trans (by
      rw [← map_natCast (C (σ := Unit) (R := r.O)) p]; exact coeff_C_mul m G _)⟩
    rw [map_natCast] at this
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd ε.symm this
  · change φ' (PowerSeries.map r.ι (ε F)) = PowerSeries.map r.ι (ε (φ₂ F))
    rw [h2]
    refine sub_eq_zero.1 (coeffEqZero (z := PowerSeries.X) inferInstance
      (fun G => φ' (PowerSeries.map r.ι G) - PowerSeries.map r.ι (ψ G)) (fun G => ⟨PowerSeries.X ^ (p - 1), .mk fun n => PowerSeries.coeff (n + 1) G, ?_⟩) _)
    rw [mul_pow_sub_one hp.ne_zero]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, x, c, hPowerSeries_17, hPowerSeries_15,
      show ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) from RingHom.congr_fun r.finrankEqSubmodule.2.1, add_sub_add_right_eq_sub, ← mul_sub]
  · refine (primrecGtUnpair _ _ c1 (C.comp e.toRingHomSubtype) _ fun k => Ideal.pow_mem_of_mem _ (m1 i k) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [hRingHomIdentity_12, subalgebraMatrixGt], fun k => ?_⟩ ⟨RingHom.ext fun x => by simp [hRingHomIdentity_12, maxInProof_7], fun k => by simp only [RingHom.comp_apply, mvPolynomialInl, map_pow, mvPolynomialInr]⟩
    rw [RingHom.comp_apply, mvPolynomialInr]
    split_ifs
    exacts [by rw [map_zero, zero_pow hp.ne_zero], xMembership_2 0]
  · refine (primrecGtUnpair _ ⊥ inferInstance (RingHom.id _) (fun _ => 0) fun _ => rfl).unique ⟨RingHom.ext fun x => by simp [hRingHomIdentity_12], fun k => ?_⟩
      ⟨RingHom.ext fun x => by simp, fun k => by simp⟩
    rw [RingHom.comp_apply, mvPolynomialInr]
    split_ifs <;> simp
  · refine (u1 _ _ c1 C (fun _ => if i = j.rev then 0 else X 0) fun _ => m1 _ _).unique
      ⟨RingHom.ext fun x => by simp [hRingHomIdentity_12, hRingHomIdentity_15], fun k => by rw [RingHom.comp_apply, mvPolynomialBound_3, mvPolynomialInr]⟩ ⟨?_, fun k => ?_⟩
    · split_ifs
      exacts [rfl, RingHom.ext fun x => by simp]
    · obtain rfl := Subsingleton.elim k 0
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
end PureShimura.PadicFrobenius.R2Impl
