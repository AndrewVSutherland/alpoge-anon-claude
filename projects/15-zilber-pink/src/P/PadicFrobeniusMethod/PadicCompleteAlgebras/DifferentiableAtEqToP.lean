import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToEPad
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.TotalDegreeEqAeval

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]

theorem isUnitEqPow_4 (pa : IsRegularIsAdicCompleteCondition p O) (m : (idealValuationSubring p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ (i : ℕ) (u : O), IsUnit u ∧ a = p ^ i * u := by
  have f : FiniteMultiplicity (p : O) a := by_contra fun h => n (isHausdorff pa (FiniteMultiplicity.not_iff_forall.1 h))
  obtain ⟨c, h, k⟩ := f.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, c, isUnitInProof_3 pa m k, h⟩
theorem isDomainInProof_16 (pa : IsRegularIsAdicCompleteCondition p O) (m : (idealValuationSubring p O).IsMaximal) : IsDomain O := by
  have : Nontrivial O := nontrivial_of_ne 1 0 fun h => m.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))
  have : NoZeroDivisors O := ⟨fun {a b} h => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, u, v, rfl⟩ := isUnitEqPow_4 pa m n
    exact ((pa.1.pow i).mul v.isRegular).1 (h.trans (mul_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain O
theorem aDivisibility_6 (pa : IsRegularIsAdicCompleteCondition p O) (m : (idealValuationSubring p O).IsMaximal) (a b : O) : a ∣ b ∨ b ∣ a := by
  by_cases h : a = 0
  · exact .inr (h ▸ dvd_zero b)
  by_cases k : b = 0
  · exact .inl (k ▸ dvd_zero a)
  obtain ⟨i, u, v, rfl⟩ := isUnitEqPow_4 pa m h
  obtain ⟨j, u', v', rfl⟩ := isUnitEqPow_4 pa m k
  exact (le_total i j).imp (fun l => v.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _))
    fun l => v'.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _)
theorem injectiveIffRange {ρ : O →+* LaurentSeries K} (pa : IsRegularIsAdicCompleteCondition p O) (m : (idealValuationSubring p O).IsMaximal) (ke : RingHom.ker ρ = idealValuationSubring p O) :
    ∃ (F : Type) (_ : Field F) (ι : O →+* F) (𝒪 : ValuationSubring F), Function.Injective ι ∧
      ∀ x, x ∈ 𝒪 ↔ ∃ o, ρ o ∈ (psImpl K).range ∧ ι o = x := by
  have := isDomainInProof_16 pa m
  have : ValuationRing O := { cond' := fun a b => (aDivisibility_6 pa m a b).elim (fun ⟨c, h⟩ => ⟨c, .inl h.symm⟩) fun ⟨c, h⟩ => ⟨c, .inr h.symm⟩ }
  let S := ((psImpl K).range.comap ρ).map (algebraMap O (FractionRing O))
  have k : ∀ o, algebraMap O _ o ∈ S ∨ (algebraMap O _ o)⁻¹ ∈ S := fun o => by
    by_cases z : ρ o = 0
    · exact .inl ⟨o, ⟨0, (map_zero _).trans z.symm⟩, rfl⟩
    obtain ⟨u, rfl⟩ := isUnitInProof_3 pa m fun h => z (ke.ge (mem_span_singleton.2 h))
    exact (ValuationRing.isInteger_or_isInteger (PowerSeries K) (ρ u)).imp (fun h => ⟨_, h, rfl⟩)
      fun ⟨s, h⟩ => ⟨u⁻¹.1, ⟨s, h.trans (map_units_inv ρ u).symm⟩, map_units_inv _ u⟩
  refine ⟨FractionRing O, inferInstance, algebraMap _ _, ⟨S, fun x => ?_⟩, IsFractionRing.injective _ _, fun _ => Iff.rfl⟩
  obtain ⟨o, rfl⟩ | ⟨o, h⟩ := ValuationRing.isInteger_or_isInteger O x
  · exact k o
  · have := k o
    rw [h, inv_inv] at this
    exact this.symm
theorem orderBound {s : PowerSeries K} {a : LaurentSeries K} (h : psImpl K s * a ≠ 0) : a.order ≤ (psImpl K s * a).order := by
  rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), le_add_iff_nonneg_left]
  exact not_lt.1 fun l => left_ne_zero_of_mul h (HahnSeries.coeff_order_eq_zero.1 ((PowerSeries.coeff_coe s _).trans (if_pos l)))

theorem differentiableAtEqToP (w : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (mulIdentity_5 : InjectiveCondition) (hc : FiniteIndexCondition) (isHomogeneousIdentity : SubgroupEquivMatrixCondition) (etaleLam : SubmoduleSystemOverCondition) : DetCondition_2 := submoduleAbsLeGt mulIdentity_5 <| submoduleAbsLeGt hc <| submoduleAbsLeGt isHomogeneousIdentity <| submoduleAbsLeGt etaleLam <|
    langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 _ etaleLam _ isHomogeneousIdentity _ hc _ mulIdentity_5 N k M countableMvPolynomial a m U φ I _ _ n a' κ V π x' g ⟨m', hExistsSingleMembership_2, hm, elimMono, F⟩ O K _ _ _ ρ z pa injectiveIdentity ke matrixInProof => by
  have valuationBound : (idealValuationSubring p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ injectiveIdentity
  have p0 : (p : O) ∈ RingHom.ker ρ := ke.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, _, ι, 𝒪, ijImpl, hValuationBound_9⟩ := injectiveIffRange pa valuationBound ke
  have sigmaInProof := valuationSubringInProof_3 w e.toLoc
  have : CharZero e.W := (e.w.V.subtype.comp e.ι).charZero
  have : CharZero Q := charZero_of_injective_ringHom (f := ι.comp (z.comp V.j))
    (ijImpl.comp (injectiveInProof_19 (isSaturated_4 sigmaInProof.2.2.1 valuationBound.ne_top _) sigmaInProof.2.1 pa.1))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero mvPolynomialIsHomogeneous).2 ((algebraMap K (LaurentSeries K)).injective (by
    rw [map_natCast, map_zero, ← map_natCast ρ]; exact p0))
  have P := isHomogeneousIdentity M countableMvPolynomial a m a' m' N κ V _ x' _ F
  have mulIdentity_5 := mulIdentity_5 _ N a m a' m' κ _ V.j (π.comp I.x) x' (g * n.map V.j * I.e.map π)
  have H := ((mulIdentity_5.2 P.1).2.1 V.pad).1
  obtain ⟨i, f, o, -⟩ := e.matrixInProof_50.fn _ a' m'
  have f1 : x' (f i) = 1 := sub_eq_zero.1 (by
    simpa [val] using H (X (.inr (.inl (f i))) - 1) fun α y ξ finiteIndexInProof Γ ⟨_, _, _, _, _, u, _⟩ => by simp [val, singleIdentity_45 o u])
  obtain ⟨T, hT, t⟩ := ((hc M countableMvPolynomial a m a' m' N κ).2 Q _ _ _ _ ((mulIdentity_5.1 Q (ι.comp z)).1 H)).2.2 i f 𝒪 o fun r => (hValuationBound_9 _).2 ⟨_, matrixInProof r, rfl⟩
  obtain ⟨b, submoduleInProof_8, c, matrixInProof_8, η, η', g₁, g₂, ξ, ζ, o₁, o₂, e₁, e₂⟩ := e.matrixInProof_50.constantCoeffEqAlgebraMap _ a' m' i f o K (ρ.comp (z.comp x')) ⟨T, hT, fun l u => by
    have k : ∀ l', ∃ s, ρ (z (x' (f l'))) = psImpl K s * ρ (z (x' (f l))) := fun l' => by
      obtain ⟨r, ⟨s, h⟩, v⟩ := (hValuationBound_9 _).1 ((t l u).2 l')
      refine ⟨s, ?_⟩
      rw [h, ← map_mul]
      exact congrArg ρ (ijImpl (((map_mul ι _ _).trans ((eq_div_iff (t l u).1).1 v)).symm))
    refine ⟨fun h => ?_, fun l' h => ?_⟩
    · obtain ⟨s, k⟩ := k i
      rw [f1, map_one, map_one, show ρ (z (x' (f l))) = 0 from h, mul_zero] at k
      exact one_ne_zero k
    · obtain ⟨s, k⟩ := k l'
      exact (orderBound (k ▸ h)).trans_eq (congrArg _ k.symm)⟩
  let q := RingHom.quotientKerEquivOfSurjective injectiveIdentity
  obtain ⟨ζ₁, ⟨z1Impl, z2Impl⟩, -⟩ := el p _ _ O η mvPolynomialIsHomogeneous ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ (etaleLam M countableMvPolynomial c matrixInProof_8 M countableMvPolynomial a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, botLtIdentity⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have oneMemPow : matrixInProof_3.isAlgebraicIff (1 : memPts D.n).1 = 1 := matrixEqOne_5
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b submoduleInProof_8 c matrixInProof_8 1 (one_mem _) η g₁ η' g₂ o₁ (oneMemPow ▸ o₂) O z ζ₁ pa.2 z2Impl
  rw [oneMemPow, matrixIdentity_22, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨submoduleInProof_8, hExistsSingleMembership_2, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (addMemIsUnitNonsingInvIff (aevalIdentity_7 (addMemIsUnitNonsingInvIff (coeffGt (isUnitOneSmul_2 o₂).1) (isAlgebraicValuation (coeffGt (isUnitOneSmul_2 o₁).1))) _) (aevalIdentity_7 (coeffGt elimMono) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun z1Impl (η' r)).symm)

end PureShimura.PadicEtaleCharts
