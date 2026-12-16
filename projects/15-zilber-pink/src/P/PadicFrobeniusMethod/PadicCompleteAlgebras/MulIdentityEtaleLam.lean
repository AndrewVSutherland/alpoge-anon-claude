import P.PadicFrobeniusMethod.PadicCompleteAlgebras.DifferentiableAtEqToP
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]
theorem mulIdentityEtaleLam (w : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (mulIdentity_5 : MvPolynomialTopCondition_15) (hc : MvPolynomialTopCondition_59) (isHomogeneousIdentity : MvPolynomialTopCondition_17) (etaleLam : MvPolynomialTopCondition_136) : MvPolynomialTopCondition_109 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt mulIdentity_5 <| mvPolynomialDepGt hc <| mvPolynomialDepGt isHomogeneousIdentity <| mvPolynomialDepGt etaleLam <|
    mvPolynomialTop fun D 𝒞 p _ e _ h3 _ etaleLam _ isHomogeneousIdentity _ hc _ mulIdentity_5 N k M countableMvPolynomial a m U φ I _ _ n a' κ V π x' g ⟨m', hExistsSingleMembership_2, hm, elimMono, F⟩ O K _ _ _ ρ z pa injectiveIdentity ke matrixInProof => by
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
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun z1Impl (η' r)).symm))
end PureShimura.PadicEtaleCharts
