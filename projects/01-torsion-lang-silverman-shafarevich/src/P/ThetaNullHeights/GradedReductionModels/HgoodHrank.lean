module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.ThetaNullHeights.GradedReductionModels.Range
public import P.ThetaNullHeights.GradedReductionModels.RankLeMax

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.AbelianHeights Fintype SizedThetaPresentations
open scoped Nat

public theorem hgoodHrank_2 : LiftPositivityCondition_5 := by
  classical
  intro hHcardIdentity hgood_6 argumentInProof_26 G G' liftInProof_38 hT finInfLeD g M s T R U hgood hs hR hU
  obtain ⟨N, F, ι, hN₀, hNsImpl, hUnivGtGood, hrank, hform, hcard, hcoord, ⟨hF⟩, hHrankHform⟩ :=
    finInfLeD g M s T R U hgood hs hR hU
  obtain ⟨hg2, -⟩ := hgood
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos hNsImpl (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := SizedThetaPresentations.rankLeMax liftInProof_38 hgs hNsImpl hUnivGtGood hrank hform hN₀
  obtain ⟨b, hBEqMatrix⟩ : ∃ b, b = (F.rank + 1) * (F.monicConditionFactorial + 2 + (g - 1)) := ⟨_, rfl⟩
  have hbbImpl : b ≤ (g + F.rank) * (F.monicConditionFactorial + 2 + (g - 1)) := by
    rw [hBEqMatrix]; exact Nat.mul_le_mul_right _ (by omega)
  have hsG : s ≤ G' s := (Nat.le_mul_self s).trans ((Nat.le_add_left _ _).trans ((le_max_right _ _).trans hb.2))
  have hp₁ : max (SizedThetaPresentations.rangeInProof_13 G s N F.supportLeLog) (max T.N₀ N) ≤ G' s := (le_max_left _ _).trans hb.2
  refine ⟨b, hbbImpl.trans hb.1, argumentInProof_26 _ g _ b (G' s) ?_⟩
  refine ⟨T.root, T.Φ, T.rootIsWeightedHomogeneous, T.monicInProof_3, T.hPolynomialMemCone, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hps : s < p := lt_of_le_of_lt hsG hp
  have hp₀ : SizedThetaPresentations.rangeInProof_13 G s N F.supportLeLog < p := lt_of_le_of_lt ((le_max_left _ _).trans hp₁) hp
  have hCharPIdentity_2 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.hValuePos_11 h
    have := (le_max_left T.N₀ N).trans ((le_max_right (SizedThetaPresentations.rangeInProof_13 G s N F.supportLeLog) _).trans hp₁)
    omega
  have coprimeCard : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := (le_max_right T.N₀ N).trans ((le_max_right (SizedThetaPresentations.rangeInProof_13 G s N F.supportLeLog) _).trans hp₁)
    omega
  refine ⟨fun α => ?_, ?_, fun ω hω => ?_⟩
  · obtain ⟨-, n, a, hn, hΔ⟩ := hU α
    refine ⟨n, fun hpn => ?_, hΔ⟩
    have := (Nat.Prime.dvd_factorial hpp).1 (hpp.dvd_of_dvd_pow (hpn.trans hn))
    omega
  · have := (T.primeCastRingHom p hpp hCharPIdentity_2).map (f := algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, hSurjectiveEqIdeal, hValuationLtOne_4, hNormEqBy_3, hAevalEqMvPolynomial⟩ := SizedThetaPresentations.surjectiveEqCone_2 liftInProof_38.1 hT T hs hN hN₀ hNsImpl hF hcoord
    hcard p hpp hp₀ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ω hω
  obtain ⟨𝒜, ⟨hcvImpl⟩, hcov, hreg⟩ := hHcardIdentity T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (coneInProof_16 T R U).E T.cone.θ g hg F ι
    ((coneInProof_16 T R U).encodeBound rfl (Ideal.Quotient.mk T.cone.I)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ρ
    ⟨hF.hOpenEquiv.symm T.k₁⟩ hHrankHform
  have hSLeUniv := T.fibre p hpp hCharPIdentity_2 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ω hω
  have integerInProof_15 : ((N : ℕ) : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact coprimeCard
  let coneRoot : T.cone.ConeIdealMvPolynomialToBaseData (T.cone.idealMvPolynomial_16 T.root ω) 𝒜 :=
    { toBase := Ideal.Quotient.mk T.cone.I
      mvPolynomialRed := π
      surjectiveIdealSpan := Ideal.Quotient.mk_surjective
      surjectiveInProof_6 := hSurjectiveEqIdeal
      hRingHomIdentity := Ideal.mk_ker
      hRingHomEqCastRingHom := hValuationLtOne_4
      hRedEqCastRingHom := hNormEqBy_3
      isHomogeneousIffClosure := hAevalEqMvPolynomial
      index := hF.zMod_40.toEmbedding.trans (Function.Embedding.subtype _)
      rootIff_2 := hF.rootIff_2
      frame_eq := hF.frame_eq
      mulEqDerivative := hF.mulEqDerivative
      hCastRingHomEqZero := by
        intro ψ hψ
        have hW : T.cone.W ψ ∈ T.cone.I := by
          by_contra h
          exact hψ ⟨_, congrArg Subtype.val (hF.zMod_40.apply_symm_apply ⟨ψ, h⟩)⟩
        have : map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (T.cone.W ψ) ∈ RingHom.ker π := by
          rw [hValuationLtOne_4]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.zMod_22 (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.hConeNotMem_2 α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hAlgebraMapBound_7 : F.minor (hF.hCarrierEquiv.symm ∘ E) = T.cone.zMod_22 (T.D E) := by
          rw [hF.evalIdentity_15]
          congr 2
          funext i
          simp
        refine hcov A x (hF.hOpenEquiv.symm k') (hF.hCarrierEquiv.symm ∘ E) ?_ ?_
        · rw [hAlgebraMapBound_7, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (ψ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd ψ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : ψ (C (N : ℤ)) = (x.comp (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ρ.Red)) (N : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) := by
            rw [map_natCast C N]
            simp only [map_natCast]
          rw [hC]
          exact (Ne.isUnit integerInProof_15).map _
        · rw [hAlgebraMapBound_7, hNormEqBy_3]
          intro h
          exact hSLeUniv.2.2.2.1 E hE (by rw [← hValuationLtOne_4]; exact h)
      regular := by
        intro x α hα
        obtain ⟨k', f, E, hf, -, hdvd⟩ := T.hConeNotMem_2 α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p :=
          (x : (F.sNeToFinset ρ).Red →+* ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : ψ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.hOpenEquiv.symm k') ?_, hF.zMod_40.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change ψ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd ψ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact integerInProof_15
        · rw [show (F.sNeToFinset ρ).jacobian = F.jacobian from rfl, hF.mulEqDerivative, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd ψ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  have hp2 : p ≠ 2 := by omega
  have hbeqImpl : (F.sNeToFinset ρ).rank * (F.sNeToFinset ρ).integerInProof_5 + ((F.sNeToFinset ρ).rank + 1) * (F.sNeToFinset ρ).monicConditionFactorial =
      (b : ℤ) := by
    simp only [OpenFrameMemberRedData.sNeToFinset, hF.hNaturalEqOne, hF.hIntegerIdentity, hBEqMatrix]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring
  obtain ⟨ℒ, P₀, P, hcol⟩ := hgood_6 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) _ _ (F.sNeToFinset ρ) 𝒜 _ b hp2 hcvImpl hbeqImpl
  refine ⟨F.sNeToFinset ρ, 𝒜, coneRoot, rfl, ℒ, P₀, P, ?_, hcol⟩
  change F.naturalInProof_7 = T.cone.k₁
  rw [hF.hNaturalIdentity, T.k₁_eq]

end Arithmetic.AbelianHeights.ThetaNullHeight
