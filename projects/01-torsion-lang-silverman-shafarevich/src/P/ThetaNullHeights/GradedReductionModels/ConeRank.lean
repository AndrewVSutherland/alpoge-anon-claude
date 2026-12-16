module
public import P.ThetaNullHeights.GradedReductionModels.Range
public import P.ThetaNullHeights.GradedReductionModels.ConeCondition
public import P.ThetaNullHeights.GradedReductionModels.ConeDivisibility
public import P.ThetaIntegralModels.JacobianMinorPatches.ExistsRatFuncFractionRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.AbelianHeights Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

theorem coneRank {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ} (T : ConeConeFrameData g M)
    (hs : LevelCardFrameConeData T s) (hg : 0 < g) {N : ℕ}
    (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (hNsImpl : N ∣ (G s)!) {F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g}
    (hF : T.AddSubmonoidIsOpenIsOpenAnalyticOn N F) (hcoord : ∀ a, ∃ c, F.coord a = algebraMapSubalgebraOpens M c) (hcard : card F.carrierInProof_3 ≤ s) :
    T.cone.RootMvPolynomialCondition_2 g (g * arithmeticAbelianHeights_2 g - 2) ((g + F.rank) * (F.monicConditionFactorial + 2 + (g - 1)))
      (max (rangeInProof_13 G s N F.supportLeLog) (max T.N₀ N)) := by
  classical
  have hred := surjectiveEqCone_2 hG hT T hs hN hN₀ hNsImpl hF hcoord hcard
  refine ⟨T.root, T.Φ, T.rootIsWeightedHomogeneous, T.monicInProof_3, T.hPolynomialMemCone, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : rangeInProof_13 G s N F.supportLeLog < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hCharPIdentity_2 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.hValuePos_11 h
    have := le_max_left T.N₀ N
    have := le_max_right (rangeInProof_13 G s N F.supportLeLog) (max T.N₀ N)
    omega
  have coprimeCard : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right (rangeInProof_13 G s N F.supportLeLog) (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.primeCastRingHom p hpp hCharPIdentity_2).map (f := algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, hSurjectiveEqIdeal, hValuationLtOne_4, hNormEqBy_3, hAevalEqMvPolynomial⟩ := hred p hpp hp₀ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ :=
    MinorPatches.arithmeticAbelianHeights_126 T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g hg F _ ρ ⟨hF.hOpenEquiv.symm T.k₁⟩
  have hSLeUniv := T.fibre p hpp hCharPIdentity_2 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ω hω
  have integerInProof_15 : ((N : ℕ) : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact coprimeCard
  refine ⟨F.sNeToFinset ρ, 𝒜, ⟨?_⟩, rfl, ?_⟩
  · exact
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
  · have hd : 2 ≤ arithmeticAbelianHeights_2 g := by unfold arithmeticAbelianHeights_2; omega
    have hgd : 2 ≤ g * arithmeticAbelianHeights_2 g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [PDerivationLifts.UltrafilterTendstoTendstoCharZero.expBound, OpenFrameMemberRedData.sNeToFinset, hF.hNaturalEqOne, hF.hIntegerIdentity,
      hF.hNaturalIdentity]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end Arithmetic.AbelianHeights.SizedThetaPresentations
