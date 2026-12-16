module
public import P.ThetaNullHeights.GradedReductionModels.MvPolynomialDen
public import P.ThetaNullHeights.GradedReductionModels.ConeConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition TensorProduct

variable {g M : ℕ}

namespace ConeConeFrameData

variable (T : ConeConeFrameData g M)

theorem existsCone (hA : IsNoetherianRingCharZeroCondition_2) (hS : UniformCechExactness.IsNoetherianRingLinearOrderCondition) (hg : 0 < g) (hM : 0 < M)
    (h2 : 2 ∣ M) (ht : TrdegCardCondition g M) :
    ∃ b : ℕ, T.cone.RootMvPolynomialCondition g (g * arithmeticAbelianHeights_2 g - 2) b := by
  obtain ⟨N, F, hN, hN₀, ⟨hF⟩⟩ := T.valuePos_116 hS hM h2 ht
  obtain ⟨p₀, hred⟩ := T.surjectiveEqCone hN hN₀ hF
  refine ⟨(g + F.rank) * (F.monicConditionFactorial + 2 + (g - 1)), T.root, T.Φ, max p₀ (max T.N₀ N),
    T.rootIsWeightedHomogeneous, T.monicInProof_3, T.hPolynomialMemCone, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : p₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hCharPIdentity_2 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.hValuePos_11 h
    have := le_max_left T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  have coprimeCard : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.primeCastRingHom p hpp hCharPIdentity_2).map (f := algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, hSurjectiveEqIdeal, hValuationLtOne_4, hNormEqBy_3, hAevalEqMvPolynomial⟩ := hred p hpp hp₀ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ := hA T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g hg F _ ρ ⟨hF.hOpenEquiv.symm T.k₁⟩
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
        intro φ hφ
        have hW : T.cone.W φ ∈ T.cone.I := by
          by_contra h
          exact hφ ⟨_, congrArg Subtype.val (hF.zMod_40.apply_symm_apply ⟨φ, h⟩)⟩
        have : map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (T.cone.W φ) ∈ RingHom.ker π := by
          rw [hValuationLtOne_4]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.zMod_22 (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.hConeNotMem_2 α
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hAlgebraMapBound_7 : F.minor (hF.hCarrierEquiv.symm ∘ E) = T.cone.zMod_22 (T.D E) := by
          rw [hF.evalIdentity_15]
          congr 2
          funext i
          simp
        refine hcov A x (hF.hOpenEquiv.symm k') (hF.hCarrierEquiv.symm ∘ E) ?_ ?_
        · rw [hAlgebraMapBound_7, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (φ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd φ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : φ (C (N : ℤ)) = (x.comp (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ρ.Red)) (N : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) := by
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
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p :=
          (x : (F.sNeToFinset ρ).Red →+* ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : φ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.hOpenEquiv.symm k') ?_, hF.zMod_40.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change φ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd φ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact integerInProof_15
        · rw [show (F.sNeToFinset ρ).jacobian = F.jacobian from rfl, hF.mulEqDerivative, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd φ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  · have hd : 2 ≤ arithmeticAbelianHeights_2 g := by unfold arithmeticAbelianHeights_2; omega
    have hgd : 2 ≤ g * arithmeticAbelianHeights_2 g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [PDerivationLifts.UltrafilterTendstoTendstoCharZero.expBound, OpenFrameMemberRedData.sNeToFinset, hF.hNaturalEqOne, hF.hIntegerIdentity,
      hF.hNaturalIdentity]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end ConeConeFrameData

theorem coneDivisibility (hC : ConeCondition_9) (hF : ArithmeticAbelianHeightsCondition_20) (hA : IsNoetherianRingCharZeroCondition_2)
    (hS : UniformCechExactness.IsNoetherianRingLinearOrderCondition) : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.AddSubmonoidModelCondition g M ∧ 𝒞.RootMvPolynomialCondition g (g * arithmeticAbelianHeights_2 g - 2) b := by
  intro g hg
  obtain ⟨M₁, hM₁⟩ := hC g hg
  obtain ⟨M₂, hM₂⟩ := hF g
  refine ⟨4 * (M₁ + M₂ + 1), by positivity, fun M hM hdvd => ?_⟩
  have hle : 4 * (M₁ + M₂ + 1) ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  obtain ⟨T⟩ := hM₁ M hM (by omega) h4
  have ht := (hM₂ M hM (by omega) h4).2.1
  obtain ⟨b, hb⟩ := T.existsCone hA hS (by omega) hM (dvd_trans (by norm_num) h4) ht
  exact ⟨T.cone, b, T.coneInProof_24, hb⟩

end Arithmetic.AbelianHeights
