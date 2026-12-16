module
public import P.ThetaIntegralModels.ThetaFunctionCharts.MulPos
public import P.ThetaIntegralModels.ThetaFunctionCharts.GenEqAlgebraMap
public import P.ThetaIntegralModels.ThetaFunctionCharts.IteratedPreimageLtRingHom

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition TensorProduct

variable {g M : ℕ}

theorem rangeIdentity_80 {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.derivationInProof_39 {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem subalgebraOpens_24 (M : ℕ) (e : CharZeroDerivationRankGermData g M) (j : Fin g) :
    MatrixOpensCondition 1 (subalgebraOpens_8 g * subalgebraOpens_9 {j} M e) :=
  ⟨fun τ => prodCexp {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem subalgebraOpens_28 : MatrixOpensCondition 2 (subalgebraOpens_8 g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem InjectiveInjectiveAlgebraMapMinor.nullNotMem {c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) (a₀ : CharZeroDerivationRankGermData g M) {𝔪 : Ideal B} (hIdealDivisibility : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra hallImpl
  push Not at hallImpl
  refine hIdealDivisibility (eq_top_iff.2 (T.hIdealEqTop_2 a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact hallImpl a

theorem InjectiveInjectiveAlgebraMapMinor.existsAdjoinRange_3 {c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M)
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) (a₀ : CharZeroDerivationRankGermData g M) {𝔪 : Ideal B} (hIdealDivisibility : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (algebraMapSubalgebraOpens (g := g) M)) →ₐ[B] B,
      s ⟨algebraMapSubalgebraOpens M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.nullNotMem a₀ hIdealDivisibility
  obtain ⟨s, u, hs⟩ := T.subschemeEqLimits hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem InjectiveInjectiveAlgebraMapMinor.algebraMapIdentity_112 {c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M)
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) (a₀ : CharZeroDerivationRankGermData g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : chartImpl B (algebraMapSubalgebraOpens (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.existsAdjoinRange_3 hM a₀ (RingHom.ker_ne_top x)
  exact Arithmetic.AbelianHeights.algebraMapIdentity_112 (valueNeZero_47 M) x s a₀ hs
theorem DerivDerivationVolumeMinorData.faithfulSMulFaithfulSMulIffAlgebra_2 {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : DerivDerivationVolumeMinorData B ν g y)
    (P' : DerivDerivationVolumeMinorData (subalgebraInProof_31 B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (chartImpl B y c)) (h : P'.ChartDerivCondition c) : P.ChartDerivCondition c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.chartToRingHom (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace ConeConeFrameData

variable (T : ConeConeFrameData g M)

structure AddSubmonoidIsOpenIsOpenAnalyticOn (N : ℕ) (F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g) where
  hOpenEquiv : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.polynomialMvPolynomial_5 N (hOpenEquiv i)
  hCarrierEquiv : F.carrierInProof_4 ≃ CharZeroDerivationRankGermData g M
  evalIdentity_15 : ∀ E, F.minor E = T.cone.zMod_22 (T.D (hCarrierEquiv ∘ E))
  zMod_40 : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  mulEqDerivative : ∀ f, F.jacobian f = T.cone.zMod_22 (T.cone.W (zMod_40 f))
  rootIff_2 : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.zMod_22 (X (.inl (rootIff_2 f i)))
  hScaleEqPow_2 : ∀ (d : ℕ) (G : subalgebraOpens g), MatrixOpensCondition d G → F.scale (subalgebraOpens_7 g G) = 2 ^ d * subalgebraOpens_7 g G
  hValuePos_21 : 0 < F.supportLeLog
  hNaturalEqOne : F.naturalInProof_5 = 1
  hIntegerIdentity : F.integerInProof_2 = 2
  hNaturalIdentity : F.naturalInProof_7 = arithmeticAbelianHeights_2 g

theorem algebraMapEqZero_9 (j : Fin g) (r : T.cone.subalgebraInProof_17) :
    derivationInProof_9 j (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact valueEqZero_395 j _

theorem valuePos_116 (hS : UniformCechExactness.IsNoetherianRingLinearOrderCondition) (hM : 0 < M) (h2 : 2 ∣ M) (ht : TrdegCardCondition g M) :
    ∃ (N : ℕ) (F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.AddSubmonoidIsOpenIsOpenAnalyticOn N F) := by
  classical
  obtain ⟨N, hN, hN2, hsmImpl⟩ := T.mulPos_6 hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, powersInProof, hSqrtIdentity, hMem_33⟩ := genEqAlgebraMap g
  choose B inlInr_148 inlInr_147 using fun k => T.minorEqAlgebraMap hN hN2 k
  have B' := fun k => (T.injectiveSubtype hN hN2 k).some
  choose P hNatDegreeLeN hPc hPv hSubringGtMvPolynomial using fun k => (B k).derivEqVolume hM h2
  choose P' hCoeffEqInvMulCancel hCoeffIdentity_9 coneInProof_51 hMonicIdentity using fun k => (B' k).derivEqVolume hM h2
  have hsmImpl_2 := fun k => T.injectiveSubtypeSubalgebraOpens hM h2 ht hN hN2 k (P' k) (hCoeffEqInvMulCancel k)
  let c₀ : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (CharZeroDerivationRankGermData g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.subalgebraInProof_17, ∃ (D : ℕ) (c : ℕ → T.cone.subalgebraInProof_17),
      (∀ d, σ (algebraMap _ (SubalgebraOpensCarrier g) (c d)) = 2 ^ d * algebraMap _ (SubalgebraOpensCarrier g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := rangeIdentity_80 T.cone.expBound G
    refine ⟨D, fun d => T.cone.zMod_22 (weightedHomogeneousComponent T.cone.expBound d G),
      fun d => T.algebraMapIdentity_90 hMem_33 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have hspanImpl : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N k) (T.cone.zMod_22 (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).hIdealEqTop_2 c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.hConeEquiv.symm a, (inlInr_147 k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', hvan, hproj, hrank, hvImpl, hlm, hsplit, hind⟩ :=
    iteratedPreimageLtRingHom (R := T.cone.subalgebraInProof_17) (K := SubalgebraOpensCarrier g) (ι := CharZeroDerivationRankGermData g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.injectiveAlgebraMap_2 σ hsum (algebraMapSubalgebraOpens M)
      (valueNeZero_47 M) (powersInProof M) c₀ (T.polynomialMvPolynomial_5 N) (T.valueNeZero_68 hN)
      (fun a => T.cone.zMod_22 (X (.inl a)))
      (fun a => by
        have h := T.algebraMapIdentity_90 hMem_33 (isWeightedHomogeneous_X ℤ T.cone.expBound (Sum.inl a))
        rwa [show T.cone.expBound (Sum.inl a) = 1 from rfl, pow_one] at h)
      hspanImpl P P' (fun k j f => by rw [hCoeffEqInvMulCancel, hNatDegreeLeN]) (fun k => by rw [hCoeffIdentity_9, hPc]) (fun k => by rw [coneInProof_51, hPv])
      (fun k => (hsmImpl_2 k).2 c₀) hsmImpl (fun k => (hsmImpl_2 k).1) (fun k => (B k).inrInl_21)
      (fun k => (B' k).inrInl_21)
      (fun k _ hIdealDivisibility => (B' k).existsAdjoinRange_3 hM c₀ hIdealDivisibility.ne_top)
  let F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g :=
    { carrierInProof_3 := CharZeroDerivationRankGermData g M
      carrierInProof_4 := CharZeroDerivationRankGermData g M
      Open := Fin T.r
      SubfieldWittVectorCondition := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := arithmeticAbelianHeights_4 g
      injective := T.injectiveAlgebraMap_2
      scale := σ
      exists_sum := hsum
      coord := algebraMapSubalgebraOpens M
      valueNeZero_16 := valueNeZero_47 M
      hScaleEqCoord := powersInProof M
      origin := c₀
      den := T.polynomialMvPolynomial_5 N
      den_ne_zero := T.valueNeZero_68 hN
      hScaleEqAlgebraMap := fun k => ⟨4 ^ g, T.algebraMapIdentity_90 hMem_33 (by
        simpa using (isWeightedHomogeneous_C T.cone.expBound (N : ℤ)).mul (T.isWeightedHomogeneousCone k))⟩
      deriv := fun j => Derivation.derivationInProof_39 (derivationInProof_9 j) (T.algebraMapEqZero_9 j)
      carrierInProof_2 := subalgebraOpens_13 M
      volume := subalgebraOpens_14 g T.c
      minor := fun E => T.cone.zMod_22 (T.D E)
      naturalInProof_5 := 1
      integerInProof_2 := 2
      hScaleEqDeriv := hSqrtIdentity
      hScaleEqPow := fun e j => hMem_33 1 _ (subalgebraOpens_24 M e j)
      hScaleEqVolume := by
        rw [subalgebraOpens_14, map_mul, map_natCast, hMem_33 2 _ subalgebraOpens_28]
        ring
      denCoord := P
      hDenCoordEqDeriv := hNatDegreeLeN
      hDenCoordIdentity := hPc
      hDenCoordEqVolume := hPv
      hDenCoordEqAlgebraMap := fun k E => by rw [hSubringGtMvPolynomial]; exact inlInr_148 k E
      smooth := hsmImpl
      faithful := fun k a => DerivDerivationVolumeMinorData.faithfulSMulFaithfulSMulIffAlgebra_2 Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [hCoeffEqInvMulCancel, hNatDegreeLeN]) a (hsmImpl k a) ((hsmImpl_2 k).2 a)
      submoduleIdentity := fun k => (B k).inrInl_21
      order := n
      evalEqZero_6 := hvan
      rank := rk
      projective := hproj
      finrank_eq := hrank
      mvPolynomialIteratedPreimage := v
      monicConditionFactorial := d
      redInProof_4 := hvImpl
      form := l
      hFormEqAlgebraMap := hlm
      hIteratedPreimageEqForm := hsplit
      supportLeLog := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).algebraMapIdentity_112 hM c₀ x
      frame := fun f i => T.cone.zMod_22 (X (.inl (T.hConeEquiv.symm (T.hConeEquivFrame f.1 i))))
      jacobian := fun f => T.cone.zMod_22 (T.cone.W f.1)
      naturalInProof_7 := arithmeticAbelianHeights_2 g
      hScaleEqAlgebraMap_2 := fun f i => by
        have h := T.algebraMapIdentity_90 hMem_33 (isWeightedHomogeneous_X ℤ T.cone.expBound (Sum.inl (T.hConeEquiv.symm (T.hConeEquivFrame f.1 i))))
        rwa [show T.cone.expBound (Sum.inl (T.hConeEquiv.symm (T.hConeEquivFrame f.1 i))) = 1 from rfl, pow_one] at h
      hScaleEqAlgebraMap_3 := fun f => by
        have h := T.algebraMapIdentity_90 hMem_33 (T.cone.hIsWeightedHomogeneousGt f.1)
        rwa [T.k₁_eq] at h
      formallySmoothBase := fun k => T.formallySmoothInProof hN hN₀ k
      partDerivative := fun k f => Classical.choice (T.algebraMapGt_9 hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    hOpenEquiv := Equiv.refl _
    den_eq := fun _ => rfl
    hCarrierEquiv := Equiv.refl _
    evalIdentity_15 := fun _ => rfl
    zMod_40 := Equiv.refl _
    mulEqDerivative := fun _ => rfl
    rootIff_2 := fun f i => T.hConeEquiv.symm (T.hConeEquivFrame f.1 i)
    frame_eq := fun _ _ => rfl
    hScaleEqPow_2 := hMem_33
    hValuePos_21 := hN'
    hNaturalEqOne := rfl
    hIntegerIdentity := rfl
    hNaturalIdentity := rfl }⟩⟩

end ConeConeFrameData

end Arithmetic.AbelianHeights
