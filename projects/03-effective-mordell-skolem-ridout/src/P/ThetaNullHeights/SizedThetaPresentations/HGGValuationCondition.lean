module
public import P.ThetaNullHeights.SizedThetaPresentations.RootSharpMordellConjecture2
public import P.ThetaNullHeights.SizedThetaPresentations.DerivationEqAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Arithmetic.AbelianHeights.SizedThetaPresentations Fintype
open scoped Nat

namespace LiftPositivityCondition_4

variable {g M : ℕ}

private theorem addBound_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (addBound_28 hG _))

private theorem monotoneGtPow_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact bLePow_3 hG k _

private theorem addBound_40 {G : ℕ → ℕ} (hG : ValuationCondition G) {r a : ℕ} (h : r ≤ a) : r * a ≤ G a :=
  calc r * a ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem powBoundInProof_189 {G : ℕ → ℕ} (hG : ValuationCondition G) {s n : ℕ} (h : s ≤ n) : s ^ n ≤ G n :=
  calc s ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem powDvdMul_4 (a r : ℕ) : a ! ^ r ∣ (r * a)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem cardBound_221 : card (CharZeroDerivationRankGermData g M) ≤ card (Frame g M) := by
  classical
  simp only [Frame, Fintype.card_fun, Fintype.card_option]
  exact Nat.le_self_pow (by omega) _

private theorem aevalEqIdeal {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (F : MvPolynomial σ ℤ) :
    aeval (fun l => Ideal.Quotient.mk I (X l)) F = Ideal.Quotient.mk I F := by
  have h : (aeval (fun l => Ideal.Quotient.mk I (X l)) : MvPolynomial σ ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
    MvPolynomial.algHom_ext fun l => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h F


end LiftPositivityCondition_4

open LiftPositivityCondition_4

public theorem hGGValuationCondition_4 : LiftPositivityCondition_4 := by
  classical
  intro G G' hGG' hA hV g M s T R U hL hs hR hU
  have hG : ValuationCondition G := hGG'.1
  obtain ⟨-, hM, h4, -, ht, -⟩ := id hL
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hsucc : ∀ i, G^[i + 1] s = G (G^[i] s) := fun i => Function.iterate_succ_apply' G i s
  have hle' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (monotoneGtPow_2 hG hi s).trans (hGG'.2 s)
  have hlev := hs.level
  set N := (G^[25] s)!
  have inlInr : 0 < N := Nat.factorial_pos _
  have hsG : s + 2 ≤ G^[25] s :=
    (addBound_28 hG s).trans (by simpa using monotoneGtPow_2 hG (show 1 ≤ 25 by norm_num) s)
  have hN2 : 2 * T.N₀ ∣ N := by
    have h1 : 2 * T.N₀ ∣ s ! * 2 ! := by
      rw [mul_comm]
      exact mul_dvd_mul hs.addLtCard.2.2.2.2 (by simp [Nat.factorial])
    exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add s 2).trans (Nat.factorial_dvd_factorial hsG))
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  have hNdImpl : (G^[10] s)! ∣ N := Nat.factorial_dvd_factorial (monotoneGtPow_2 hG (by norm_num) s)
  have hPowEqPowLePowLeft_3 : (G^[25] s)! ∣ N := dvd_rfl
  have cardInProof_126 : T.c ∣ N := Nat.dvd_factorial T.ofRealPosDef (hs.addLtCard.1.trans (by omega))
  have hsmImpl : ∀ k, SmoothChartCondition_2 (T.ConeCarrier N k) (algebraMapSubalgebraOpens (g := g) M) :=
    fun k => leSelfPow_3 hG hA hL hs inlInr hNdImpl k
  obtain ⟨σ, powersInProof, hSqrtIdentity, hMem_33⟩ := genEqAlgebraMap g
  choose B inlInr_148 inlInr_147 using fun k => T.minorEqAlgebraMap inlInr hN2 k
  have B' := fun k => (T.injectiveSubtype inlInr hN2 k).some
  choose P hNatDegreeLeN hPc hPv hSubringGtMvPolynomial using fun k => (B k).derivEqVolume hM h2
  choose P' hCoeffEqInvMulCancel hCoeffIdentity_9 coneInProof_51 hMonicIdentity using fun k => (B' k).derivEqVolume hM h2
  have hsmImpl_2 := fun k => T.injectiveSubtypeSubalgebraOpens hM h2 ht inlInr hN2 k (P' k) (hCoeffEqInvMulCancel k)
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
  let w : T.cone.θ ⊕ T.cone.η → T.cone.subalgebraInProof_17 := fun l => T.cone.zMod_22 (X l)
  have withZeroInProof : ∀ F, aeval w F = T.cone.zMod_22 F := aevalEqIdeal T.cone.I
  have hw : Function.Surjective (aeval w : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] T.cone.subalgebraInProof_17) :=
    fun r => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨F, withZeroInProof F⟩
  have heightLeFinrank : AlgebraicIndependentFamCondition s (Sum.elim (fun l => algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (w l))
      (algebraMapSubalgebraOpens (g := g) M)) := hs.sized
  have hκ : card (Fin T.r) ≤ s := by
    rw [Fintype.card_fin]
    exact hs.addLtCard.2.1
  have hH : ∀ k, Bounded s (T.ch k) := hs.formsImpl.2.2.1
  have hH0 : ∀ k, aeval w (T.ch k) ≠ 0 := fun k h =>
    T.hConeNotMem k (Ideal.Quotient.eq_zero_iff_mem.1 ((withZeroInProof _).symm.trans h))
  have hMaxBound_2 : ∀ m k, T.polynomialMvPolynomial_5 m k = (m : T.cone.subalgebraInProof_17) * aeval w (T.ch k) := fun m k => by
    rw [withZeroInProof]
    show Ideal.Quotient.mk T.cone.I (C (m : ℤ) * T.ch k) = _
    rw [map_mul, map_natCast C, map_natCast]
  have hD : ∀ k, T.polynomialMvPolynomial_5 N k = (N : T.cone.subalgebraInProof_17) * aeval w (T.ch k) := hMaxBound_2 N
  have hvan := fun k => ringHomKer_7 T.injectiveAlgebraMap_2 w hw (algebraMapSubalgebraOpens (g := g) M)
    (valueNeZero_47 M) hG hA heightLeFinrank hκ T.ch hH hH0 inlInr hNdImpl (T.polynomialMvPolynomial_5 N) hD hV
    (fun k => (B k).inrInl_21) hsmImpl k
  have hnoe : ∀ k, IsNoetherianRing (T.ConeCarrier N k) := fun k => by
    have := T.isLocalizationAway_2 inlInr k
    exact IsLocalization.isNoetherianRing (Submonoid.powers (T.polynomialMvPolynomial_5 N k)) _ inferInstance
  have hproj := fun k m (hm : G^[20] s ≤ m) =>
    haveI := hnoe k
    ringHomKer_4 (valueNeZero_47 M) (B k).inrInl_21 (hsmImpl k)
      fun B' _ _ => hvan k B' 0 m hm
  have : IsDomain T.cone.subalgebraInProof_17 := Function.Injective.isDomain _ T.injectiveAlgebraMap_2
  have hpos := finrankPos_7 T.injectiveAlgebraMap_2 c₀ (valueNeZero_47 M c₀) (G^[20] s)
  have hr := fun k => (finrankIdentity_26 (y := algebraMapSubalgebraOpens (g := g) M) (m := G^[20] s)
    T.injectiveAlgebraMap_2 (T.valueNeZero_68 inlInr k)).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
  have hcard : card (CharZeroDerivationRankGermData g M) ≤ s := cardBound_221.trans (by omega)
  have hrank : Module.finrank T.cone.subalgebraInProof_17 (iteratedPreimage T.cone.subalgebraInProof_17 (algebraMapSubalgebraOpens (g := g) M) (G^[20] s)) - 1
      ≤ G' s := by
    have h1 := finrankLeCard_7 (B := T.cone.subalgebraInProof_17) (algebraMapSubalgebraOpens (g := g) M) (G^[20] s)
    have h2 : card (CharZeroDerivationRankGermData g M) ^ G^[20] s ≤ G^[21] s := by
      rw [hsucc 20]
      exact (Nat.pow_le_pow_left hcard _).trans (powBoundInProof_189 hG (bLePow_3 hG 20 s))
    have h3 := hle' 21 (by norm_num)
    omega
  have hwt : ∀ l, T.cone.expBound l ≤ s := fun l => by
    cases l with
    | inl a =>
      show 1 ≤ s
      omega
    | inr y => exact hs.weight y
  have hgr : ∀ F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, aeval w F = 0 →
      ∀ d, aeval w (weightedHomogeneousComponent T.cone.expBound d F) = 0 := fun F hF d => by
    rw [withZeroInProof] at hF ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (T.cone.submoduleIdentity F (Ideal.Quotient.eq_zero_iff_mem.1 hF) d)
  have memComplSingletonIff : G^[20] s + 2 ≤ G^[21] s := by
    rw [hsucc 20]
    exact addBound_28 hG _
  obtain ⟨L, d, V, l, hBaseChangeIdentity_2, hds, hVbImpl, hDepEqAlgebraMap, hls⟩ := iteratedPreimageEqSum T.injectiveAlgebraMap_2 w hw
    (algebraMapSubalgebraOpens (g := g) M) (valueNeZero_47 M) hG hA heightLeFinrank hκ T.ch hH hH0 inlInr hPowEqPowLePowLeft_3 (T.polynomialMvPolynomial_5 N) hD
    T.cone.expBound hwt hgr σ (fun l => T.algebraMapIdentity_90 hMem_33 (isWeightedHomogeneous_X ℤ T.cone.expBound l)) (powersInProof M)
    (t := Sum.inl) (fun _ => rfl) hspanImpl (G^[20] s + 2) memComplSingletonIff (fun k => hproj k (G^[20] s + 2) (by omega))
  have h21 : G^[20] s ≤ G^[21] s := monotoneGtPow_2 hG (by norm_num) s
  choose supportLeLog hLeadingCoeffNeMulNeZero coneInProof_53 hUnivGtGood using fun k => ringHomKer_6 T.injectiveAlgebraMap_2 w hw
    (algebraMapSubalgebraOpens (g := g) M) (valueNeZero_47 M) hG hA heightLeFinrank hκ T.ch hH hH0 inlInr hNdImpl (T.polynomialMvPolynomial_5 N) hD dvd_rfl k
    (by omega) hcard (P k) (P' k) (fun j f => by rw [hCoeffEqInvMulCancel, hNatDegreeLeN]) (by rw [hCoeffIdentity_9, hPc]) (by rw [coneInProof_51, hPv]) c₀ ((hsmImpl_2 k).2 c₀)
    (hsmImpl_2 k).1 (B' k).inrInl_21 (fun _ hIdealDivisibility => (B' k).existsAdjoinRange_3 hM c₀ hIdealDivisibility.ne_top) (hvan k)
    (hproj k _ le_rfl) (hr k) (l k) V hBaseChangeIdentity_2 (fun j γ => (hVbImpl j γ).1) (hDepEqAlgebraMap k) (hls k) fun E j β => by
      obtain ⟨C, e, m', hC, he, hm0, hmdImpl, hEqImpl⟩ := derivDerivation hG hA hL hs inlInr hNdImpl k (P k)
        (hNatDegreeLeN k) (hPc k) (hPv k) c₀ (G^[20] s) h21 E j β
      refine ⟨C, e, m', hC, he, hm0, hmdImpl, ?_⟩
      refine (congrArg (fun x : T.cone.subalgebraInProof_17 => algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) x ^ e *
        (algebraMapSubalgebraOpens M c₀ ^ (G^[20] s + 2) * (P k).field E j (depInProof_12 (algebraMapSubalgebraOpens (g := g) M) β /
          algebraMapSubalgebraOpens M c₀ ^ G^[20] s))) (hMaxBound_2 m' k).symm).trans (hEqImpl.trans (Finset.sum_congr rfl fun γ _ => ?_))
      exact congrArg (fun x : T.cone.subalgebraInProof_17 => algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) x *
        depInProof_12 (algebraMapSubalgebraOpens (g := g) M) γ) (withZeroInProof (C γ)).symm
  have hProdEqBy_4 : ∏ k, supportLeLog k ∣ (G' s)! := by
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => coneInProof_53 k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (powDvdMul_4 _ _).trans (Nat.factorial_dvd_factorial ?_)
    have h1 : T.r ≤ G^[60] s := hs.addLtCard.2.1.trans (bLePow_3 hG 60 s)
    have h2 := hle' 61 (by norm_num)
    rw [hsucc 60] at h2
    exact (addBound_40 hG h1).trans h2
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
      den_ne_zero := T.valueNeZero_68 inlInr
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
      order := G^[20] s
      evalEqZero_6 := hvan
      rank := Module.finrank T.cone.subalgebraInProof_17 (iteratedPreimage T.cone.subalgebraInProof_17 (algebraMapSubalgebraOpens (g := g) M) (G^[20] s)) - 1
      projective := fun k => hproj k _ le_rfl
      finrank_eq := hr
      mvPolynomialIteratedPreimage := fun j γ => T.cone.zMod_22 (V j γ)
      monicConditionFactorial := d
      redInProof_4 := fun j γ => T.algebraMapIdentity_90 hMem_33 (hVbImpl j γ).2
      form := l
      hFormEqAlgebraMap := fun k j γ => (hDepEqAlgebraMap k j γ).trans (congrArg _ (withZeroInProof _))
      hIteratedPreimageEqForm := hls
      supportLeLog := ∏ k, supportLeLog k
      independent := fun k A _ x hx => hUnivGtGood k A x fun h0 => hx (by
        rw [Nat.cast_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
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
      formallySmoothBase := fun k => T.formallySmoothInProof inlInr hN₀ k
      partDerivative := fun k f => Classical.choice (T.algebraMapGt_9 inlInr hN₀ k f.2) }
  refine ⟨N, F, Subtype.val, hN₀, Nat.factorial_dvd_factorial (hle' 25 (by norm_num)), hProdEqBy_4, hrank,
    hds.trans (hle' 40 (by norm_num)), hcard, fun a => ⟨a, rfl⟩, ⟨{
      hOpenEquiv := Equiv.refl _
      den_eq := fun _ => rfl
      hCarrierEquiv := Equiv.refl _
      evalIdentity_15 := fun _ => rfl
      zMod_40 := Equiv.refl _
      mulEqDerivative := fun _ => rfl
      rootIff_2 := fun f i => T.hConeEquiv.symm (T.hConeEquivFrame f.1 i)
      frame_eq := fun _ _ => rfl
      hScaleEqPow_2 := hMem_33
      hValuePos_21 := (Finset.prod_pos fun k _ => hLeadingCoeffNeMulNeZero k : 0 < ∏ k, supportLeLog k)
      hNaturalEqOne := rfl
      hIntegerIdentity := rfl
      hNaturalIdentity := rfl }⟩, rfl, fun _ => rfl, fun f i => ?_⟩
  obtain ⟨v, d, hfr, hch, hdiff, hcov, hri⟩ := LiftPositivityCondition_4.derivationEqAlgebraMap_6 T hM h2 inlInr hN2 cardInProof_126 hR U c₀ f.1 i
  exact ⟨v, d, hfr, hch, hdiff, hcov, hri⟩


end Arithmetic.AbelianHeights.ThetaNullHeight
