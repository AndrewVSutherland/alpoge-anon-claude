import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace AevalFinsuppMembershipCondition_2

def ackBound {R : Type} [CommRing R] (t x y : R) : R :=
  (5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
    (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 -
      ((2 * t - 2) * x - 2 * t) * y

def den {R : Type} [CommRing R] (t x : R) : R := (t - 3) ^ 2 * x ^ 4

theorem baseIdentity {K : Type} [Field K] (t x y : K) : valuationIdentity_6 t x y = ackBound t x y / den t x := rfl

theorem ackBoundIdentity {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x y : R) :
    φ (ackBound t x y) = ackBound (φ t) (φ x) (φ y) := by
  simp only [ackBound, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem denIdentity_5 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x : R) :
    φ (den t x) = den (φ t) (φ x) := by
  simp only [den, map_sub, map_mul, map_pow, map_ofNat]

theorem finsuppMembershipIdentity (κ : Type) [Field κ] (t : ℕ) :
    (finsuppMembership (t : ℤ)).map (Int.castRingHom κ) = finsuppMembership (t : κ) := by
  simp [finsuppMembership]

theorem hahnSeriesEqZero {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem hahnSeriesEqPowerSeries {k : Type} [Field k] (q : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff 0 = PowerSeries.constantCoeff q := by
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem hahnSeriesEqZero_2 {k : Type} [Field k] (q : PowerSeries k)
    (hq : PowerSeries.constantCoeff q ≠ 0) : (HahnSeries.ofPowerSeries ℤ k q).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k q).coeff 0 ≠ 0 := by rw [hahnSeriesEqPowerSeries]; exact hq
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hahnSeriesEqZero q _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at h1
  exact h0 (by rw [h1]; rfl)

theorem rootIff {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (x y : K) (a b : ℚ)
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (h : AlgebraMapHahnSeriesCondition j x y a b) (hd : den (t : ℚ) a ≠ 0)
    (hn : ackBound (t : ℚ) a b ≠ 0) :
    (j (valuationIdentity_6 (algebraMap ℚ K t) x y)).order = 0 ∧
      (j (valuationIdentity_6 (algebraMap ℚ K t) x y)).coeff 0 = ackBound (t : ℚ) a b / den (t : ℚ) a := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set ι := HahnSeries.ofPowerSeries ℤ ℚ
  set w := (j y).powerSeriesPart with hw
  have hwy : ι w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = ι (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have htsImpl : j (algebraMap ℚ K t) = ι (t : PowerSeries ℚ) := by
    simp only [map_natCast]
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
  set P := ackBound (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X) w
  set Q := den (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X)
  have hP : PowerSeries.constantCoeff P = ackBound (t : ℚ) a b := by
    rw [ackBoundIdentity, map_natCast, hc0, hw0]
  have hQ : PowerSeries.constantCoeff Q = den (t : ℚ) a := by
    rw [denIdentity_5, map_natCast, hc0]
  have hAevalGtElim : PowerSeries.constantCoeff Q ≠ 0 := hQ ▸ hd
  have hLe_65 : j (valuationIdentity_6 (algebraMap ℚ K t) x y) = ι (P * Q⁻¹) := by
    rw [baseIdentity, map_div₀, ackBoundIdentity j, denIdentity_5 j, htsImpl, hxs, ← hwy, ← ackBoundIdentity ι, ← denIdentity_5 ι,
      map_mul, div_eq_mul_inv]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hAevalGtElim, map_one]
  have hPQ : PowerSeries.constantCoeff (P * Q⁻¹) = ackBound (t : ℚ) a b / den (t : ℚ) a := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [hLe_65]
    apply hahnSeriesEqZero_2
    rw [hPQ]
    exact div_ne_zero hn hd
  · rw [hLe_65, hahnSeriesEqPowerSeries, hPQ]

theorem detDistinct {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hρ : Function.Surjective ρ) (z : V) (hz : ρ z ≠ 0) : (z : K)⁻¹ ∈ V := by
  have hkerImpl : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hu : IsUnit z := by
    by_contra hu
    apply hz
    rw [← RingHom.mem_ker, hkerImpl, IsLocalRing.mem_maximalIdeal]
    exact hu
  obtain ⟨v, hvImpl⟩ := hu.exists_right_inv
  have hv' : (z : K) * (v : K) = 1 := by
    have := congrArg Subtype.val hvImpl
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem finrankIdentity_67 {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra K K']
    [Algebra ℚ K'] [IsScalarTower ℚ K K'] (x : K) (d n : ℕ) (hx : finrank ℚ⟮x⟯ K = d)
    (hd : 0 < d) (hK : finrank K K' = n) (hn : 0 < n) :
    finrank ℚ⟮algebraMap K K' x⟯ K' = d * n := by
  set E := ℚ⟮x⟯
  haveI : FiniteDimensional E K := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have h1 : finrank E K' = d * n := by rw [← Module.finrank_mul_finrank E K K', hx, hK]
  set ι := IsScalarTower.toAlgHom ℚ K K'
  have hmapImpl : E.map ι = ℚ⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let f : E →+* ↥(E.map ι) := (ι.toRingHom.comp (algebraMap E K)).codRestrict
    (E.map ι).toSubring (fun z => ⟨z, z.2, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · apply Subtype.ext
      have := congrArg Subtype.val h
      exact ι.toRingHom.injective this
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨⟨y, hy⟩, rfl⟩
  have h2 : finrank (E.map ι) K' = d * n := by
    rw [← h1]
    symm
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl K') ?_
    ext z
    rfl
  rw [hmapImpl] at h2
  exact h2

theorem mvPolynomialValuation (b : IndependentGeneratorDimensionData) (reflectMap_2 : UpdateConditionCondition) (hyp : NumberFieldFinitePlaceCondition_53) (red : AbsoluteValueValuationSubring)
    (powerSeries_59 : PerfectFieldFinsuppMembership) (n t : ℕ) (hn : 0 < n) {K0 K' : Type} [Field K0] [Field K']
    [Algebra ℚ K0] [Algebra K0 K'] [Algebra ℚ K'] [IsScalarTower ℚ K0 K'] {x y : K0}
    (hH : TranscendentalAevalCondition_2 (finsuppMembership (t : ℚ)) x y) {w : K'}
    (hw : AlgebraMapFinrankCondition n (valuationIdentity_6 (algebraMap ℚ K0 t) x y) w) (v : FinitePlace ℚ)
    (hvImpl : v (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1) :
    ValuationSubringAlgebraMapCondition_6 K' (2 * n + 1 - n.gcd 4) v.1 := by
  set N : ℤ := 6 * n * ((t : ℤ) * (t + 1) * (3 * t - 1) * (t - 3)) with hN
  have hNMembership : v (N : ℚ) = 1 := by
    rw [hN]
    push_cast
    exact hvImpl
  have hfac : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (6 : κ) ≠ 0 ∧ (n : κ) ≠ 0 ∧
      (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := by
    intro κ _ h
    rw [hN] at h
    push_cast at h
    obtain ⟨h', hP⟩ := mul_ne_zero_iff.mp h
    obtain ⟨h6Impl, hn'⟩ := mul_ne_zero_iff.mp h'
    exact ⟨h6Impl, hn', hP⟩
  have hgood : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → IsSmoothIsSaturatedCondition 2 (finsuppMembership (t : κ)) := by
    intro κ _ h
    obtain ⟨h6Impl, -, hP⟩ := hfac κ h
    exact (b.orderInProof_2 κ t h6Impl).1 hP
  have hHZ : TranscendentalAevalCondition_2 ((finsuppMembership (t : ℤ)).map (Int.castRingHom ℚ)) x y := by
    rw [finsuppMembershipIdentity]
    exact hH
  obtain ⟨V, κ, L, _, _, _, ρ, hxV, hyV, hfin, hMulEqLeCeil, hred, hPowerSeries_11⟩ :=
    hyp ℚ K0 (finsuppMembership (t : ℤ)) N x y v (fun κ _ h => by
      have hg := hgood κ h
      rw [finsuppMembershipIdentity]
      exact ⟨hg.1, hg.2.1, by rw [hg.2.2.1]; norm_num⟩) hNMembership hHZ
  rw [finsuppMembershipIdentity] at hPowerSeries_11
  obtain ⟨hIsLocalRingDistinct_2, hOneBound_64, dualNumber_38⟩ := hfac κ hMulEqLeCeil
  haveI := hfin
  set xV : V := ⟨x, hxV⟩
  set elimInrGt : V := ⟨y, hyV⟩
  have aevalInProof_83 : ρ xV ≠ 0 := fun h0 => hred.2.2.2.1 (RingHom.mem_range.mpr ⟨0, by rw [map_zero, h0]⟩)
  have hMaximalIdealEqIdeal : (t : L) - 3 ≠ 0 := by
    have e : (t : L) - 3 = algebraMap κ L ((t : κ) - 3) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [e]
    exact (_root_.map_ne_zero _).mpr (right_ne_zero_of_mul dualNumber_38)
  set mvPolynomialInProof_44 : V := den (t : V) xV
  have hNatDegreeStrictBound_2 : ρ mvPolynomialInProof_44 = den (t : L) (ρ xV) := by
    rw [denIdentity_5]
    simp only [map_natCast]
  have hMvPolynomialDistinct_27 : ρ mvPolynomialInProof_44 ≠ 0 := by
    rw [hNatDegreeStrictBound_2]
    exact mul_ne_zero (pow_ne_zero _ hMaximalIdealEqIdeal) (pow_ne_zero _ aevalInProof_83)
  have hinv := detDistinct ρ hred.2.1 mvPolynomialInProof_44 hMvPolynomialDistinct_27
  set fVImpl : V := ackBound (t : V) xV elimInrGt * ⟨(mvPolynomialInProof_44 : K0)⁻¹, hinv⟩
  have hAckBoundIdentity_3 : ((ackBound (t : V) xV elimInrGt : V) : K0) = ackBound (t : K0) x y := by
    have e := ackBoundIdentity V.subtype (t : V) xV elimInrGt
    simp only [map_natCast] at e
    exact e
  have hMvPolynomialEqDen : (mvPolynomialInProof_44 : K0) = den (t : K0) x := by
    have e := denIdentity_5 V.subtype (t : V) xV
    simp only [map_natCast] at e
    exact e
  have hd0Impl : (mvPolynomialInProof_44 : K0) ≠ 0 := fun h0 => hMvPolynomialDistinct_27 (by rw [show mvPolynomialInProof_44 = 0 from Subtype.ext h0, map_zero])
  have hfVImpl : (fVImpl : K0) = valuationIdentity_6 (algebraMap ℚ K0 t) x y := by
    show ((ackBound (t : V) xV elimInrGt : V) : K0) * (mvPolynomialInProof_44 : K0)⁻¹ = _
    rw [hAckBoundIdentity_3, baseIdentity, map_natCast, ← hMvPolynomialEqDen, div_eq_mul_inv]
  have hAevalIdentity_38 : ρ fVImpl = valuationIdentity_6 (algebraMap κ L t) (ρ xV) (ρ elimInrGt) := by
    have hmul : fVImpl * mvPolynomialInProof_44 = ackBound (t : V) xV elimInrGt := Subtype.ext (by
      show ((ackBound (t : V) xV elimInrGt : V) : K0) * (mvPolynomialInProof_44 : K0)⁻¹ * mvPolynomialInProof_44 = _
      rw [inv_mul_cancel_right₀ hd0Impl])
    have e : ρ fVImpl = ρ (ackBound (t : V) xV elimInrGt) / ρ mvPolynomialInProof_44 := by
      rw [eq_div_iff hMvPolynomialDistinct_27, ← map_mul, hmul]
    rw [e, ackBoundIdentity, hNatDegreeStrictBound_2, baseIdentity]
    simp only [map_natCast]
  have hMulLeOne_2 : 6 * ((t : κ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 := mul_ne_zero hIsLocalRingDistinct_2 dualNumber_38
  have hPowerSeries_8 := powerSeries_59 κ L L n (t : κ) (ρ xV) (ρ elimInrGt) inferInstance hOneBound_64 hMulLeOne_2 hPowerSeries_11
  obtain ⟨L', _, _, w', hw'⟩ := reflectMap_2 L n (ρ fVImpl) hn (by rw [hAevalIdentity_38]; exact hPowerSeries_8.1)
  letI : Algebra κ L' := ((algebraMap L L').comp (algebraMap κ L)).toAlgebra
  haveI : IsScalarTower κ L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hPowerSeries_3 := (powerSeries_59 κ L L' n (t : κ) (ρ xV) (ρ elimInrGt) inferInstance hOneBound_64 hMulLeOne_2 hPowerSeries_11).2 w'
    (by rw [← hAevalIdentity_38]; exact hw')
  exact red ℚ K0 K' κ L L' v.1 V ρ xV fVImpl _ n w w' hn hred (by rw [hfVImpl]; exact hw) hw' hPowerSeries_3

end AevalFinsuppMembershipCondition_2

theorem redHt : GcdConditionCondition_5 := by
  intro b reflectMap_2 powerSeriesEqTeichmuller hyp red powerSeries_59 n t a hn ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  set bbImpl : ℚ := (3 * (t : ℚ) ^ 2 - 10 * t - 1) * (3 * (t : ℚ) ^ 2 + 2 * t + 3) *
    ((t : ℚ) ^ 2 + 10 * t - 3) / (32 * ((t : ℚ) - 1) ^ 3 * ((t : ℚ) + 1) ^ 2) with hbbImpl
  have h1 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
  have h3 : (t : ℚ) - 3 ≠ 0 := by intro h; linarith
  have h4 : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 3 * (t : ℚ) ^ 2 + 6 * t - 1 ≠ 0 := by intro h; nlinarith
  have h6Impl : 3 * (t : ℚ) ^ 2 - 10 * t - 1 ≠ 0 := by intro h; nlinarith
  have h7 : 3 * (t : ℚ) ^ 2 + 2 * t + 3 ≠ 0 := by intro h; nlinarith
  have h8Impl : (t : ℚ) ^ 2 + 10 * t - 3 ≠ 0 := by intro h; nlinarith
  have h9Impl : (t : ℚ) ≠ 0 := by intro h; linarith
  have h10Impl : 3 * (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have complexInProof_10 : bbImpl ≠ 0 := by
    rw [hbbImpl]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h6Impl h7) h8Impl)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) (pow_ne_zero _ h2))
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h5 (mul_ne_zero four_ne_zero h4)
  have hden : AevalFinsuppMembershipCondition_2.den (t : ℚ) a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha0)
  have hcov : AevalFinsuppMembershipCondition_2.ackBound (t : ℚ) a bbImpl = AevalFinsuppMembershipCondition_2.den (t : ℚ) a := by
    rw [ha, hbbImpl]
    unfold AevalFinsuppMembershipCondition_2.ackBound AevalFinsuppMembershipCondition_2.den
    field_simp
    ring
  have hb2 : bbImpl ^ 2 = (finsuppMembership (t : ℚ)).eval a := by
    rw [ha, hbbImpl]
    simp only [finsuppMembership, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
    field_simp
    ring
  have hOfRealHom : (t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h9Impl h2) h10Impl) h3
  obtain ⟨K0, _, _, x, y, hH⟩ := b.orderInProof_4 ℚ (finsuppMembership (t : ℚ))
  have hFinsuppMembershipIdentity_3 : IsSmoothIsSaturatedCondition 2 (finsuppMembership (t : ℚ)) := (b.orderInProof_2 ℚ (t : ℚ) (by norm_num)).1 hOfRealHom
  have hdegImpl : 0 < (finsuppMembership (t : ℚ)).natDegree := by rw [hFinsuppMembershipIdentity_3.2.2.1]; norm_num
  have hnorm : finrank ℚ⟮x⟯ K0 = 2 :=
    (b.normal ℚ K0 (finsuppMembership (t : ℚ)) x y hFinsuppMembershipIdentity_3.1 hFinsuppMembershipIdentity_3.2.1 hdegImpl hH).1
  obtain ⟨j0Impl, hj0⟩ :=
    b.evalCondition ℚ K0 (finsuppMembership (t : ℚ)) x y hFinsuppMembershipIdentity_3.1 hFinsuppMembershipIdentity_3.2.1 hdegImpl hH a bbImpl complexInProof_10 hb2
  have hNLeQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hAddDistinct_15 : 6 * ((t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) hOfRealHom
  have hCgNeMapZero := powerSeries_59 ℚ K0 K0 n (t : ℚ) x y inferInstance hNLeQ hAddDistinct_15 hH
  obtain ⟨K', _, _, w, hw⟩ := reflectMap_2 K0 n _ hn hCgNeMapZero.1
  letI : Algebra ℚ K' := ((algebraMap K0 K').comp (algebraMap ℚ K0)).toAlgebra
  haveI : IsScalarTower ℚ K0 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcg := powerSeries_59 ℚ K0 K' n (t : ℚ) x y inferInstance hNLeQ hAddDistinct_15 hH
  obtain ⟨hordImpl, hcoImpl⟩ := AevalFinsuppMembershipCondition_2.rootIff t x y a bbImpl j0Impl hj0 hden (hcov ▸ hden)
  obtain ⟨j', hj', -, -⟩ := powerSeriesEqTeichmuller ℚ K0 K' n _ w j0Impl 1 hNLeQ hw one_ne_zero hordImpl
    (by rw [hcoImpl, hcov, div_self hden, one_pow])
  refine ⟨K', inferInstance, inferInstance, algebraMap K0 K' x, algebraMap K0 K' y, j', bbImpl,
    ?_, ?_, ?_, hcg.2 w hw, ?_⟩
  · have hy := hH.2.1
    rw [← AevalFinsuppMembershipCondition_2.finsuppMembershipIdentity ℚ t, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hy
    rw [← map_pow, hy, Polynomial.aeval_algebraMap_apply]
  · refine ⟨?_, ?_, ?_, complexInProof_10⟩ <;> rw [hj']
    exacts [hj0.1, hj0.2.1, hj0.2.2.1]
  · exact AevalFinsuppMembershipCondition_2.finrankIdentity_67 x 2 n hnorm two_pos hw.2.2 hn
  · intro v hvImpl
    exact AevalFinsuppMembershipCondition_2.mvPolynomialValuation b reflectMap_2 hyp red powerSeries_59 n t hn hH hw v hvImpl

end Arithmetic.MilnorWood.SharpnessExamples
