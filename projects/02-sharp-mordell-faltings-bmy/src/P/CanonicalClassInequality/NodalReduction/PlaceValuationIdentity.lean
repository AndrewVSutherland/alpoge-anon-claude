import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace placeValuationIdentity_2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}

theorem parEqOne (hM : ValuationEtaleCoordinatesSlopePar b M) (β : S.endInProof) : M.v β.1 (M.par β) = 1 := by
  obtain ⟨h1, h2, -⟩ := hM.par β
  rw [hM.toValuationAlgebraMapInjRedData.redIff h1.2.1]
  intro h0
  rw [h0, PlaceImpl.valuationEqWithZero] at h2
  exact zero_ne_one h2

theorem parNeZero (hM : ValuationEtaleCoordinatesSlopePar b M) (β : S.endInProof) : M.par β ≠ 0 := by
  intro h0
  have h := parEqOne hM β
  rw [h0, map_zero] at h
  exact zero_ne_one h

theorem topEqPar (hM : ValuationEtaleCoordinatesSlopePar b M) {β : S.endInProof} {c : Ω}
    (hc : M.par β * M.par (S.topInProof β) = algebraMap Ω F c) :
    M.v (S.topInProof β).1 (M.par β) = b c ∧ M.v β.1 (M.par (S.topInProof β)) = b c := by
  have e1 := congrArg (M.v (S.topInProof β).1) hc
  have e2 := congrArg (M.v β.1) hc
  rw [map_mul, hM.toValuationAlgebraMapInjRedData.ext, parEqOne hM (S.topInProof β), mul_one] at e1
  rw [map_mul, hM.toValuationAlgebraMapInjRedData.ext, parEqOne hM β, one_mul] at e2
  exact ⟨e1, e2⟩

theorem xEqY_22 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) : x = y :=
  le_antisymm ((iffUnfoldNegLeNegIff hy hx).mp h.ge) ((iffUnfoldNegLeNegIff hx hy).mp h.le)

theorem existsIdealMvPolynomial (hM : ValuationEtaleCoordinatesSlopePar b M) (s : S.ι → Ω) (k : S.endInProof → ℤ) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.rangeBound, logLeNatAbs (b (s (S.topInProof β).1)) - logLeNatAbs (b (s β.1)) = k β * M.lengthInProof β)
    {β : S.endInProof} (hβ : β ∈ S.rangeBound) {c : Ω} (hc0 : c ≠ 0) (hc1 : b c < 1)
    (hc : M.par β * M.par (S.topInProof β) = algebraMap Ω F c) :
    k (S.topInProof β) = -k β ∧ b (s (S.topInProof β).1) = b (s β.1) * b c ^ k β := by
  obtain ⟨e1, e2⟩ := topEqPar hM hc
  have hb0Impl : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
  have hl1Impl : M.lengthInProof β = logLeNatAbs (b c) := by unfold EtaleCoordinates.lengthInProof; rw [e1]
  have hl2Impl : M.lengthInProof (S.topInProof β) = logLeNatAbs (b c) := by unfold EtaleCoordinates.lengthInProof; rw [S.hTopIdentity, e2]
  have hpos : 0 < logLeNatAbs (b c) := (iffUnfoldNegPos hb0Impl).mpr hc1
  have h1 := hk β hβ
  have h2 := hk (S.topInProof β) (S.topMemRangeBound.mpr hβ)
  rw [S.hTopIdentity, hl2Impl] at h2
  rw [hl1Impl] at h1
  refine ⟨?_, ?_⟩
  · have h3 : ((k (S.topInProof β) + k β : ℤ) : ℝ) * logLeNatAbs (b c) = 0 := by push_cast; linarith
    have h4 : ((k (S.topInProof β) + k β : ℤ) : ℝ) = 0 := (mul_eq_zero.mp     h3).resolve_right hpos.ne'
    have h5 : k (S.topInProof β) + k β = 0 := by exact_mod_cast h4
    omega
  · have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    have hj : b (s (S.topInProof β).1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    refine xEqY_22 hj (mul_ne_zero hi (zpow_ne_zero _ hb0Impl)) ?_
    rw [mulBoundInProof_5 hi (zpow_ne_zero _ hb0Impl), powEqMul_6]
    linarith

theorem idealIdentity_45 (Kv : M.toValuationRedRedData.SchemeBranchSmoothCurveIntegralData b) (β : S.endInProof) {a : F} (ha : a ≠ 0) (n : ℤ) :
    M.idealInProof Ω β (a ^ n) = n * M.idealInProof Ω β a := by
  have h1 : M.idealInProof Ω β 1 = 0 := by simpa using Kv.submoduleInProof_136 β 1 one_ne_zero
  have hp : ∀ m : ℕ, M.idealInProof Ω β (a ^ m) = m * M.idealInProof Ω β a := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, Kv.mulEqAdd_3 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · have e := Kv.mulEqAdd_3 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hp] at e
    rw [zpow_neg, zpow_natCast]
    linarith

section FlatComapBoundMemSpanData

variable {s : S.ι → Ω} {k : S.endInProof → ℤ} {G : S.endInProof → F}

theorem valueNeZero_271 (hM : ValuationEtaleCoordinatesSlopePar b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) (β : S.endInProof) : G β ≠ 0 := by
  rw [hG β, Algebra.smul_def]
  refine mul_ne_zero ((map_ne_zero _).mpr (hs _)) ?_
  split_ifs
  · exact zpow_ne_zero _ (parNeZero hM β)
  · exact one_ne_zero

theorem mapZpowOneZpowEq (hM : ValuationEtaleCoordinatesSlopePar b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) (β : S.endInProof) :
    M.v β.1 (G β) = b (s β.1) := by
  rw [hG β, hM.toValuationAlgebraMapInjRedData.mulIdentity_27]
  split_ifs
  · rw [map_zpow₀, parEqOne hM β, one_zpow, mul_one]
  · rw [map_one, mul_one]

theorem valuationIdentityEqZero_24 [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (hM : ValuationEtaleCoordinatesSlopePar b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) {x : PlaceImpl Ω F}
    {β : S.endInProof} (hx : M.Over x β) : x.valuationIdentity (G β) = 0 := by
  rw [hG β, Algebra.smul_def, x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc (hs _)]
  split_ifs with hβ
  · obtain ⟨c, hc0, -, hc⟩ := (hM.par β).2.2 hβ
    have g1 := (hM.par β).1.1 x hx
    have g2 := (hM.par (S.topInProof β)).1.1 x (M.overIff.mpr hx)
    rw [x.valuationIdentityIff (parNeZero hM β)] at g1
    rw [x.valuationIdentityIff (parNeZero hM (S.topInProof β))] at g2
    have e := congrArg x.valuationIdentity hc
    rw [hC.unfoldVAdd Ω F x _ _ (parNeZero hM _) (parNeZero hM _), hC.ratFunc Ω F x c hc0] at e
    rw [x.valuationIdentityIdentity hC.unfoldVAdd (parNeZero hM β)]
    have h0 : x.valuationIdentity (M.par β) = 0 := by omega
    rw [h0, mul_zero]
  · exact x.valuationIdentityIffExp hC.unfoldVAdd

theorem finrankIdentityEqZero [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (hM : ValuationEtaleCoordinatesSlopePar b M) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.rangeBound, logLeNatAbs (b (s (S.topInProof β).1)) - logLeNatAbs (b (s β.1)) = k β * M.lengthInProof β)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) (β : S.endInProof) :
    G (S.topInProof β) / G β ∈ M.idealMvPowerSeries β := by
  by_cases hβ : β ∈ S.rangeBound
  · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨hToSubringEqOne, hbs⟩ := existsIdealMvPolynomial hM s k hs hk hβ hc0 hc1 hc
    have hp := parNeZero hM β
    have hq : M.par (S.topInProof β) = algebraMap Ω F c * (M.par β)⁻¹ := by
      rw [← hc]; field_simp
    have h1 := zpow_ne_zero (k β) hp
    have h2 : algebraMap Ω F (s β.1) ≠ 0 := (map_ne_zero _).mpr (hs _)
    have e : G (S.topInProof β) / G β = algebraMap Ω F (s (S.topInProof β).1 * c ^ (-k β) * (s β.1)⁻¹) := by
      rw [hG (S.topInProof β), hG β, ite_eq_left (S.topMemRangeBound.mpr hβ), ite_eq_left hβ, hToSubringEqOne, hq,
        Algebra.smul_def, Algebra.smul_def, mul_zpow, inv_zpow', neg_neg, map_mul, map_mul,
        map_inv₀, map_zpow₀]
      field_simp
    rw [e]
    refine M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β (le_of_eq ?_)
    have hb0Impl : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, hbs, zpow_neg, mul_assoc (b (s β.1)),
      mul_inv_cancel₀ (zpow_ne_zero _ hb0Impl), mul_one, mul_inv_cancel₀ hi]
  · have ho := S.rangeBoundIffTop.mp hβ
    rw [ho, div_self (valueNeZero_271 hM hs hG β), ← map_one (algebraMap Ω F)]
    exact M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β (by rw [map_one])

theorem idealEqRangeBound (hM : ValuationEtaleCoordinatesSlopePar b M) (Kv : M.toValuationRedRedData.SchemeBranchSmoothCurveIntegralData b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) (β : S.endInProof) :
    M.idealInProof Ω β (G β) = if β ∈ S.rangeBound then k β else 0 := by
  rw [hG β, Algebra.smul_def]
  split_ifs with hβ
  · rw [Kv.mulEqAdd_3 β _ _ ((map_ne_zero _).mpr (hs _)) (zpow_ne_zero _ (parNeZero hM β)),
      Kv.submoduleInProof_136 β _ (hs _), zero_add, idealIdentity_45 Kv β (parNeZero hM β)]
    have h1 : M.idealInProof Ω β (M.par β) = 1 := by
      rw [Kv.qEqIdeal β (M.par β) 1 (by rw [one_smul]; exact parEqOne hM β), one_smul]
      exact (hM.par β).2.1
    rw [h1, mul_one]
  · rw [mul_one, Kv.submoduleInProof_136 β _ (hs _)]

theorem rangeBoundIdentity_11 (hM : ValuationEtaleCoordinatesSlopePar b M) (Kv : M.toValuationRedRedData.SchemeBranchSmoothCurveIntegralData b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) (i : S.ι) :
    arithmeticInProof_19 M G i = -∑ β ∈ S.rangeBound with β.1 = i, k β := by
  set T := S.rangeBound.filter (fun β : S.endInProof => β.1 = i) with hT
  have hf : ∀ P, -M.idealInProof Ω ⟨i, P⟩ (G ⟨i, P⟩) =
      -(if (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound then k ⟨i, P⟩ else 0) := fun P => by
    rw [idealEqRangeBound hM Kv hs hG]
  have hsub : Function.support (fun P => -M.idealInProof Ω ⟨i, P⟩ (G ⟨i, P⟩)) ⊆
      ↑(T.preimage (Sigma.mk (β := fun j => PlaceImpl L (S.K j)) i)
        sigma_mk_injective.injOn) := by
    intro P hP
    rw [Function.mem_support, hf] at hP
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, hT, Finset.mem_filter]
    by_contra h
    apply hP
    rw [ite_eq_right fun hn => h ⟨hn, rfl⟩, neg_zero]
  have hfin : (Function.support fun P => -M.idealInProof Ω ⟨i, P⟩ (G ⟨i, P⟩)).Finite :=
    (Finset.finite_toSet (T.preimage (Sigma.mk (β := fun j => PlaceImpl L (S.K j)) i)
        sigma_mk_injective.injOn)).subset hsub
  have hvImpl : ∀ P, wittVectorIdeal M G i P = -(if (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound then k ⟨i, P⟩ else 0) :=
    fun P => by unfold wittVectorIdeal; rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hfin, hf]
  have hsupp : (wittVectorIdeal M G i).support ⊆ T.preimage (Sigma.mk (β := fun j => PlaceImpl L (S.K j)) i)
        sigma_mk_injective.injOn := by
    intro P hP
    rw [Finsupp.mem_support_iff, hvImpl, ← hf] at hP
    exact hsub hP
  have hpre : ∀ P ∈ T.preimage (Sigma.mk (β := fun j => PlaceImpl L (S.K j)) i)
        sigma_mk_injective.injOn,
      wittVectorIdeal M G i P = (fun β : S.endInProof => -k β) (Sigma.mk i P) := by
    intro P hP
    rw [Finset.mem_preimage, hT, Finset.mem_filter] at hP
    rw [hvImpl, ite_eq_left hP.1]
  unfold arithmeticInProof_19 EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), Finset.sum_congr rfl hpre,
    Finset.sum_preimage (Sigma.mk i) T _ (fun β : S.endInProof => -k β), Finset.sum_neg_distrib]
  intro x hx hr
  rcases x with ⟨j, P⟩
  rw [hT, Finset.mem_filter] at hx
  obtain rfl : j = i := hx.2
  exact (hr ⟨P, rfl⟩).elim

theorem unfoldCiSupConstEq (hC : CardInjectiveSupportMonomialPrimes) (hM : ValuationEtaleCoordinatesSlopePar b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) (i : S.ι) :
    arithmeticInProof_21 M G i = b (s i) := by
  have := hC.ratFunc_8 L (S.K i)
  have h : ∀ P, M.v i (G ⟨i, P⟩) = b (s i) := fun P => mapZpowOneZpowEq hM hG ⟨i, P⟩
  unfold arithmeticInProof_21
  simp only [h]
  exact ciSup_const

end FlatComapBoundMemSpanData

end placeValuationIdentity_2

theorem placeValuationIdentity_2 : EndConditionCondition := by
  intro evalEqPow _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM s k G hs hk hG
  have hC := evalEqPow.aevalEqAlgebraMap
  have Kv := evalEqPow.scaleInProof hB hM
  have hz : ∀ x : PlaceImpl Ω F, -x.valuationIdentity (G (M.sp x)) = 0 := fun x => by
    rw [placeValuationIdentity_2.valuationIdentityEqZero_24 hC hM hs hG (M.overInProof x), neg_zero]
  refine ⟨⟨placeValuationIdentity_2.valueNeZero_271 hM hs hG, placeValuationIdentity_2.finrankIdentityEqZero hC hM hs hk hG,
    fun i P P' => (placeValuationIdentity_2.mapZpowOneZpowEq hM hG ⟨i, P⟩).trans (placeValuationIdentity_2.mapZpowOneZpowEq hM hG ⟨i, P'⟩).symm,
    Set.finite_empty.subset fun x hx => hx (placeValuationIdentity_2.valuationIdentityEqZero_24 hC hM hs hG (M.overInProof x))⟩,
    ?_, fun i => ⟨placeValuationIdentity_2.unfoldCiSupConstEq hC hM hG i, placeValuationIdentity_2.rangeBoundIdentity_11 hM Kv hs hG i⟩⟩
  have hfin : (Function.support fun x : PlaceImpl Ω F => -x.valuationIdentity (G (M.sp x))).Finite := by
    simp [hz]
  ext x
  unfold hdivImpl
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hfin, hz]
  simp

end Arithmetic.Parshin.NodalReduction
