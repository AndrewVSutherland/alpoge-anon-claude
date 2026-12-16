import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace valuationIdentityPlace

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
  {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}

theorem maximalIdealEqLog (k : SchemeBranchSmoothCurveIntegralData) (i : S.ι) : Nonempty (PlaceImpl L (S.K i)) := by
  have := k.aevalEqAlgebraMap.ratFunc_8 L (S.K i)
  infer_instance

theorem valuationEqOne_27 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1)
    (h2 : w a⁻¹ ≤ 1) : w a = 1 := by
  rw [map_inv₀] at h2
  have hNeInProof : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ hNeInProof).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem valuationIdentityEqZero_8 (k : SchemeBranchSmoothCurveIntegralData) {β : S.endInProof} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.idealMvPowerSeries β)
    (h2 : a⁻¹ ∈ M.idealMvPowerSeries β) (x : PlaceImpl Ω F) (hx : M.Over x β) : x.valuationIdentity a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.valuationIdentityIff ha] at e1
  rw [x.valuationIdentityIff (inv_ne_zero ha), x.orderIdentity k.aevalEqAlgebraMap.unfoldVAdd ha] at e2
  omega

theorem mulMemIteratedPreimage (k : SchemeBranchSmoothCurveIntegralData) {β : S.endInProof} {a a' : F} (ha : a ∈ M.idealMvPowerSeries β) (ha' : a' ∈ M.idealMvPowerSeries β) :
    a * a' ∈ M.idealMvPowerSeries β :=
  (M.ring k.aevalEqAlgebraMap β).mul_mem ha ha'

theorem topMembership_14 {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (β : S.endInProof) :
    G β / G (S.topInProof β) ∈ M.idealMvPowerSeries β := by
  have h := hG.topInProof (S.topInProof β)
  rwa [S.hTopIdentity, M.topIdentity_4] at h

theorem powMembership_50 (k : SchemeBranchSmoothCurveIntegralData) {β : S.endInProof} {a : F} (h1 : a ∈ M.idealMvPowerSeries β) (h2 : a⁻¹ ∈ M.idealMvPowerSeries β)
    (n : ℤ) : a ^ n ∈ M.idealMvPowerSeries β := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact M.powMembership_21 k.aevalEqAlgebraMap β h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact M.powMembership_21 k.aevalEqAlgebraMap β h2 m

theorem idealEqZero_4 (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (ht : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} (X : Frame Ω F)
    (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (hR : CharZeroDerivationCondition) {γ : S.endInProof} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.idealMvPowerSeries γ)
    (h2 : a⁻¹ ∈ M.idealMvPowerSeries γ) : M.idealInProof Ω γ a = 0 := by
  have hV := k.scaleInProof ht hM
  have hvImpl : M.v γ.1 a = 1 := valuationEqOne_27 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have hred : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.polynomialIdentityEqZero γ.1 a h1.2.1).mp h0
    rw [hvImpl] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a hvImpl] at g2
  rw [hV.qEqIdeal γ a 1 (by rw [one_smul]; exact hvImpl), one_smul]
  rw [γ.2.valuationIdentityIff hred] at g1
  rw [γ.2.valuationIdentityIff (inv_ne_zero hred), γ.2.orderIdentity k.aevalEqAlgebraMap.unfoldVAdd hred] at g2
  omega

theorem idealIdentity_45 (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (ht : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} (hM : ValuationEtaleCoordinatesSlopePar b.1 M)
    (β : S.endInProof) {a : F} (ha : a ≠ 0) (n : ℤ) : M.idealInProof Ω β (a ^ n) = n * M.idealInProof Ω β a := by
  have hV := k.scaleInProof ht hM
  have h1 : M.idealInProof Ω β (1 : F) = 0 := by simpa using hV.submoduleInProof_136 β 1 one_ne_zero
  have hpowImpl : ∀ m : ℕ, M.idealInProof Ω β (a ^ m) = m * M.idealInProof Ω β a := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hV.mulEqAdd_3 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hpowImpl]
  · have h := hV.mulEqAdd_3 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hpowImpl] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end valuationIdentityPlace

theorem valuationIdentityPlace : EndConditionCardConditionCondition := by
  intro k hR hO L Ω F _ _ _ _ _ _ t ht X b S M hM
  have hV := k.scaleInProof ht hM
  have hC := k.aevalEqAlgebraMap
  have hd : ∀ G, TopSizeFinModelData M G → ∀ x, hdivImpl M G x = -x.valuationIdentity (G (M.sp x)) := fun G hG x =>
    (hO L Ω F t ht X b S M hM G hG).1 x _ (M.overInProof x)
  have hvImpl : ∀ G, TopSizeFinModelData M G → ∀ i (P : PlaceImpl L (S.K i)),
      wittVectorIdeal M G i P = -M.idealInProof Ω ⟨i, P⟩ (G ⟨i, P⟩) := fun G hG i P =>
    ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).1
  have hs : ∀ G, TopSizeFinModelData M G → ∀ i (P : PlaceImpl L (S.K i)), arithmeticInProof_21 M G i = M.v i (G ⟨i, P⟩) :=
    fun G hG i P => ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).2.2.1
  refine ⟨fun f hf => ?_, fun G hG => ⟨fun n => ?_, fun G' hG' => ?_, fun G' hu => ?_⟩⟩
  · have hG : TopSizeFinModelData M (fun _ => f) := by
      refine ⟨fun _ => hf, fun β => ?_, fun _ _ _ => rfl, hC.ratFunc_4 Ω F f hf⟩
      show f / f ∈ M.idealMvPowerSeries β
      rw [div_self hf]
      exact (M.ring hC β).one_mem
    refine ⟨hG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hG x, Finsupp.neg_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hf]
    · have hc : M.v i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) = 1 :=
        Classical.epsilon_spec (hV.scale i f hf)
      have hg : M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) ≠ 0 :=
        fun h0 => by
          have h3 := (hM.polynomialIdentityEqZero i _ hc.le).mp h0
          rw [hc] at h3
          exact lt_irrefl _ h3
      have e : wittVectorIdeal M (fun _ => f) i =
          -evalLePow L (M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f)) := by
        ext P
        rw [hvImpl _ hG i P, Finsupp.neg_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hg]
        rfl
      unfold arithmeticInProof_19
      rw [e, EqnLocallyOpensToBaseData.mapNegEq, hC.arithmeticCondition_2 L (S.K i) _ hg, neg_zero]
  · have hPolynomialDvdG : TopSizeFinModelData M (G ^ n) := by
      refine ⟨fun β => ?_, fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G β ^ n ≠ 0
        exact zpow_ne_zero n (hG.ne β)
      · show G (S.topInProof β) ^ n / G β ^ n ∈ M.idealMvPowerSeries β
        rw [← div_zpow]
        exact valuationIdentityPlace.powMembership_50 k (hG.topInProof β) (by rw [inv_div]; exact valuationIdentityPlace.topMembership_14 hG β) n
      · show M.v i (G ⟨i, P⟩ ^ n) = M.v i (G ⟨i, P'⟩ ^ n)
        rw [map_zpow₀, map_zpow₀, hG.size i P P']
      · refine hG.fin.subset fun x hx => ?_
        show x.valuationIdentity (G (M.sp x)) ≠ 0
        intro h0
        apply hx
        show x.valuationIdentity (G (M.sp x) ^ n) = 0
        rw [x.valuationIdentityIdentity hC.unfoldVAdd (hG.ne _), h0, mul_zero]
    refine ⟨hPolynomialDvdG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hPolynomialDvdG, Finsupp.smul_apply, hd _ hG, smul_eq_mul]
      show -x.valuationIdentity (G (M.sp x) ^ n) = _
      rw [x.valuationIdentityIdentity hC.unfoldVAdd (hG.ne _)]
      ring
    · obtain ⟨P⟩ := valuationIdentityPlace.maximalIdealEqLog k i
      have e : wittVectorIdeal M (G ^ n) i = n • wittVectorIdeal M G i := by
        ext Q
        rw [hvImpl _ hPolynomialDvdG, Finsupp.smul_apply, hvImpl _ hG, smul_eq_mul]
        show -M.idealInProof Ω ⟨i, Q⟩ (G ⟨i, Q⟩ ^ n) = _
        rw [valuationIdentityPlace.idealIdentity_45 k ht hM _ (hG.ne _)]
        ring
      refine ⟨e, by unfold arithmeticInProof_19; rw [e, EqnLocallyOpensToBaseData.minpolyLeNatDegree], ?_⟩
      rw [hs _ hPolynomialDvdG i P, hs _ hG i P]
      exact map_zpow₀ _ _ _
  · have liftInProof_38 : TopSizeFinModelData M (G * G') := by
      refine ⟨fun β => mul_ne_zero (hG.ne β) (hG'.ne β), fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G (S.topInProof β) * G' (S.topInProof β) / (G β * G' β) ∈ M.idealMvPowerSeries β
        rw [mul_div_mul_comm]
        exact valuationIdentityPlace.mulMemIteratedPreimage k (hG.topInProof β) (hG'.topInProof β)
      · show M.v i (G ⟨i, P⟩ * G' ⟨i, P⟩) = M.v i (G ⟨i, P'⟩ * G' ⟨i, P'⟩)
        rw [map_mul, map_mul, hG.size i P P', hG'.size i P P']
      · refine (hG.fin.union hG'.fin).subset fun x hx => ?_
        rw [Set.mem_union]
        by_cases h1 : x.valuationIdentity (G (M.sp x)) = 0
        · refine Or.inr fun h2 => hx ?_
          show x.valuationIdentity (G (M.sp x) * G' (M.sp x)) = 0
          rw [hC.unfoldVAdd Ω F x _ _ (hG.ne _) (hG'.ne _), h1, h2, add_zero]
        · exact Or.inl h1
    refine ⟨liftInProof_38, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ liftInProof_38, Finsupp.add_apply, hd _ hG, hd _ hG']
      show -x.valuationIdentity (G (M.sp x) * G' (M.sp x)) = _
      rw [hC.unfoldVAdd Ω F x _ _ (hG.ne _) (hG'.ne _)]
      ring
    · obtain ⟨P⟩ := valuationIdentityPlace.maximalIdealEqLog k i
      have e : wittVectorIdeal M (G * G') i = wittVectorIdeal M G i + wittVectorIdeal M G' i := by
        ext Q
        rw [hvImpl _ liftInProof_38, Finsupp.add_apply, hvImpl _ hG, hvImpl _ hG']
        show -M.idealInProof Ω ⟨i, Q⟩ (G ⟨i, Q⟩ * G' ⟨i, Q⟩) = _
        rw [hV.mulEqAdd_3 _ _ _ (hG.ne _) (hG'.ne _)]
        ring
      refine ⟨e, by unfold arithmeticInProof_19; rw [e, EqnLocallyOpensToBaseData.mLeAdd], ?_⟩
      rw [hs _ liftInProof_38 i P, hs _ hG i P, hs _ hG' i P]
      exact map_mul _ _ _
  · have hu0 : ∀ β, G' β / G β ≠ 0 := fun β => div_ne_zero (hu β).1 (hG.ne β)
    have hu1 : ∀ β, (G' β / G β)⁻¹ ∈ M.idealMvPowerSeries β := fun β => by
      rw [inv_div]
      exact (hu β).2.2
    have hsplit : ∀ β, G' β = G β * (G' β / G β) := fun β =>
      (mul_div_cancel₀ _ (hG.ne β)).symm
    have hvu : ∀ β, M.v β.1 (G' β) = M.v β.1 (G β) := fun β => by
      rw [hsplit β, map_mul, valuationIdentityPlace.valuationEqOne_27 (hu0 β) (hu β).2.1.2.1 (hu1 β).2.1, mul_one]
    have hordImpl : ∀ x : PlaceImpl Ω F, x.valuationIdentity (G' (M.sp x)) = x.valuationIdentity (G (M.sp x)) := fun x => by
      rw [hsplit (M.sp x), hC.unfoldVAdd Ω F x _ _ (hG.ne _) (hu0 _),
        valuationIdentityPlace.valuationIdentityEqZero_8 k (hu0 _) (hu _).2.1 (hu1 _) x (M.overInProof x), add_zero]
    have hByIdentity_687 : TopSizeFinModelData M G' := by
      refine ⟨fun β => (hu β).1, fun β => ?_, fun i P P' => ?_, ?_⟩
      · have h' : G' (S.topInProof β) / G (S.topInProof β) ∈ M.idealMvPowerSeries β := by
          have := (hu (S.topInProof β)).2.1
          rwa [M.topIdentity_4] at this
        have hb := hG.ne β
        have hb' := (hu β).1
        have ho := hG.ne (S.topInProof β)
        have e : G' (S.topInProof β) / G' β =
            G (S.topInProof β) / G β * (G' (S.topInProof β) / G (S.topInProof β)) * (G β / G' β) := by
          field_simp
        rw [e]
        exact valuationIdentityPlace.mulMemIteratedPreimage k (valuationIdentityPlace.mulMemIteratedPreimage k (hG.topInProof β) h') (hu β).2.2
      · exact (hvu ⟨i, P⟩).trans ((hG.size i P P').trans (hvu ⟨i, P'⟩).symm)
      · simp only [hordImpl]
        exact hG.fin
    refine ⟨hByIdentity_687, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [hd _ hByIdentity_687, hd _ hG, hordImpl]
    · funext i
      ext P
      rw [hvImpl _ hByIdentity_687, hvImpl _ hG, hsplit ⟨i, P⟩, hV.mulEqAdd_3 _ _ _ (hG.ne _) (hu0 _),
        valuationIdentityPlace.idealEqZero_4 k ht X hM hR (hu0 _) (hu _).2.1 (hu1 _), add_zero]
    · funext i
      obtain ⟨P⟩ := valuationIdentityPlace.maximalIdealEqLog k i
      rw [hs _ hByIdentity_687 i P, hs _ hG i P]
      exact hvu ⟨i, P⟩
    · ext φ
      show (∀ β, φ / G' β ∈ M.idealMvPowerSeries β) ↔ ∀ β, φ / G β ∈ M.idealMvPowerSeries β
      constructor
      · intro h β
        have e : φ / G β = φ / G' β * (G' β / G β) := (div_mul_div_cancel₀ (hu β).1).symm
        rw [e]
        exact valuationIdentityPlace.mulMemIteratedPreimage k (h β) (hu β).2.1
      · intro h β
        have e : φ / G' β = φ / G β * (G β / G' β) := (div_mul_div_cancel₀ (hG.ne β)).symm
        rw [e]
        exact valuationIdentityPlace.mulMemIteratedPreimage k (h β) (hu β).2.2

end Arithmetic.Parshin.NodalReduction
