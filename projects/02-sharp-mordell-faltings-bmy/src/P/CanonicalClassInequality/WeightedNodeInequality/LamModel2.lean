import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.WeightedNodeInequality.LamModel3

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace CountCondition_3

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem sumIdentity_573 {ι : Type} (X : Frame Ω F) (P : Finset ι) (f : ι → PlaceImpl Ω F → ℝ) (n : ℤ) (q : F) :
    sumInProof_4 X (fun y => ∑ β ∈ P, f β y) n q = ∑ β ∈ P, sumInProof_4 X (f β) n q := by
  unfold sumInProof_4
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem mulIdentity_1042 (X : Frame Ω F) (c : ℝ) (f : PlaceImpl Ω F → ℝ) (n : ℤ) (q : F) :
    sumInProof_4 X (fun y => c * f y) n q = c * sumInProof_4 X f n q := by
  unfold sumInProof_4
  rw [Finsupp.mul_sum]
  congr 1
  ext y m
  ring

end CountCondition_3

theorem lamModel_6 : CountConditionBoundedDegreeCondition := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs hd
  obtain ⟨d₀, hd₀, hsuImpl, -⟩ := hd.toLexIdentity
  have hpre := hP.model.pre
  have hR := o.prodEqZero.rings L Ω F t hB E.X b S M hpre
  have hC := o.parInProof_5 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have hcoImpl := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.parInProof L Ω F t hB E.X b S M hpre
  have honeImpl := o.prodEqZero.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, hIntermediateFieldNonneg, -⟩, -⟩ := o.prodEqZero.integerInProof_3 L Ω F t hB E.X b S M hpre
  have hgen0 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have hValuationIdentityIdentity_15 : ∀ y β, M.Over y β → y.valuationIdentity (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (honeImpl _ hK0).1 y β hy
    rw [hIntermediateFieldNonneg] at this
    simp only [Pi.inv_apply] at this
    linarith
  have hValuationIdentityEqMul : ∀ y β, M.Over y β → y.valuationIdentity (G β) = -((n : ℤ) * E.X.K y) := by
    intro y β hy
    have := (honeImpl _ hG.rangeEqTop).1 y β hy
    rw [hG.aMemB] at this
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    linarith
  have hPar_3 : ∀ β, ∀ a ∈ M.idealMvPowerSeries β, -a ∈ M.idealMvPowerSeries β := fun β a ha =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => V.neg_mem _ (hV a ha)
  have hPar_2 : ∀ β, (-1 : F) ∈ M.idealMvPowerSeries β := fun β =>
    ((hR.2 β).2.2.1 _).2 fun V _ _ => V.neg_mem _ V.one_mem
  have hValuationSubringIdentity_5 : ∀ β, ∀ a ∈ M.idealMvPowerSeries β, a ∈ valuationSubringInProof_17 M β := fun β a ha => ((hR.2 β).2.2.2 a ha).1
  have hlen : ∀ β ∈ P, 0 ≤ M.lengthInProof β := fun β hβ => ((hcoImpl β).2.2.2 (hP.sub hβ)).1.le
  have elimNode : ∀ β, β ∈ P ∨ S.topInProof β ∈ P → β ∈ S.rangeBound := by
    rintro β (h | h)
    · exact hP.sub h
    · have h' := hP.sub h
      simp only [FintFieldAlgRedData.rangeBound, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.hTopIdentity] at h' ⊢
      exact fun e => h' e.symm
  have hxx : ∀ β, β ∈ P ∨ S.topInProof β ∈ P → matrixLog M P β = M.par β ∧ matrixLog M P (S.topInProof β) = M.par (S.topInProof β) := by
    intro β h
    have h' : S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P := by rw [S.hTopIdentity]; exact h.symm
    exact ⟨by simp [matrixLog, h], by simp only [matrixLog, h', ite_true]⟩
  have hxx' : ∀ β, ¬(β ∈ P ∨ S.topInProof β ∈ P) → matrixLog M P β = 1 := fun β h => by simp [matrixLog, h]
  have hParTop : ∀ β (w₀ : Ω), M.par β * M.par (S.topInProof β) = algebraMap Ω F w₀ → M.lengthInProof β = logLeNatAbs (b.1 w₀) := by
    intro β w₀ hw
    have h1 := (hcoImpl (S.topInProof β)).2.2.1
    have h2 : M.v (S.topInProof β).1 (M.par β) * M.v (S.topInProof β).1 (M.par (S.topInProof β)) = b.1 w₀ := by
      rw [← map_mul, hw, hpre.ext]
    rw [h1, mul_one] at h2
    simp only [EtaleCoordinates.lengthInProof, h2]
  have hparImpl : ∀ β, β ∈ P ∨ S.topInProof β ∈ P →
      (valuationSubringInProof_17 M β).valuation (M.par (S.topInProof β)) ≤ (valuationSubringInProof_17 M β).valuation (M.par β) := by
    intro β h
    obtain ⟨w₀, hw0, hwb, hw⟩ := (hpre.par β).2.2 (elimNode β h)
    have h1 := (hcoImpl β).2.2.1
    have hp0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    rw [comapIffValuation_5 _ hp0, ((hR.2 β).1 _)]
    have h2 : M.v β.1 (M.par (S.topInProof β)) = b.1 w₀ := by
      have := congrArg (M.v β.1) hw
      rw [map_mul, h1, one_mul, hpre.ext] at this
      exact this
    have h3 : M.v β.1 (M.par (S.topInProof β) / M.par β) = b.1 w₀ := by rw [map_div₀, h1, h2, div_one]
    refine ⟨h3.le.trans hwb.le, Or.inl ?_⟩
    exact (hpre.polynomialIdentityEqZero β.1 _ (h3.le.trans hwb.le)).2 (h3 ▸ hwb)
  have hParDistinct_2 : ∀ β, β ∈ P ∨ S.topInProof β ∈ P → M.par β ≠ 0 := by
    intro β h
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 (elimNode β h)
    exact fun e => hw0 (by simpa [e] using hw.symm)
  have hRelativeInequalityAtEqBy : ∀ β, β ∈ P ∨ S.topInProof β ∈ P → ContainsNodeRingAndRatio M P β (valuationSubringInProof_17 M β) := by
    intro β h
    refine ⟨hValuationSubringIdentity_5 β, ?_⟩
    rw [(hxx β h).1, (hxx β h).2, ← comapIffValuation_5 _ (hParDistinct_2 β h)]
    exact hparImpl β h
  have hInjectiveIdentityEqValuation : ∀ β (V : ValuationSubring F), (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) → injectiveIdentity d V = V.valuation (G β) :=
    fun β V hV => (hsuImpl V).trans (hd₀.size β V hV)
  have hkkImpl : ∀ β β', β' ∈ ({β} : Finset S.endInProof) ∨ S.topInProof β' ∈ ({β} : Finset S.endInProof) → k β' = k β := by
    intro β β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · rw [h]
    · rw [← h, hk.topInProof]
  have hMaxIdentity_5 : ∀ β ∈ P, ∀ β', β' ∈ ({β} : Finset S.endInProof) ∨ S.topInProof β' ∈ ({β} : Finset S.endInProof) → β' ∈ P ∨ S.topInProof β' ∈ P := by
    intro β hβ β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr (h ▸ hβ)
  have hsub : ∀ β ∈ P, ({β} : Finset S.endInProof) ⊆ S.rangeBound := fun β hβ => by
    simpa using hP.sub hβ
  have hZImpl := fun β (hβ : β ∈ P) => o.zeros L Ω F t hB E.X b S M hpre {β} (hsub β hβ)
  set μ₁ : S.endInProof → PlaceImpl Ω F → ℝ := fun β y => ∑ β' ∈ ({β} : Finset S.endInProof) with M.Over y β', M.lengthInProof β' / 2
  have hμ : (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.lengthInProof β / 2) = fun y => ∑ β ∈ P, (k β : ℝ) * μ₁ β y := by
    ext y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [μ₁, Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> ring
  have hCombIdentity : ∀ (m : ℤ) (q : F) (a : S.endInProof → ℝ), (∀ β ∈ P, sumInProof_4 E.X (μ₁ β) m q ≤ a β) →
      sumInProof_4 E.X (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.lengthInProof β / 2) m q ≤ ∑ β ∈ P, (k β : ℝ) * a β := by
    intro m q a h
    rw [hμ, CountCondition_3.sumIdentity_573]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [CountCondition_3.mulIdentity_1042]
    exact mul_le_mul_of_nonneg_left (h β hβ) (Nat.cast_nonneg _)
  have hmem : ∀ β, β ∈ P ∨ S.topInProof β ∈ P → valuationSubringInProof_17 M β ∈ (P ∪ P.image S.topInProof).image (valuationSubringInProof_17 M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.topInProof β, h, S.hTopIdentity β⟩)
  have existsDenCast : ∀ β ∈ P, (k β : ℝ) * M.lengthInProof β = N * logLeNatAbs (b.1 ω) := by
    intro β hβ
    have h := congrArg logLeNatAbs (hk.pow β hβ).2
    simp only [logLeNatAbs, NNReal.coe_pow, Real.log_pow, EtaleCoordinates.lengthInProof] at h ⊢
    ring_nf at h ⊢
    linarith
  have hsq : ∀ β ∈ P, (k β : ℝ) * ((k β : ℝ) * M.lengthInProof β) = (N : ℝ) ^ 2 * (logLeNatAbs (b.1 ω) ^ 2 / M.lengthInProof β) := by
    intro β hβ
    by_cases hl : M.lengthInProof β = 0
    · have h0 : (N : ℝ) * logLeNatAbs (b.1 ω) = 0 := by rw [← existsDenCast β hβ, hl, mul_zero]
      simp [hl]
    · calc (k β : ℝ) * ((k β : ℝ) * M.lengthInProof β) = ((k β : ℝ) * M.lengthInProof β) ^ 2 / M.lengthInProof β := by field_simp
        _ = _ := by rw [existsDenCast β hβ]; ring
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.lengthInProof β / 2, (P ∪ P.image S.topInProof).image (valuationSubringInProof_17 M),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V hOneIdentity_21
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.idealMvPowerSeries β₀, a ∈ V := fun a ha =>
      (hOneIdentity_21 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have hO' : ∀ a ∈ M.idealMvPowerSeries (S.topInProof β₀), a ∈ V := fun a ha => hO a (M.topIdentity_4 β₀ ▸ ha)
    obtain ⟨β', hRelativeInequalityAtOver, isIntegralInProof_181, hov⟩ : ∃ β', (∀ a ∈ M.idealMvPowerSeries β', a ∈ V) ∧ ContainsNodeRingAndRatio M P β' V ∧ M.Over y β' := by
      rcases V.mem_or_inv_mem (matrixLog M P (S.topInProof β₀) / matrixLog M P β₀) with h | h
      · exact ⟨β₀, hO, ⟨hO, h⟩, Or.inl rfl⟩
      · refine ⟨S.topInProof β₀, hO', ⟨hO', ?_⟩, Or.inr (S.hTopIdentity β₀).symm⟩
        rw [inv_div] at h
        rwa [S.hTopIdentity]
    have hsuv := hInjectiveIdentityEqValuation β' V hRelativeInequalityAtOver
    have hLeAddLeftIdentity_6 := hd.top β' V isIntegralInProof_181
    have htwImpl : mapDomainEqDegree t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β') ^ 3 := (hC β' V hRelativeInequalityAtOver).symm
    have hg0 : V.valuation (M.gen E.X β') ≠ 0 := (V.valuation.ne_zero_iff).2 (hgen0 β')
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ logLeNatAbs (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.lengthInProof β / 2 ∧
        V.valuation (algebraMap Ω F c₀) ≤ V.valuation (matrixLog M P β') ^ k β' by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuv, hLeAddLeftIdentity_6, htwImpl, map_div₀, map_mul, map_pow, div_pow, mul_comm (E.l.sup V.valuation), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hg0)]
      have : V.valuation (algebraMap Ω F c₀) * V.valuation (G β') ≤
          V.valuation (G β') * V.valuation (matrixLog M P β') ^ k β' := by
        rw [mul_comm]; gcongr
      exact mul_le_mul_left (pow_le_pow_left' this 3) _
    by_cases h : β' ∈ P ∨ S.topInProof β' ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β').2.2 (elimNode β' h)
      have := hB.closed
      obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc1 : c₁ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₁.symm)
      refine ⟨c₁ ^ k β', pow_ne_zero _ hc1, ?_, ?_⟩
      · have hlg : logLeNatAbs (b.1 w₀) = 2 * logLeNatAbs (b.1 c₁) := by
          rw [← hc₁, map_pow]
          simp only [logLeNatAbs, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        have hPowEqMul_8 : logLeNatAbs (b.1 (c₁ ^ k β')) = k β' * logLeNatAbs (b.1 c₁) := by
          simp only [map_pow, logLeNatAbs, NNReal.coe_pow, Real.log_pow]
          ring
        obtain ⟨β₁, h1, hMapOneIdentity_2, hw1, hk1Impl⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.topInProof β₁) = algebraMap Ω F w₀ ∧ k β₁ = k β' := by
          rcases h with h | h
          · exact ⟨β', h, hov, hw, rfl⟩
          · refine ⟨S.topInProof β', h, ?_, by rw [S.hTopIdentity, mul_comm]; exact hw, hk.topInProof β'⟩
            rcases hov with e | e
            · exact Or.inr (by rw [S.hTopIdentity]; exact e)
            · exact Or.inl e
        have hl := hParTop β₁ w₀ hw1
        calc logLeNatAbs (b.1 (c₁ ^ k β')) = (k β₁ : ℝ) * M.lengthInProof β₁ / 2 := by rw [hPowEqMul_8, hl, hlg, hk1Impl]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun β => (k β : ℝ) * M.lengthInProof  β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1;        positivity)
            (Finset.mem_filter.2 ⟨h1, hMapOneIdentity_2⟩)
      · have hp0 := hParDistinct_2 β' h
        have hle : V.valuation (M.par (S.topInProof β')) ≤ V.valuation (M.par β') := by
          have h2 := isIntegralInProof_181.2
          rw [(hxx β' h).1, (hxx β' h).2] at h2
          exact (comapIffValuation_5 _ hp0).2 h2
        have oneLeExpExp : V.valuation (algebraMap Ω F c₁) ≤ V.valuation (M.par β') := by
          rw [comapIffValuation_5 _ hp0]
          apply CountCondition.yMemW
          have : (algebraMap Ω F c₁ / M.par β') ^ 2 = M.par (S.topInProof β') / M.par β' := by
            rw [div_pow, ← map_pow, hc₁, ← hw, pow_two, mul_div_mul_left _ _ hp0]
          rw [this, ← comapIffValuation_5 _ hp0]
          exact hle
        rw [map_pow, map_pow, (hxx β' h).1]
        exact pow_le_pow_left' oneLeExpExp _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, logLeNatAbs, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · rw [hxx' β' h, map_one, map_one, one_pow]
  · intro q hq hq0Impl hqV
    refine (hCombIdentity ((n : ℤ) + 1) q (fun β => (k β : ℝ) * M.lengthInProof β) fun β hβ => ?_).trans
      (le_of_eq ((Finset.sum_congr rfl hsq).trans (Finset.mul_sum _ _ _).symm))
    have := hZImpl β hβ ((n : ℤ) + 1) (k β) q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) hq0Impl
      fun β' h => by
        have h' := hMaxIdentity_5 β hβ β' h
        have evalEvalInProof_15 := (hg1 β' (elimNode β' h')).1
        refine ⟨mul_ne_zero (hG.rangeEqTop.ne β') (inv_ne_zero (hgen0 β')), ?_, fun y hy => ?_, ?_⟩
        · rw [evalEvalInProof_15, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (hgen0 β'))]
          exact hPar_3 β' _ (hG.rangeEqTop.topInProof β')
        · rw [o.k.aevalEqAlgebraMap.unfoldVAdd Ω F y _ _ (hG.rangeEqTop.ne β') (inv_ne_zero (hgen0 β')), hValuationIdentityEqMul y β' hy, hValuationIdentityIdentity_15 y β' hy]
          ring
        · rw [hqV _ (hmem β' h'), hd.top β' _ (hRelativeInequalityAtEqBy β' h'), (hxx β' h').1, hkkImpl β β' h]
          congr 1
          rw [div_eq_mul_inv]
          ring
    simpa [μ₁] using this
  · intro q hq hq0Impl hqV
    refine (hCombIdentity (n : ℤ) q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    have := hZImpl β hβ (n : ℤ) 0 q G hq hq0Impl fun β' h =>
      have h' := hMaxIdentity_5 β hβ β' h
      ⟨hG.rangeEqTop.ne β', hG.rangeEqTop.topInProof β', fun y hy => hValuationIdentityEqMul y β' hy, by
        rw [hqV _ (hmem β' h'), hInjectiveIdentityEqValuation β' _ (hValuationSubringIdentity_5 β'), pow_zero, mul_one]⟩
    simpa [μ₁] using this
  · intro q hq hq0Impl hqV
    refine (hCombIdentity 3 q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with hTdef
    have hT0Impl : T ≠ 0 := by
      rw [hTdef]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := hZImpl β hβ 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq hq0Impl fun β' h => by
      have h' := hMaxIdentity_5 β hβ β' h
      have evalEvalInProof_15 := (hg1 β' (elimNode β' h')).1
      have hAlgebraMapNeMapNeZero_2 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 hT0Impl
      refine ⟨mul_ne_zero hAlgebraMapNeMapNeZero_2 (pow_ne_zero _ (inv_ne_zero (hgen0 β'))), ?_, fun y hy => ?_, ?_⟩
      · rw [evalEvalInProof_15, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero hAlgebraMapNeMapNeZero_2 (pow_ne_zero _ (inv_ne_zero (hgen0 β'))))]
        exact hPar_2 β'
      · have hm := o.k.aevalEqAlgebraMap.unfoldVAdd Ω F y
        have hi := inv_ne_zero (hgen0 β')
        rw [pow_succ, pow_two, hm _ _ hAlgebraMapNeMapNeZero_2 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, o.k.aevalEqAlgebraMap.ratFunc Ω F y T hT0Impl, hValuationIdentityIdentity_15 y β' hy]
        ring
      · set V := valuationSubringInProof_17 M β'
        have hTvImpl : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [hTdef]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β').2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β'.1 t) ▸ (((hR.2 β').1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β' h'), pow_zero, mul_one, map_mul, map_pow, map_inv₀, hTvImpl, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (hgen0 β')))]
        exact hC β' V (hValuationSubringIdentity_5 β')
    simpa [μ₁] using this

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
