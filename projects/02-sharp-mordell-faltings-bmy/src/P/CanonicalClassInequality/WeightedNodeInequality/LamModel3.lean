import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace CountCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem valuationLeM_2 (V : ValuationSubring F) (s : Set (submoduleAddSubmonoid F ρ)) (m : V.ValueGroup)
    (hs : ∀ g ∈ s, V.valuation g.2 ≤ m) : ∀ g ∈ Submodule.span V s, V.valuation g.2 ≤ m := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Prod.snd_add]
    exact (V.valuation.map_add x.2 y.2).trans (max_le hx hy)
  | smul a x _ hx =>
    have : (a • x).2 = (a : F) * x.2 := rfl
    rw [this, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem maxIdentity_10 {X : Frame Ω F} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {P : Finset S.endInProof} {τ : Ω}
    {lam : S.endInProof → Fin ρ → F} {G : S.endInProof → F} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hd : LamInsertRangeParData X M P τ lam G d)
    (β : S.endInProof) (V : ValuationSubring F) (hV : ∀ a ∈ M.idealMvPowerSeries β, a ∈ V) :
    mvPolynomialPolynomial_3 d V = max (V.valuation (G β * (matrixLog M P β / M.gen X β)))
      (V.valuation (G β * (matrixLog M P (S.topInProof β) / M.gen X (S.topInProof β)))) := by
  have hspanImpl := hd.span β V hV
  have hgen : ∀ g ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {inrLeValuation X M P lam β, inrLeValuation X M P lam (S.topInProof β)}), V.valuation g.2 ≤
        max (V.valuation (G β * (matrixLog M P β / M.gen X β)))
          (V.valuation (G β * (matrixLog M P (S.topInProof β) / M.gen X (S.topInProof β)))) := by
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with ⟨j, rfl⟩ | hg
    · simp
    · rcases hg with rfl | hg
      · exact le_of_eq_of_le (by simp [inrLeValuation]) (le_max_left _ _)
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        exact le_of_eq_of_le (by simp [inrLeValuation]) (le_max_right _ _)
  have hsg : ∀ g ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V, V.valuation g.2 ≤ mvPolynomialPolynomial_3 d V := by
    refine valuationLeM_2 V _ _ fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (show g ∈ d.image ExplicitConstantsFormCarrier.g from hg)
    exact Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.g.2) hi
  rw [hspanImpl] at hsg
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have : i.g ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := Submodule.subset_span (by simp [valuationLtIsAlgebraic]; exact ⟨i, hi, rfl⟩)
    rw [hspanImpl] at this
    exact valuationLeM_2 V _ _ hgen _ this
  · apply max_le
    · have := hsg (G β • inrLeValuation X M P lam β) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [inrLeValuation] using this
    · have := hsg (G β • inrLeValuation X M P lam (S.topInProof β)) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [inrLeValuation] using this

theorem yMemW (V : ValuationSubring F) {a : F} (h : a ^ 2 ∈ V) : a ∈ V := by
  rcases V.mem_or_inv_mem a with ha | ha
  · exact ha
  · by_cases h0 : a = 0
    · simp [h0]
    · have : a = a ^ 2 * a⁻¹ := by field_simp
      rw [this]
      exact mul_mem h ha

end CountCondition

theorem lamModel : CountConditionCondition_2 := by
  intro k prodEqZero hcan hz L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd
  have hpre := hP.model.pre
  have hR := prodEqZero.rings L Ω F t hB E.X b S M hpre
  have hZImpl := hz L Ω F t hB E.X b S M hpre P hP.sub
  have hC := hcan L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have hcoImpl := k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := k.model.parInProof L Ω F t hB E.X b S M hpre
  have honeImpl := prodEqZero.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, hIntermediateFieldNonneg, -⟩, -⟩ := prodEqZero.integerInProof_3 L Ω F t hB E.X b S M hpre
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
  have hTopMembership : ∀ β, β ∈ P ∨ S.topInProof β ∈ P →
      mvPolynomialPolynomial_3 d (valuationSubringInProof_17 M β) = (valuationSubringInProof_17 M β).valuation (G β * (M.par β / M.gen E.X β)) := by
    intro β h
    rw [CountCondition.maxIdentity_10 hd β _ (hValuationSubringIdentity_5 β), (hxx β h).1, (hxx β h).2, (hg1 β (elimNode β h)).1]
    refine max_eq_left ?_
    simp only [map_mul, map_div₀, Valuation.map_neg]
    exact mul_le_mul_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left (hparImpl β h) _) _
  have hmem : ∀ β, β ∈ P ∨ S.topInProof β ∈ P → valuationSubringInProof_17 M β ∈ (P ∪ P.image S.topInProof).image (valuationSubringInProof_17 M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.topInProof β, h, S.hTopIdentity β⟩)
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, M.lengthInProof β / 2, (P ∪ P.image S.topInProof).image (valuationSubringInProof_17 M), ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V hOneIdentity_21
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.idealMvPowerSeries β₀, a ∈ V := fun a ha =>
      (hOneIdentity_21 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have hsuImpl := hd.size β₀ V hO
    have htwImpl : mapDomainEqDegree t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3 := (hC β₀ V hO).symm
    have hsg := CountCondition.maxIdentity_10 hd β₀ V hO
    have hg0 : V.valuation (M.gen E.X β₀) ≠ 0 := (V.valuation.ne_zero_iff).2 (hgen0 β₀)
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ logLeNatAbs (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, M.lengthInProof β / 2 ∧
        V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀) ≤ mvPolynomialPolynomial_3 d V * V.valuation (M.gen E.X β₀) by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuImpl, htwImpl]
      calc (V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀)) ^ 3 * E.l.sup V.valuation
          ≤ (mvPolynomialPolynomial_3 d V * V.valuation (M.gen E.X β₀)) ^ 3 * E.l.sup V.valuation :=
            mul_le_mul_left (pow_le_pow_left' hle 3) _
        _ = mvPolynomialPolynomial_3 d V ^ 3 * (E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3) := by
            rw [mul_pow, mul_assoc, mul_comm (V.valuation (M.gen E.X β₀) ^ 3)]
    have htermImpl : ∀ a : F, V.valuation (G β₀ * (a / M.gen E.X β₀)) * V.valuation (M.gen E.X β₀) =
        V.valuation a * V.valuation (G β₀) := by
      intro a
      rw [map_mul, map_div₀, div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
      exact mul_comm _ _
    by_cases h : β₀ ∈ P ∨ S.topInProof β₀ ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β₀).2.2 (elimNode β₀ h)
      have := hB.closed
      obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc0 : c₀ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₀.symm)
      refine ⟨c₀, hc0, ?_, ?_⟩
      · obtain ⟨β₁, h1, hov, hw1⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.topInProof β₁) = algebraMap Ω F w₀ := by
          rcases h with h | h
          · exact ⟨β₀, h, Or.inl rfl, hw⟩
          · exact ⟨S.topInProof β₀, h, Or.inr (S.hTopIdentity β₀).symm, by rw [S.hTopIdentity, mul_comm]; exact hw⟩
        have hl := hParTop β₁ w₀ hw1
        have hlg : logLeNatAbs (b.1 w₀) = 2 * logLeNatAbs (b.1 c₀) := by
          rw [← hc₀, map_pow]
          simp only [logLeNatAbs, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        calc logLeNatAbs (b.1 c₀) = M.lengthInProof β₁ / 2 := by rw [hl, hlg]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun       β => M.lengthInProof β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity)
            (Finset.mem_filter.2 ⟨h1, hov⟩)
      · have hp0 : M.par β₀ ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have hConstantCoeffEqZero_3 : M.par (S.topInProof β₀) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have evalEvalInProof_15 := (hg1 β₀ (elimNode β₀ h)).1
        rw [hsg, (hxx β₀ h).1, (hxx β₀ h).2, evalEvalInProof_15]
        have hneg : V.valuation (G β₀ * (M.par (S.topInProof β₀) / -M.gen E.X β₀)) =
            V.valuation (G β₀ * (M.par (S.topInProof β₀) / M.gen E.X β₀)) := by
          rw [div_neg, mul_neg, Valuation.map_neg]
        rw [hneg]
        have oneLeExpExp : ∀ p p' : F, p ≠ 0 → p * p' = algebraMap Ω F w₀ → V.valuation p' ≤ V.valuation p →
            V.valuation (algebraMap Ω F c₀) ≤ V.valuation p := by
          intro p p' hp hpp hle
          rw [comapIffValuation_5 _ hp]
          apply CountCondition.yMemW
          have : (algebraMap Ω F c₀ / p) ^ 2 = p' / p := by
            rw [div_pow, ← map_pow, hc₀, ← hpp, pow_two, mul_div_mul_left _ _ hp]
          rw [this, ← comapIffValuation_5 _ hp]
          exact hle
        rcases le_total (V.valuation (M.par (S.topInProof β₀))) (V.valuation (M.par β₀)) with hle | hle
        · calc _ ≤ V.valuation (M.par β₀) * V.valuation (G β₀) := mul_le_mul_left (oneLeExpExp _ _ hp0 hw hle) _
            _ = _ := (htermImpl _).symm
            _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
        · calc _ ≤ V.valuation (M.par (S.topInProof β₀)) * V.valuation (G β₀) :=
                mul_le_mul_left (oneLeExpExp _ _ hConstantCoeffEqZero_3 (by rw [mul_comm]; exact hw) hle) _
            _ = _ := (htermImpl _).symm
            _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, logLeNatAbs, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · have := htermImpl (matrixLog M P β₀)
        rw [hxx' β₀ h, map_one, one_mul] at this
        rw [map_one, map_one, one_mul, ← this, hsg, hxx' β₀ h]
        exact mul_le_mul_left (le_max_left (V.valuation (G β₀ * (1 / M.gen E.X β₀))) _) _
  · intro q hq hq0Impl hqV
    have := hZImpl ((n : ℤ) + 1) 1 q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) hq0Impl fun β h => by
      have evalEvalInProof_15 := (hg1 β (elimNode β h)).1
      refine ⟨mul_ne_zero (hG.rangeEqTop.ne β) (inv_ne_zero (hgen0 β)), ?_, fun y hy => ?_, ?_⟩
      · rw [evalEvalInProof_15, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (hgen0 β))]
        exact hPar_3 β _ (hG.rangeEqTop.topInProof β)
      · rw [k.aevalEqAlgebraMap.unfoldVAdd Ω F y _ _ (hG.rangeEqTop.ne β) (inv_ne_zero (hgen0 β)), hValuationIdentityEqMul y β hy, hValuationIdentityIdentity_15 y β hy]
        ring
      · rw [hqV _ (hmem β h), hTopMembership β h, pow_one, mul_assoc, div_eq_mul_inv, mul_comm (M.par β)]
    simpa using this
  · intro q hq hq0Impl hqV
    have := hZImpl (n : ℤ) 0 q G hq hq0Impl fun β h => ⟨hG.rangeEqTop.ne β, hG.rangeEqTop.topInProof β, fun y hy => hValuationIdentityEqMul y β hy, by
      rw [hqV _ (hmem β h), hd.size β _ (hValuationSubringIdentity_5 β), pow_zero, mul_one]⟩
    simpa using this
  · intro q hq hq0Impl hqV
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with hTdef
    have hT0Impl : T ≠ 0 := by
      rw [hTdef]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := hZImpl 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq hq0Impl fun β h => by
      have evalEvalInProof_15 := (hg1 β (elimNode β h)).1
      have hAlgebraMapNeMapNeZero_2 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 hT0Impl
      refine ⟨mul_ne_zero hAlgebraMapNeMapNeZero_2 (pow_ne_zero _ (inv_ne_zero (hgen0 β))), ?_, fun y hy => ?_, ?_⟩
      · rw [evalEvalInProof_15, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero hAlgebraMapNeMapNeZero_2 (pow_ne_zero _ (inv_ne_zero (hgen0 β))))]
        exact hPar_2 β
      · have hm := k.aevalEqAlgebraMap.unfoldVAdd Ω F y
        have hi := inv_ne_zero (hgen0 β)
        rw [pow_succ, pow_two, hm _ _ hAlgebraMapNeMapNeZero_2 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, k.aevalEqAlgebraMap.ratFunc Ω F y T hT0Impl, hValuationIdentityIdentity_15 y β hy]
        ring
      · set V := valuationSubringInProof_17 M β
        have hTvImpl : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [hTdef]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β).2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β.1 t) ▸ (((hR.2 β).1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β h), pow_zero, mul_one, map_mul, map_pow, map_inv₀, hTvImpl, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (hgen0 β)))]
        exact hC β V (hValuationSubringIdentity_5 β)
    simpa using this

end Arithmetic.Parshin.CanonicalClassInequality
