import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical


namespace AlgebraMapFinrankCondition_2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

omit [IrreducibleSubmoduleCondition Ω F] in
theorem algebraMapDistinct_8 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem finrankNeZero_2 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) : finrank Ω⟮X.x⟯ F ≠ 0 := by
  have := (hC.sumMax Ω F X.x (algebraMapDistinct_8 X)).1
  exact (Module.finrank_pos).ne'

theorem algebraMapEqZero_24 (hC : CardInjectiveSupportMonomialPrimes) {t : Ω} (ht : t ≠ 0) : aMemB Ω ![(1 : F), algebraMap Ω F t] = 0 := by
  have hlowImpl : ∀ P : PlaceImpl Ω F, low ![(1 : F), algebraMap Ω F t] P = 0 := by
    intro P
    unfold low
    have e : {n | ∃ i, ![(1 : F), algebraMap Ω F t] i ≠ 0 ∧ P.valuationIdentity (![(1 : F), algebraMap Ω F t] i) = n} =
        {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · simpa using P.valuationIdentityIffExp hC.unfoldVAdd
        · simpa using hC.ratFunc Ω F P t ht
      · rintro rfl
        exact ⟨0, by simp, by simpa using P.valuationIdentityIffExp hC.unfoldVAdd⟩
    rw [e, csInf_singleton]
  unfold aMemB EqnLocallyOpensToBaseData.wittVector_11
  simp only [hlowImpl, neg_zero]
  ext P
  split_ifs <;> rfl

theorem maxIdentity_21 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : logLeNatAbs (x ⊔ y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, min_eq_right (negLeNegIffLogLeLogLe hx h)]
  · rw [sup_eq_left.mpr h, min_eq_left (negLeNegIffLogLeLogLe hy h)]

theorem univGt_10 {t : Ω} (aevalEqZero : BothOffVData L t) {ι : Type} [Fintype ι] (a : ι → Ω) :
    SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (Finset.univ.sup fun i => b.1 (a i))) := by
  have key : ∀ A : Finset Ω, 0 ∉ A → SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (A.sup b.1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, bot_eq_zero', valueEqZero_57]
      exact oneNeZeroMap
    | insert x A hx ih =>
      intro h0
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self x A)
      have hA0Impl : 0 ∉ A := fun e => h0 (Finset.mem_insert_of_mem e)
      have hpx := (aevalEqZero.product x hx0).1
      rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simpa using hpx
      have e : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs ((insert x A).sup b.1)) =
          fun b => min (logLeNatAbs (b.1 x)) (logLeNatAbs (A.sup b.1)) := by
        funext b
        rw [Finset.sup_insert]
        have h1 : 0 < b.1 x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0)
        have hy0 : y ≠ 0 := fun e => hA0Impl (e ▸ hy)
        have h2 : 0 < A.sup b.1 :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0)) (Finset.le_sup hy)
        exact maxIdentity_21 h1 h2
      rw [e]
      exact aevalEqZero.map₂ (fun u v => min u v) _ _ (by simp) hpx (ih hA0Impl)
  have e : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (Finset.univ.sup fun i => b.1 (a i))) =
      fun b => logLeNatAbs (((Finset.univ.image a).filter (· ≠ 0)).sup b.1) := by
    funext b
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact Finset.le_sup (f := b.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩)
    · apply Finset.sup_le
      intro y hy
      obtain ⟨hy1, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)
  rw [e]
  exact key _ (by simp)

omit [IrreducibleSubmoduleCondition Ω F] in
theorem sSupLeMul (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (c : Ω) {q : F} {a : ℝ≥0}
    (hq : sSupInProof X n b q ≤ a) : sSupInProof X n b (c • q) ≤ b c * a := by
  unfold sSupInProof at hq ⊢
  have key : ∀ w z, ContinuousOnPtsCondition b w z → w ((c • q) / X.D z ^ n) = b c * w (q / X.D z ^ n) := by
    intro w z hw
    rw [smul_div_assoc, hw.mulIdentity_192]
  by_cases hbdImpl : BddAbove {s | ∃ w z, ContinuousOnPtsCondition b w z ∧ s = w (q / X.D z ^ n)}
  · apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    rw [key w z hw]
    exact mul_le_mul_of_nonneg_left ((le_csSup hbdImpl ⟨w, z, hw, rfl⟩).trans hq) zero_le
  · by_cases hc : b c = 0
    · apply csSup_le'
      rintro s ⟨w, z, hw, rfl⟩
      simp [key w z hw, hc]
    · have hnb : ¬BddAbove {s | ∃ w z, ContinuousOnPtsCondition b w z ∧ s = w ((c • q) / X.D z ^ n)} := by
        rintro ⟨M, hM⟩
        apply hbdImpl
        refine ⟨M / b c, ?_⟩
        rintro s ⟨w, z, hw, rfl⟩
        rw [le_div_iff₀ (pos_iff_ne_zero.mpr hc), mul_comm, ← key w z hw]
        exact hM ⟨w, z, hw, rfl⟩
      rw [csSup_of_not_bddAbove hnb, csSup_empty]
      exact bot_le

theorem aevalIff_56 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (P : PlaceImpl Ω F) {q : F} (hq : q ∈ X.R 3 0) :
    P.oneLeFinrank 0 (q / X.D P.aevalIff_4 ^ 3) := by
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hw := X.valueNeZero_19 hC.ratFunc hC.frameCondition hC.derivationCondition P hz
  have hK := hC.ratFunc_9 Ω F X P P.aevalIff_4 hz
  by_cases hq0Impl : q = 0
  · left
    simp [hq0Impl]
  right
  rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd hq0Impl (pow_ne_zero 3 hw), P.orderIdentity_3 hC.unfoldVAdd hw]
  have h := (hC.placeCondition Ω F (3 • X.K + 0) q).mp hq P
  rw [P.valuationIdentityIff hq0Impl] at h
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hK] at h
  push_cast
  linarith

theorem unfoldPlaceEq (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) (z : F) {f : F} (hf : P.oneLeFinrank 0 f) :
    P.aevalEqZero_4 z 0 f = P.val f := by
  unfold PlaceImpl.aevalEqZero_4
  rcases eq_or_ne f 0 with rfl | rEqZero
  · simp [PlaceImpl.valuationEqWithZero, PlaceImpl.polynomialMvPolynomial_17]
  have ho : 0 ≤ P.valuationIdentity f := (P.valuationIdentityIff rEqZero).mp hf
  rcases ho.lt_or_eq with h | h
  · simp only [h, ↓reduceIte]
    exact (P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
      (Or.inr (by rw [map_zero, sub_zero]; omega))).symm
  · simp only [show ¬(0 < P.valuationIdentity f) by omega, ↓reduceIte, show (0 - P.valuationIdentity f).toNat = 0 by omega]
    simp [PlaceImpl.polynomialMvPolynomial_17, ← h]

theorem algebraMapEqSum (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.oneLeFinrank 0 (f i)) : P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
      (h a (Finset.mem_insert_self a s))
      (P.sumMembership hC.addValuationWithTop s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem valuationNeZero (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) {f : F} (hf : f ≠ 0) (h0 : P.valuationIdentity f = 0) :
    P.val f ≠ 0 := by
  intro hvImpl
  have h := P.algebraMapInProof_8 hC.ratFunc_2 (Or.inr h0.ge)
  rw [hvImpl, map_zero, sub_zero] at h
  rcases h with h | h
  · exact hf h
  · omega

theorem iffAlgebraMapUnfoldVAdd (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) {f : F} (h : 0 < P.valuationIdentity f) : P.val f = 0 :=
  P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr (by rw [map_zero, sub_zero]; omega))

theorem affineHeightBound_14 (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) {t : Ω} (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) {ρ r : ℕ}
    (E : Ext Ω F ρ r) (hc : ValuationSubringValuationIdentity L t E.X E.l E.k) (P : PlaceImpl Ω F) :
    (E.k : ℝ) ≤ affineHeightImpl L (fun q : E.l => q.1) t P := by
  have hC := k.aevalEqAlgebraMap
  have aevalEqZero := k.meanInProof ht
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
  have hw := E.X.valueNeZero_19 hC.ratFunc hC.frameCondition hC.derivationCondition P hz
  set w := E.X.D P.aevalIff_4 with algebraMapInProof_188
  obtain ⟨b₀⟩ := k.algebraMapIff_4 ht
  have hR : ∀ q ∈ E.l, q ∈ E.X.R 3 0 := fun q hq => ((hc b₀).1 q hq).1
  have hgeImpl : ∀ q ∈ E.X.R 3 0, P.oneLeFinrank 0 (q / w ^ 3) := fun q hq => aevalIff_56 hC E.X P hq
  have hordImpl : ∀ q : F, q ≠ 0 → P.valuationIdentity (q / w ^ 3) = P.valuationIdentity q - 3 * P.valuationIdentity w := by
    intro q hq
    rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd hq (pow_ne_zero 3 hw), P.orderIdentity_3 hC.unfoldVAdd hw]
    push_cast
    ring
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  obtain ⟨h, hh⟩ := k.height L Ω F t ht hg C P
  have listHeightLog : 0 ≤ h := (k.sign L Ω F t ht hg C).2 P h hh
  obtain ⟨μ, hμ, hμs, rfl⟩ := hh
  rw [hCX] at hμ
  have hμ0 : ∀ b, μ b ≠ 0 := by
    intro b h0
    obtain ⟨s₀, -, -, hu⟩ := (hμ b).unit
    rw [h0] at hu
    simp at hu
  have hpos : ∀ b : FieldPointAbsoluteValueStrictData L t, 0 < max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 := fun b =>
    mul_pos (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
      (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hμ0 b))) _)
  have S1 : ∀ b : FieldPointAbsoluteValueStrictData L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      Finset.univ.sup fun q : E.l => b.1 (P.val (q.1 / w ^ 3)) := by
    intro b
    obtain ⟨s₀, hs₀, hn, hu⟩ := (hμ b).unit
    have hcf : LieDerivativeTraces.prodGt E.X 3 P.aevalIff_4 P 0 s₀ = P.val (s₀ / w ^ 3) := by
      unfold LieDerivativeTraces.prodGt
      rw [zpow_ofNat]
      exact unfoldPlaceEq hC P _ (hgeImpl s₀ hs₀)
    have hvalImpl : b.1 (P.val (s₀ / w ^ 3)) = (μ b)⁻¹ ^ 3 := by
      rw [← hcf, inv_pow]
      exact eq_inv_of_mul_eq_one_left hu
    set c : Ω := if 1 < b.1 t then t ^ E.k else 1 with submoduleInProof_696
    have hbc : b.1 c = max 1 (b.1 t) ^ E.k := by
      rw [submoduleInProof_696]
      split_ifs with h1
      · rw [map_pow, max_eq_right h1.le]
      · rw [map_one, max_eq_left (not_lt.mp h1), one_pow]
    have hcs : c • s₀ ∈ E.X.R 3 0 := Submodule.smul_mem _ c hs₀
    have hcnImpl : sSupInProof E.X 3 b.1 (c • s₀) ≤ max 1 (b.1 t) ^ E.k := by
      have h' := sSupLeMul E.X 3 b.1 c hn
      rwa [mul_one, hbc] at h'
    obtain ⟨isAdicCompleteIdeal, hcqImpl, hsum⟩ := (hc b).2 (c • s₀) hcs hcnImpl
    have e1 : P.val ((c • s₀) / w ^ 3) = c * P.val (s₀ / w ^ 3) := by
      rw [smul_div_assoc, Algebra.smul_def, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
        (P.algebraMapInProof_4 hC.ratFunc c) (hgeImpl s₀ hs₀), P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
    have e2 : P.val ((c • s₀) / w ^ 3) = ∑ q ∈ E.l, isAdicCompleteIdeal q * P.val (q / w ^ 3) := by
      have htermImpl : ∀ q ∈ E.l, P.oneLeFinrank 0 (isAdicCompleteIdeal q • q / w ^ 3) := by
        intro q hq
        rw [smul_div_assoc, Algebra.smul_def]
        simpa using P.algebraMapInProof_3 hC.unfoldVAdd (P.algebraMapInProof_4 hC.ratFunc (isAdicCompleteIdeal q)) (hgeImpl q (hR q hq))
      rw [hsum, Finset.sum_div, algebraMapEqSum hC P _ _ htermImpl]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [smul_div_assoc, Algebra.smul_def, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
        (P.algebraMapInProof_4 hC.ratFunc _) (hgeImpl q (hR q hq)), P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
    calc max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 = b.1 (P.val ((c • s₀) / w ^ 3)) := by
          rw [e1, map_mul, hbc, hvalImpl]
      _ ≤ _ := by
          rw [e2]
          apply Valuation.map_sum_le
          intro q hq
          rw [map_mul]
          calc b.1 (isAdicCompleteIdeal q) * b.1 (P.val (q / w ^ 3)) ≤ 1 * b.1 (P.val (q / w ^ 3)) :=
                mul_le_mul_of_nonneg_right (hcqImpl q) zero_le
            _ = b.1 (P.val (q / w ^ 3)) := one_mul _
            _ ≤ _ := Finset.le_sup (f := fun q : E.l => b.1 (P.val (q.1 / w ^ 3)))
                (Finset.mem_univ ⟨q, hq⟩)
  have hlowImpl : low (fun q : E.l => q.1) P = 3 * P.valuationIdentity w := by
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp (lt_of_lt_of_le (hpos b₀) (S1 b₀))
    have hvImpl : P.val (q.1 / w ^ 3) ≠ 0 := fun e => by simp [e] at hq
    have hDetDistinct : P.val (0 : F) = 0 := by simpa using P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0
    have hq0Impl : q.1 ≠ 0 := fun e => hvImpl (by rw [e, zero_div, hDetDistinct])
    have hq1Impl : P.valuationIdentity q.1 = 3 * P.valuationIdentity w := by
      have h0 : 0 ≤ P.valuationIdentity (q.1 / w ^ 3) :=
        (P.valuationIdentityIff (div_ne_zero hq0Impl (pow_ne_zero 3 hw))).mp (hgeImpl q.1 (hR q.1 q.2))
      have h1 : ¬0 < P.valuationIdentity (q.1 / w ^ 3) := fun h1 => hvImpl (iffAlgebraMapUnfoldVAdd hC P h1)
      have := hordImpl q.1 hq0Impl
      omega
    unfold low
    refine IsLeast.csInf_eq ⟨⟨q, hq0Impl, hq1Impl⟩, ?_⟩
    rintro n ⟨i, hi, rfl⟩
    dsimp only at hi ⊢
    have h0 : 0 ≤ P.valuationIdentity (i.1 / w ^ 3) :=
      (P.valuationIdentityIff (div_ne_zero hi (pow_ne_zero 3 hw))).mp (hgeImpl i.1 (hR i.1 i.2))
    have := hordImpl i.1 hi
    omega
  set v := P.aevalIff_4 ^ low (fun q : E.l => q.1) P / w ^ 3 with gramSchmidtNormedInProof_2
  have hv0Impl : v ≠ 0 := div_ne_zero (zpow_ne_zero _ hz0Impl) (pow_ne_zero 3 hw)
  have hValuationIdentityIdentity_14 : P.valuationIdentity v = 0 := by
    rw [gramSchmidtNormedInProof_2, P.valuationIdentityIdentity_2 hC.unfoldVAdd (zpow_ne_zero _ hz0Impl) (pow_ne_zero 3 hw), P.valuationIdentityIdentity hC.unfoldVAdd hz0Impl,
      P.orderIdentity_3 hC.unfoldVAdd hw, hz, hlowImpl]
    push_cast
    ring
  have hValueIdentity_8 : P.val v ≠ 0 := valuationNeZero hC P hv0Impl hValuationIdentityIdentity_14
  have S2Impl : ∀ b : FieldPointAbsoluteValueStrictData L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      detLog (fun q : E.l => q.1) P b.1 * b.1 (P.val v) := by
    intro b
    refine (S1 b).trans (Finset.sup_le fun q _ => ?_)
    have hq2Impl : P.oneLeFinrank 0 (q.1 / P.aevalIff_4 ^ low (fun q : E.l => q.1) P) := by
      by_cases hq0Impl : q.1 = 0
      · left
        simp [hq0Impl]
      right
      have h0 : 0 ≤ P.valuationIdentity (q.1 / w ^ 3) :=
        (P.valuationIdentityIff (div_ne_zero hq0Impl (pow_ne_zero 3 hw))).mp (hgeImpl q.1 (hR q.1 q.2))
      rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd hq0Impl (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity hC.unfoldVAdd hz0Impl, hz, hlowImpl]
      have := hordImpl q.1 hq0Impl
      omega
    have e : q.1 / w ^ 3 = q.1 / P.aevalIff_4 ^ low (fun q : E.l => q.1) P * v := by
      rw [gramSchmidtNormedInProof_2]
      field_simp
    rw [e, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hq2Impl (Or.inr hValuationIdentityIdentity_14.ge), map_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun i : E.l => b.1 (P.val (i.1 / P.aevalIff_4 ^ low (fun q : E.l => q.1) P)))
        (Finset.mem_univ q)) zero_le
  have NumberFieldIndepConditionCondition : ∀ b : FieldPointAbsoluteValueStrictData L t, logLeNatAbs (detLog (fun q : E.l => q.1) P b.1) + logLeNatAbs (b.1 (P.val v)) ≤
      E.k * logLeNatAbs (max 1 (b.1 t)) - 3 * logLeNatAbs (μ b) := by
    intro b
    have h1 := negLeNegIffLogLeLogLe (hpos b) (S2Impl b)
    have hNeInProof : detLog (fun q : E.l => q.1) P b.1 * b.1 (P.val v) ≠ 0 := (lt_of_lt_of_le (hpos b) (S2Impl b)).ne'
    rw [mulBoundInProof_5 (left_ne_zero_of_mul hNeInProof) (right_ne_zero_of_mul hNeInProof),
      mulBoundInProof_5 (pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
        (pow_ne_zero _ (inv_ne_zero (hμ0 b))), subEqCard_2, subEqCard_2, logInvEq] at h1
    push_cast at h1
    linarith
  have hA : SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog (fun q : E.l => q.1) P b.1)) := univGt_10 aevalEqZero _
  obtain ⟨hB, hMatrixBound_2⟩ := aevalEqZero.product _ hValueIdentity_8
  obtain ⟨hT, hTm, -⟩ := prodEqZero.redInProof_3 L Ω t ht
  have hT' : SubmoduleColIdentityCondition ((E.k : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) :=
    aevalEqZero.map₂ (fun x _ => (E.k : ℝ) * x) _ _ (by simp) hT hT
  have hμ' : SubmoduleColIdentityCondition ((3 : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (μ b)) :=
    aevalEqZero.map₂ (fun x _ => (3 : ℝ) * x) _ _ (by simp) hμs hμs
  have hφ := aevalEqZero.map₂ (· + ·) _ _ (by simp) hA hB
  have hψ := aevalEqZero.map₂ (· - ·) _ _ (by simp) hT' hμ'
  have hmono := aevalEqZero.vInProof.mono aevalEqZero.both hφ hψ fun b => by
    simpa [Pi.smul_apply, smul_eq_mul] using NumberFieldIndepConditionCondition b
  have e1 := aevalEqZero.vInProof.add _ _ hA hB
  have e2 := aevalEqZero.vInProof.intermediateFieldGt aevalEqZero.both hT' hμ'
  have e3Impl := aevalEqZero.vInProof.smul (E.k : ℝ) _ hT
  have e4 := aevalEqZero.vInProof.smul (3 : ℝ) _ hμs
  simp only [Pi.add_def, Pi.sub_def] at e1 e2
  rw [e1, e2, e3Impl, e4, hTm, hMatrixBound_2] at hmono
  unfold affineHeightImpl
  nlinarith

end AlgebraMapFinrankCondition_2

open AlgebraMapFinrankCondition_2 in
theorem unfoldNeZero : PrimeConditionCondition_15 := by
  intro k prodEqZero hH
  unfold AlgebraMapFinrankCondition_2 AlgebraMapCondition_21 GenusExtCondition
  intro L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE K _ _ _ _ hx B hB
  obtain ⟨⟨hAlgebraMapNeZero, hl⟩, -⟩ := hH L Ω F t ht hg ρ r E η ξ hE
  have ht0Impl : t ≠ 0 := fun h => ht.trans.ne_zero (h ▸ rfl)
  have hclImpl : idealInclusion (algebraMap F K ∘ ![(1 : F), algebraMap Ω F t]) = ringHomBound K t := by
    unfold ringHomBound
    congr 1
    ext i
    fin_cases i <;> simp [IsScalarTower.algebraMap_apply Ω F K]
  have hSLeUniv := (hB.aevalEqAlgebraMap F E.X.x rfl (Fin 2) ![(1 : F), algebraMap Ω F t]
    (fun h => one_ne_zero (congrFun h 0))).fibre
  rw [hclImpl, algebraMapEqZero_24 k.aevalEqAlgebraMap ht0Impl, EqnLocallyOpensToBaseData.asIdealEqP] at hSLeUniv
  have hff : B (ringHomBound K t) (ringHomBound K t) = 0 := by
    have h0 : (finrank Ω⟮E.X.x⟯ F : ℝ) ≠ 0 := by exact_mod_cast finrankNeZero_2 k.aevalEqAlgebraMap E.X
    simpa [h0] using hSLeUniv
  have hon := hB.aevalEqAlgebraMap F E.X.x rfl E.l (fun q : E.l => q.1) hAlgebraMapNeZero
  have hlinImpl : ∀ D, B (algebraMapInProof t K E) D = (1 / 3 : ℝ) * (B (idealInclusion (algebraMap F K ∘ fun q : E.l => q.1)) D -
      (E.k : ℝ) * B (ringHomBound K t) D) := by
    intro D
    simp only [algebraMapInProof, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def]
    push_cast
    ring
  refine ⟨fun D hD => ?_, hff, ?_⟩
  · have h := hon.hMulLeIdealInclusion (E.k : ℝ) (affineHeightBound_14 k prodEqZero ht hg E hE.can) D hD
    rw [hlinImpl]
    linarith
  · rw [hB.symm, hlinImpl, hB.symm (ringHomBound K t) (ringHomBound K t), hff, hB.symm]
    have h := hon.fibre
    rw [hl, EqnLocallyOpensToBaseData.minpolyLeNatDegree, k.aevalEqAlgebraMap.ratFunc_7 Ω F E.X] at h
    push_cast at h
    linear_combination (1 / 3 : ℝ) * h

end Arithmetic.Parshin.CanonicalClassInequality
