import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical

namespace FilterExpCondition_3

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem negLeNegLogLeLogLe {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : logLeNatAbs y ≤ logLeNatAbs x := by
  unfold logLeNatAbs
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem maxIdentity_21 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : logLeNatAbs (x ⊔ y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with hxy | hxy
  · rw [sup_eq_right.2 hxy, min_eq_right (negLeNegLogLeLogLe hx hxy)]
  · rw [sup_eq_left.2 hxy, min_eq_left (negLeNegLogLeLogLe hy hxy)]

theorem factorizationStrictBound (b : Valuation Ω ℝ≥0) {a : Ω} (ha : a ≠ 0) : 0 < b a :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha)

theorem univGt_10 (aevalEqZero : BothOffVData L t) (A : Finset Ω) (hA : ∀ a ∈ A, a ≠ 0) :
    SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (A.sup b.1) := by
  rcases A.eq_empty_or_nonempty with rfl | hNeInProof
  · have := (aevalEqZero.product 1 one_ne_zero).1
    simpa [logLeNatAbs] using this
  induction hNeInProof using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (aevalEqZero.product a (hA a (by simp))).1
  | cons a s ha hs ih =>
    have ih' := ih (fun x hx => hA x (by simp [hx]))
    have ha0 : a ≠ 0 := hA a (by simp)
    have e : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs ((Finset.cons a s ha).sup b.1)) =
        fun b => min (logLeNatAbs (b.1 a)) (logLeNatAbs (s.sup b.1)) := by
      funext b
      rw [Finset.sup_cons]
      obtain ⟨x, hx⟩ := hs
      exact maxIdentity_21 (factorizationStrictBound b.1 ha0)
        (lt_of_lt_of_le (factorizationStrictBound b.1 (hA x (by simp [hx]))) (Finset.le_sup (f := b.1) hx))
    rw [e]
    exact aevalEqZero.map₂ min _ _ (by simp) (aevalEqZero.product a ha0).1 ih'

theorem detLogEqUniv_2 {ι : Type} [Fintype ι] (s : ι → F) (P : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) :
    detLog s P b = ((Finset.univ.image fun i => P.val (s i / P.aevalIff_4 ^ low s P)).filter (· ≠ 0)).sup b := by
  unfold detLog
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h0 : P.val (s i / P.aevalIff_4 ^ low s P) = 0
    · simp [h0]
    · exact Finset.le_sup (f := b) (by simp [h0])
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.le_sup (f := fun i => b (P.val (s i / P.aevalIff_4 ^ low s P))) (Finset.mem_univ i)

theorem detLogGt_2 (aevalEqZero : BothOffVData L t) {ι : Type} [Fintype ι] (s : ι → F) (P : PlaceImpl Ω F) :
    SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s P b.1) := by
  have e : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s P b.1)) = fun b : FieldPointAbsoluteValueStrictData L t =>
      logLeNatAbs (((Finset.univ.image fun i => P.val (s i / P.aevalIff_4 ^ low s P)).filter (· ≠ 0)).sup b.1) :=
    funext fun b => by rw [detLogEqUniv_2]
  rw [e]
  exact univGt_10 aevalEqZero _ fun a ha => (Finset.mem_filter.1 ha).2


section Local

variable [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) {y : PlaceImpl Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}

include hC

theorem algebraMapHa_2 {a a' : F} (ha : y.oneLeFinrank 0 a) (ha' : y.oneLeFinrank 0 a') : y.oneLeFinrank 0 (a * a') := by
  simpa using y.algebraMapInProof_3 hC.unfoldVAdd ha ha'

theorem algebraMapSucc_3 {a : F} (ha : y.oneLeFinrank 0 a) (m : ℕ) : y.oneLeFinrank 0 (a ^ m) := by
  induction m with
  | zero => simpa using y.algebraMapInProof_4 hC.ratFunc 1
  | succ m ih => rw [pow_succ]; exact algebraMapHa_2 hC ih ha

theorem valuationEqUnder {a : F} (ha : y.oneLeFinrank 0 a) (m : ℕ) : y.val (a ^ m) = y.val a ^ m := by
  induction m with
  | zero => simpa using y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 1
  | succ m ih =>
    rw [pow_succ, y.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (algebraMapSucc_3 hC ha m) ha, ih, pow_succ]

theorem valuationIff_29 {u : F} (hu : u ≠ 0) (h : y.valuationIdentity u = 0) : y.val u ≠ 0 := by
  intro h0
  have := y.algebraMapInProof_8 hC.ratFunc_2 (show y.oneLeFinrank 0 u from (y.valuationIdentityIff hu).2 h.ge)
  rw [h0, map_zero, sub_zero, y.valuationIdentityIff hu, h] at this
  omega

theorem aevalIffNeValuationIdentity_2 {a : F} (ha : a ≠ 0) :
    a / y.aevalIff_4 ^ y.valuationIdentity a ≠ 0 ∧ y.valuationIdentity (a / y.aevalIff_4 ^ y.valuationIdentity a) = 0 ∧ y.oneLeFinrank 0 (a / y.aevalIff_4 ^ y.valuationIdentity a) := by
  have hπ := y.aevalIffNeZero hC.ratFunc_3
  have hNeInProof : a / y.aevalIff_4 ^ y.valuationIdentity a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hπ)
  have ho : y.valuationIdentity (a / y.aevalIff_4 ^ y.valuationIdentity a) = 0 := by
    rw [y.valuationIdentityIdentity_2 hC.unfoldVAdd ha (zpow_ne_zero _ hπ), y.valuationIdentityIdentity hC.unfoldVAdd hπ, y.evalIdentity_6 hC.ratFunc_3]
    ring
  exact ⟨hNeInProof, ho, (y.valuationIdentityIff hNeInProof).2 ho.ge⟩

variable (hV : ∀ f, f ∈ V ↔ y.oneLeFinrank 0 f ∧ b (y.val f) ≤ 1)

include hV

theorem lowEqValuationIdentity {ι : Type} [Fintype ι] (s : ι → F) (i₀ : ι) (h₀ : s i₀ ≠ 0) (hmax : ∀ i, s i / s i₀ ∈ V) :
    low s y = y.valuationIdentity (s i₀) ∧ detLog s y b = b (y.val (s i₀ / y.aevalIff_4 ^ y.valuationIdentity (s i₀))) := by
  have hlowImpl : low s y = y.valuationIdentity (s i₀) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨i₀, h₀, rfl⟩, ?_⟩
    rintro m ⟨i, hi, rfl⟩
    have h1 := ((hV _).1 (hmax i)).1
    rw [y.valuationIdentityIff (div_ne_zero hi h₀), y.valuationIdentityIdentity_2 hC.unfoldVAdd hi h₀] at h1
    linarith
  refine ⟨hlowImpl, ?_⟩
  have hu := (aevalIffNeValuationIdentity_2 (y := y) hC h₀).2.2
  unfold detLog
  rw [hlowImpl]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have e : s i / y.aevalIff_4 ^ y.valuationIdentity (s i₀) = s i / s i₀ * (s i₀ / y.aevalIff_4 ^ y.valuationIdentity (s i₀)) := by
      rw [div_mul_div_cancel₀ h₀]
    rw [e, y.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ((hV _).1 (hmax i)).1 hu, map_mul]
    exact mul_le_of_le_one_left' ((hV _).1 (hmax i)).2
  · exact Finset.le_sup (f := fun i => b (y.val (s i / y.aevalIff_4 ^ y.valuationIdentity (s i₀)))) (Finset.mem_univ i₀)

theorem aevalIffBound {a₁ a₂ a₃ : F} {c T : Ω} (m : ℕ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hT : T ≠ 0)
    (hordImpl : 3 * y.valuationIdentity a₃ = 3 * y.valuationIdentity a₁ + y.valuationIdentity a₂)
    (hle : (V.valuation (algebraMap Ω F c) * V.valuation a₁) ^ 3 * V.valuation a₂ ≤
      V.valuation a₃ ^ 3 * V.valuation (algebraMap Ω F T) ^ m) :
    b c ^ 3 * b (y.val (a₁ / y.aevalIff_4 ^ y.valuationIdentity a₁)) ^ 3 * b (y.val (a₂ / y.aevalIff_4 ^ y.valuationIdentity a₂)) ≤
      b (y.val (a₃ / y.aevalIff_4 ^ y.valuationIdentity a₃)) ^ 3 * b T ^ m := by
  have hπ := y.aevalIffNeZero hC.ratFunc_3
  obtain ⟨hu₁, -, hg₁⟩ := aevalIffNeValuationIdentity_2 (y := y) hC h₁
  obtain ⟨hu₂, -, hg₂⟩ := aevalIffNeValuationIdentity_2 (y := y) hC h₂
  obtain ⟨hu₃, -, hg₃⟩ := aevalIffNeValuationIdentity_2 (y := y) hC h₃
  set u₁ := a₁ / y.aevalIff_4 ^ y.valuationIdentity a₁
  set lamSubmodule := a₂ / y.aevalIff_4 ^ y.valuationIdentity a₂
  set u₃ := a₃ / y.aevalIff_4 ^ y.valuationIdentity a₃
  have eReal_10 : algebraMap Ω F T ≠ 0 := by simpa using hT
  have hden : a₃ ^ 3 * algebraMap Ω F T ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ eReal_10)
  have hR : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) ∈ V := by
    rw [← comapIffValuation_5 V hden]
    simpa [map_mul, map_pow, mul_pow] using hle
  obtain ⟨hR0Impl, hRb⟩ := (hV _).1 hR
  have hpowImpl : (y.aevalIff_4 ^ y.valuationIdentity a₁) ^ 3 * y.aevalIff_4 ^ y.valuationIdentity a₂ = (y.aevalIff_4 ^ y.valuationIdentity a₃) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hπ]
    congr 1
    push_cast
    linarith
  have e₁ : a₁ = u₁ * y.aevalIff_4 ^ y.valuationIdentity a₁ := by simp [u₁, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₂ : a₂ = lamSubmodule * y.aevalIff_4 ^ y.valuationIdentity a₂ := by simp [lamSubmodule, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₃ : a₃ = u₃ * y.aevalIff_4 ^ y.valuationIdentity a₃ := by simp [u₃, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have hidImpl : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) *
      (u₃ ^ 3 * algebraMap Ω F T ^ m) = algebraMap Ω F c ^ 3 * u₁ ^ 3 * lamSubmodule := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    rw [e₁, e₂, e₃]
    linear_combination (algebraMap Ω F c ^ 3 * u₁ ^ 3 * lamSubmodule * u₃ ^ 3 * algebraMap Ω F T ^ m) * hpowImpl
  have hvm : ∀ {f f' : F}, y.oneLeFinrank 0 f → y.oneLeFinrank 0 f' → y.val (f * f') = y.val f * y.val f' :=
    fun hf hf' => y.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hf hf'
  have hvc : ∀ z : Ω, y.val (algebraMap Ω F z) = z := y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
  have hgcImpl : ∀ z : Ω, y.oneLeFinrank 0 (algebraMap Ω F z) := fun z => y.algebraMapInProof_4 hC.ratFunc z
  have hvImpl := congrArg (fun f => b (y.val f)) hidImpl
  rw [hvm hR0Impl (algebraMapHa_2 hC (algebraMapSucc_3 hC hg₃ 3) (algebraMapSucc_3 hC (hgcImpl T) m)),
    hvm (algebraMapSucc_3 hC hg₃ 3) (algebraMapSucc_3 hC (hgcImpl T) m), valuationEqUnder hC hg₃, valuationEqUnder hC (hgcImpl T), hvc,
    hvm (algebraMapHa_2 hC (algebraMapSucc_3 hC (hgcImpl c) 3) (algebraMapSucc_3 hC hg₁ 3)) hg₂,
    hvm (algebraMapSucc_3 hC (hgcImpl c) 3) (algebraMapSucc_3 hC hg₁ 3), valuationEqUnder hC (hgcImpl c), valuationEqUnder hC hg₁, hvc] at hvImpl
  simp only [map_mul, map_pow] at hvImpl
  rw [← hvImpl]
  exact mul_le_of_le_one_left' hRb

end Local

theorem addBound_751 {c x₁ x₂ x₃ T : ℝ≥0} (m : ℕ) (hc : 0 < c) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (hT : 0 < T) (h : c ^ 3 * x₁ ^ 3 * x₂ ≤ x₃ ^ 3 * T ^ m) :
    logLeNatAbs x₃ - logLeNatAbs x₁ - logLeNatAbs x₂ / 3 + m * logLeNatAbs T / 3 ≤ logLeNatAbs c := by
  have hc' : (0 : ℝ) < c := hc
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have h₃' : (0 : ℝ) < x₃ := h₃
  have hT' : (0 : ℝ) < T := hT
  have hl := Real.log_le_log (by positivity) (show ((c ^ 3 * x₁ ^ 3 * x₂ : ℝ≥0) : ℝ) ≤ (x₃ ^ 3 * T ^ m : ℝ≥0) by
    exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) h₂'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold logLeNatAbs
  push_cast at hl
  linarith

theorem coeffDistinct {ι : Type} (V : ValuationSubring F) (A : Finset ι) (f : ι → F) (hNeInProof : ∃ i ∈ A, f i ≠ 0) :
    ∃ i ∈ A, f i ≠ 0 ∧ A.sup (fun j => V.valuation (f j)) = V.valuation (f i) ∧ ∀ j ∈ A, f j / f i ∈ V := by
  obtain ⟨i₁, hi₁, hf₁⟩ := hNeInProof
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => V.valuation (f j)) ⟨i₁, hi₁⟩
  have h0 : f i ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hf₁ this
  exact ⟨i, hi, h0, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => V.valuation (f j)) hi),
    fun j hj => (comapIffValuation_5 V h0).1 (hmax j hj)⟩

theorem supEqValuation [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) {y : PlaceImpl Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.oneLeFinrank 0 f ∧ b (y.val f) ≤ 1) {ι : Type} (A : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ A)
    (h0 : f i ≠ 0) (hdivImpl : ∀ j ∈ A, f j / f i ∈ V) :
    A.sup (fun j => y.R.valuation (f j)) = y.R.valuation (f i) :=
  le_antisymm (Finset.sup_le fun j hj => (comapIffValuation_5 y.R h0).2 ((hC.placeCondition_2 Ω F y _).2 ((hV _).1 (hdivImpl j hj)).1))
    (Finset.le_sup (f := fun j => y.R.valuation (f j)) hi)

end FilterExpCondition_3

open FilterExpCondition_3 in
theorem meanSubmodule : ArithmeticCondition_226 := by
  intro k prodEqZero aMemB L Ω F _ _ _ _ _ _ t h hg ρ r E η ξ hE n d hd y
  have hC := k.aevalEqAlgebraMap
  have aevalEqZero := k.meanInProof h
  obtain ⟨⟨hAlgebraMapNeZero, -⟩, submoduleInProof_281⟩ := aMemB L Ω F t h hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := submoduleInProof_281 n d hd
  obtain ⟨coefficientNormInProof, hT2Impl, -⟩ := prodEqZero.redInProof_3 L Ω t h
  let φs : FieldPointAbsoluteValueStrictData L t → ℝ := fun b => logLeNatAbs (detLog (fun i : d => i.1.s) y b.1)
  let detLog_5 : FieldPointAbsoluteValueStrictData L t → ℝ := fun b => logLeNatAbs (detLog (fun i : d => i.1.g.2) y b.1)
  let detLog_6 : FieldPointAbsoluteValueStrictData L t → ℝ := fun b => logLeNatAbs (detLog (fun q : E.l => q.1) y b.1)
  let maxInProof_114 : FieldPointAbsoluteValueStrictData L t → ℝ := fun b => logLeNatAbs (max 1 (b.1 t))
  have hs : SubmoduleColIdentityCondition φs := detLogGt_2 aevalEqZero _ y
  have hgs : SubmoduleColIdentityCondition detLog_5 := detLogGt_2 aevalEqZero _ y
  have hls : SubmoduleColIdentityCondition detLog_6 := detLogGt_2 aevalEqZero _ y
  have hTs : SubmoduleColIdentityCondition maxInProof_114 := coefficientNormInProof
  have hTm : eNNRealLeBall maxInProof_114 = -1 := hT2Impl
  have hAddIdentity_291 : ∀ {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ}, SubmoduleColIdentityCondition φ → SubmoduleColIdentityCondition ψ → SubmoduleColIdentityCondition (φ + ψ) :=
    fun hφ hψ => aevalEqZero.map₂ (· + ·) _ _ (by simp) hφ hψ
  have hLocs : ∀ (a : ℝ) {φ : FieldPointAbsoluteValueStrictData L t → ℝ}, SubmoduleColIdentityCondition φ → SubmoduleColIdentityCondition (a • φ) :=
    fun a φ hφ => aevalEqZero.map₂ (fun x _ => a * x) φ φ (by simp) hφ hφ
  have h1 := hLocs (-1) hs
  have h2 := hLocs (-(1 / 3)) hls
  have h3 := hLocs ((E.k : ℝ) / 3) hTs
  have h12 := hAddIdentity_291 hgs h1
  have hAddNeNegZero := hAddIdentity_291 h12 h2
  refine ⟨detLog_5 + (-1 : ℝ) • φs + (-(1 / 3) : ℝ) • detLog_6 + ((E.k : ℝ) / 3) • maxInProof_114, hAddIdentity_291 hAddNeNegZero h3, ?_, ?_⟩
  · have I := aevalEqZero.vInProof
    have mvPolynomialSubring : affineHeightImpl L (fun i : d => i.1.s) t y = -eNNRealLeBall φs := rfl
    have eg : affineHeightImpl L (fun i : d => i.1.g.2) t y = -eNNRealLeBall detLog_5 := rfl
    have el : affineHeightImpl L (fun q : E.l => q.1) t y = -eNNRealLeBall detLog_6 := rfl
    rw [I.add _ _ hAddNeNegZero h3, I.add _ _ h12 h2, I.add _ _ hgs h1, I.smul _ _ hs, I.smul _ _ hls, I.smul _ _ hTs, hTm,
      mvPolynomialSubring, eg, el]
    ring
  · intro b μ hμ
    obtain ⟨𝒜, h𝒜⟩ := prodEqZero.atlas L Ω F t h E.X ∅
    obtain ⟨hVc, hVh, -⟩ := (prodEqZero.rings L Ω F t h E.X b (𝒜.S b) (𝒜.M b) (h𝒜.model b)).1 y
    obtain ⟨c, hc, hPowIdentity_49, hcle⟩ := hμ y (valuationSubringInProof_38 y b.1) hVc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
    obtain ⟨j₀, hMulLeAdd⟩ := Function.ne_iff.1 hg0
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 hAlgebraMapNeZero
    obtain ⟨i₁, hi₁, h₁, hsuImpl, hd₁⟩ := coeffDistinct (valuationSubringInProof_38 y b.1) d (fun i => i.s) ⟨i₀.1, i₀.2, hi₀⟩
    obtain ⟨i₃, hi₃, h₃, hsg, hd₃⟩ := coeffDistinct (valuationSubringInProof_38 y b.1) d (fun i => i.g.2) ⟨j₀.1, j₀.2, hMulLeAdd⟩
    obtain ⟨a₂, ha₂, h₂, hslImpl, hd₂⟩ := coeffDistinct (valuationSubringInProof_38 y b.1) E.l (fun q => q) ⟨q₀.1, q₀.2, hq₀⟩
    obtain ⟨-, locs⟩ := lowEqValuationIdentity hC hVc (fun i : d => i.1.s) ⟨i₁, hi₁⟩ h₁ (fun i => hd₁ i.1 i.2)
    obtain ⟨-, hLocs_2⟩ := lowEqValuationIdentity hC hVc (fun i : d => i.1.g.2) ⟨i₃, hi₃⟩ h₃ (fun i => hd₃ i.1 i.2)
    obtain ⟨-, logDistinct_2⟩ := lowEqValuationIdentity hC hVc (fun q : E.l => q.1) ⟨a₂, ha₂⟩ h₂ (fun q => hd₂ q.1 q.2)
    obtain ⟨e1, e2, -⟩ := hd.sec y.R y.hAlgebraMapMemR
    have r1 : injectiveIdentity d y.R = y.R.valuation i₁.s := supEqValuation hC hVc d (fun i => i.s) hi₁ h₁ hd₁
    have addBound : mvPolynomialPolynomial_3 d y.R = y.R.valuation i₃.g.2 := supEqValuation hC hVc d (fun i => i.g.2) hi₃ h₃ hd₃
    have r2 : E.l.sup y.R.valuation = y.R.valuation a₂ := supEqValuation hC hVc E.l (fun q => q) ha₂ h₂ hd₂
    rw [r1, r2] at e1
    rw [addBound, r2] at e2
    have hordImpl : 3 * y.valuationIdentity i₃.g.2 = 3 * y.valuationIdentity i₁.s + y.valuationIdentity a₂ := by
      have hvImpl : y.R.valuation (i₃.g.2 ^ 3) = y.R.valuation (i₁.s ^ 3 * a₂) := by
        rw [map_pow, map_mul, map_pow, e2, pow_succ, e1]
      have hA := (valuationIffValuationIdentity hC y (mul_ne_zero (pow_ne_zero 3 h₁) h₂)).1 hvImpl.le
      have hB := (valuationIffValuationIdentity hC y (pow_ne_zero 3 h₃)).1 hvImpl.ge
      rw [y.valuationIdentityIff (pow_ne_zero 3 h₃)] at hA
      rw [y.valuationIdentityIff (mul_ne_zero (pow_ne_zero 3 h₁) h₂)] at hB
      rw [hC.unfoldVAdd Ω F y _ _ (pow_ne_zero 3 h₁) h₂, y.orderIdentity_3 hC.unfoldVAdd h₁, y.orderIdentity_3 hC.unfoldVAdd h₃] at hA hB
      push_cast at hA hB
      omega
    have htwImpl : ∃ T : Ω, T ≠ 0 ∧ mapDomainEqDegree t E (valuationSubringInProof_38 y b.1) = (valuationSubringInProof_38 y b.1).valuation (algebraMap Ω F T) ^ E.k ∧
        b.1 T = max 1 (b.1 t) := by
      unfold mapDomainEqDegree
      by_cases hbt : b.1 t ≤ 1
      · refine ⟨1, one_ne_zero, ?_, by rw [map_one, max_eq_left hbt]⟩
        rw [map_one, map_one, max_eq_left (((valuationSubringInProof_38 y b.1).valuation_le_one_iff _).2 (hVh t hbt))]
      · have ht0Impl : t ≠ 0 := by
          rintro rfl
          simp at hbt
        have hnot : algebraMap Ω F t ∉ valuationSubringInProof_38 y b.1 := fun hm => hbt (by
          simpa [y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] using ((hVc _).1 hm).2)
        refine ⟨t, ht0Impl, ?_, (max_eq_right (not_le.1 hbt).le).symm⟩
        rw [max_eq_right (le_of_lt (not_le.1 (mt ((valuationSubringInProof_38 y b.1).valuation_le_one_iff _).1 hnot)))]
    obtain ⟨T, hT0Impl, htwImpl, hbT⟩ := htwImpl
    have hFinitePlaceIdentity_6 : injectiveIdentity d (valuationSubringInProof_38 y b.1) = (valuationSubringInProof_38 y b.1).valuation i₁.s := hsuImpl
    have hsg' : mvPolynomialPolynomial_3 d (valuationSubringInProof_38 y b.1) = (valuationSubringInProof_38 y b.1).valuation i₃.g.2 := hsg
    have hsl' : E.l.sup (valuationSubringInProof_38 y b.1).valuation = (valuationSubringInProof_38 y b.1).valuation a₂ := hslImpl
    rw [hFinitePlaceIdentity_6, hsg', hsl', htwImpl] at hcle
    have hk := aevalIffBound hC hVc E.k h₁ h₂ h₃ hT0Impl hordImpl hcle
    have locs' : detLog (fun i : d => i.1.s) y b.1 = b.1 (y.val (i₁.s / y.aevalIff_4 ^ y.valuationIdentity i₁.s)) := locs
    have hDetLogEqAevalIff : detLog (fun i : d => i.1.g.2) y b.1 = b.1 (y.val (i₃.g.2 / y.aevalIff_4 ^ y.valuationIdentity i₃.g.2)) := hLocs_2
    have hDetLogEqAevalIff_2 : detLog (fun q : E.l => q.1) y b.1 = b.1 (y.val (a₂ / y.aevalIff_4 ^ y.valuationIdentity a₂)) := logDistinct_2
    have pos : ∀ {a : F}, a ≠ 0 → 0 < b.1 (y.val (a / y.aevalIff_4 ^ y.valuationIdentity a)) := fun ha =>
      factorizationStrictBound b.1 (valuationIff_29 hC (aevalIffNeValuationIdentity_2 (y := y) hC ha).1 (aevalIffNeValuationIdentity_2 (y := y) hC ha).2.1)
    rw [hbT, ← locs', ← hDetLogEqAevalIff, ← hDetLogEqAevalIff_2] at hk
    have hfin := addBound_751 E.k (factorizationStrictBound b.1 hc) (locs' ▸ pos h₁) (hDetLogEqAevalIff_2 ▸ pos h₂) (hDetLogEqAevalIff ▸ pos h₃)
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φs, detLog_5, detLog_6, maxInProof_114]
    linarith

end Arithmetic.Parshin.CanonicalClassInequality
