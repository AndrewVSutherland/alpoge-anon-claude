import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LocalityNegPartDefTheory
open AlgebraicFunctionFields.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem maxIdentity_125 {X : Type} (D : X →₀ ℤ) (P : X) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def]; rfl

theorem xMemDetLog_3 {U : ValuationSubring L} {φ x : L} (hφ : φ ∈ ({f, f⁻¹} : Set L)) (hUMembership_3 : φ ∈ U)
    (hx : x ∈ subringInProof_23 W.toSubring φ) : x ∈ detLog W f U :=
  Subring.subset_closure ⟨φ, hφ, hUMembership_3, 1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩

theorem subringMembership_8 (φ : L) : φ ∈ subringInProof_23 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨φ, genMembership rfl⟩

theorem algebraMapMemSubring_2 (φ : L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ subringInProof_23 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨algebraMap K L a, algebraMapMemGen ha⟩

theorem fMemDetLog {U : ValuationSubring L} (hfU : f ∈ U) : f ∈ detLog W f U :=
  xMemDetLog_3 (Set.mem_insert _ _) hfU (subringMembership_8 f)

theorem algebraMapMemLoc (U : ValuationSubring L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ detLog W f U := by
  rcases U.mem_or_inv_mem f with h | h
  · exact xMemDetLog_3 (Set.mem_insert _ _) h (algebraMapMemSubring_2 f ha)
  · exact xMemDetLog_3 (Set.mem_insert_of_mem _ rfl) h (algebraMapMemSubring_2 _ ha)

theorem redIdentity_6 (V : OrderEmbOfFinCondition L W) {x : L} (hx : V.V.valuation x = 1) (n : ℤ) :
    V.polynomialIdentity (x ^ n) = V.polynomialIdentity x ^ n := by
  have hm : x ∈ V.V := (V.V.valuation_le_one_iff _).1 hx.le
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact V.redIdentity_4 hm n
  · rw [zpow_negSucc, zpow_negSucc, V.redIdentity_2 (by rw [map_pow, hx, one_pow]), V.redIdentity_4 hm]

theorem polynomialIdentityEqResidue_2 (b : AnalyticOnNhdSubfieldCondition L W) {y : L} (hy : y ∈ b.1.V) {a : K} (ha : a ∈ W)
    (hlt : b.2.1 (b.1.polynomialIdentity (y - algebraMap K L a)) < 1) : b.2.ev (b.1.polynomialIdentity y) = residue W ⟨a, ha⟩ := by
  apply valuationSubringInProof.optionEquivLeftEqAeval
  rwa [b.1.redIdentity hy ((b.1.above a).2 ha),
    show b.1.polynomialIdentity (algebraMap K L a) = _ from b.1.polynomialIdentityEqAlgebraMap ⟨a, ha⟩] at hlt

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : ConnectedContractData)
  (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f)

include h hW hf in
theorem detLogNeZero (c : SubringResidueFieldUnitData W f) {U : ValuationSubring L} (hU : HermiteCondition W U) (hm : ¬ MatrixAlgCondition K U f) :
    c.t (detLog W f U) ≠ 0 := by
  obtain ⟨b, hb, hbl⟩ := (h.contractInProof_2 K L W hW f hf U hU hm).1
  intro e
  have := c.unit b hb
  rw [hbl, e, map_zero] at this
  exact zero_ne_one this

include h hW hf in
theorem presheafMemLocalRing (c : SubringResidueFieldUnitData W f) {x : L} (hx : x ∈ pImpl c.D) (hV : ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V)
    {U : ValuationSubring L} (hU : HermiteCondition W U) (hm : ¬ MatrixAlgCondition K U f) : x / c.t (detLog W f U) ∈ detLog W f U := by
  have ht := detLogNeZero h hW hf c hU hm
  refine h.locality K L W hW f hf U hU hm _ (fun b hb hbl => ?_) (fun Q hQ => ?_)
  · have hu := c.unit b hb
    rw [hbl] at hu
    have hi : (c.t (detLog W f U))⁻¹ ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    rw [div_eq_mul_inv]
    exact mul_mem (hV _ hb) hi
  · have hg := c.specIdentity Q
    rw [hQ] at hg
    by_cases x0 : x = 0
    · simp [x0]
    have hx' := (valuationIdentityIff_3 x0).1 hx Q
    rw [← valuationSubringInProof.vAddIffValuation, div_eq_mul_inv, valuationSubringInProof.orderIdentity_2 _ x0 (inv_ne_zero ht), ← zpow_neg_one, valuationSubringInProof.valuationIdentityIdentity]
    linarith

include h hW hf in
theorem detLogEqPolynomialIdentity (c : SubringResidueFieldUnitData W f) {x : L} (hx : x ∈ pImpl c.D) (hV : ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V)
    (b : AnalyticOnNhdSubfieldCondition L W) (hb : b.1 ∈ isReducedCompleteOrthogonal W f) :
    x / c.t (b.detLog f) ∈ detLog W f b.ring ∧ b.1.V.valuation (c.t (b.detLog f)) = 1 ∧
      b.1.polynomialIdentity (x / c.t (b.detLog f)) = b.1.polynomialIdentity x / b.1.polynomialIdentity (c.t (b.detLog f)) := by
  have hB := (h.basic K L W hW).2.2.2.1 b
  exact ⟨presheafMemLocalRing h hW hf c hx hV hB.1 (hB.2 f).1, c.unit b hb, b.1.redIdentity_3 (hV _ hb) (c.unit b hb)⟩

include h hW hf in
theorem twoInProof_5 (c : SubringResidueFieldUnitData W f) {x : L} (hx : x ∈ pImpl c.D) (hV : ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) :
    c.ValuationSubringAlgebraMapCondition_4 fun V => V.polynomialIdentity x := by
  have := (h.basic K L W hW).1
  refine ⟨fun V hV' => ?_, fun b b' hb hb' hl => ?_⟩
  · have := ((h.basic K L W hW).2.2.1 V).1
    rw [withZeroIff]
    intro P
    obtain ⟨hy, hu, hr⟩ := detLogEqPolynomialIdentity h hW hf c hx hV ⟨V, P⟩ hV'
    have hB := (h.basic K L W hW).2.2.2.1 ⟨V, P⟩
    have hle := ((hB.2 _).2.1.1 ((h.contractInProof K L W hW f hf _ hB.1).2.2.1 hy)).2
    rw [hr] at hle
    have hclImpl : c.E V P = -P.valuationIdentity (V.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f))) := c.closed ⟨V, P⟩ hV'
    have t0 : V.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f)) ≠ 0 := V.polynomialIdentityIffValuation_2.2 hu
    rw [hclImpl, ← P.subtypeIdentity t0]
    calc P.1 (V.polynomialIdentity x)
        = P.1 (V.polynomialIdentity x / V.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f))) * P.1 (V.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f))) := by
          rw [← map_mul, div_mul_cancel₀ _ t0]
      _ ≤ _ := mul_le_of_le_one_left' hle
  · obtain ⟨hy, -, hr⟩ := detLogEqPolynomialIdentity h hW hf c hx hV b hb
    obtain ⟨-, -, hr'⟩ := detLogEqPolynomialIdentity h hW hf c hx hV b' hb'
    have hl' : detLog W f b.ring = detLog W f b'.ring := hl
    rw [← hr, ← hr', ← hl]
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hB' := (h.basic K L W hW).2.2.2.1 b'
    have subringMembership_2 := h.contractInProof K L W hW f hf b.ring hB.1
    obtain ⟨a, ha, hlt⟩ := subringMembership_2.2.2.2.2.2.2.1 (hB.2 f).1 _ hy
    have hya : x / c.t (b.detLog f) - algebraMap K L a ∈ detLog W f b.ring :=
      Subring.sub_mem _ hy (algebraMapMemLoc _ ha)
    have hlt' := ((subringMembership_2.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hya).2 hlt
    have hy' : x / c.t (b.detLog f) ∈ b'.ring := ((subringMembership_2.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hy).1
    have e1 := (hB.2 _).2.2.1 hlt
    have e2 := (hB'.2 _).2.2.1 hlt'
    rw [polynomialIdentityEqResidue_2 b ((hB.2 _).2.1.1 (subringMembership_2.2.2.1 hy)).1 ha e1.2, polynomialIdentityEqResidue_2 b' ((hB'.2 _).2.1.1 hy').1 ha e2.2]

include h hW hf in
theorem residueFieldIdentity_9 : ∃ c : SubringResidueFieldUnitData W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (natDegreeBound K f)⁻ ∧
    ∀ V ∈ isReducedCompleteOrthogonal W f, c.E V = (natDegreeBound (ResidueField W) (V.polynomialIdentity f))⁻ := by
  have := (h.basic K L W hW).1
  have pairIdentity : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  refine ⟨⟨fun O => if f ∈ O then 1 else f, (natDegreeBound K f)⁻, fun V => (natDegreeBound (ResidueField W) (V.polynomialIdentity f))⁻,
    fun b hb => ?_, fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩
  · have hb' : MatrixAlgCondition K b.1.V f := hb
    try dsimp only
    split_ifs
    · exact map_one _
    · exact le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    try dsimp only
    rw [maxIdentity_125, valuationIdentityIdentity_3]
    split_ifs with hfl
    · have h1 := ((hs.2 f).2.1.1 ((h.contractInProof K L W hW f hf _ hs.1).2.2.1 hfl)).1
      have h2 := (Q.vAddIffValuation f).2 h1
      rw [show Q.valuationIdentity (1 : L) = 0 by simp [valuationSubringInProof.valuationIdentity]]
      omega
    · have : Q.valuationIdentity f ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hlt := (Q.valuationIdentityPos pairIdentity).1 hc
        exact hfl (fMemDetLog ((hs.2 f).2.1.2 ⟨hlt.le, by rw [(Q.valuationIff_7 hlt.le).2 hlt]; exact W.zero_mem⟩))
      omega
  · have hb' : MatrixAlgCondition K b.1.V f := hb
    have := ((h.basic K L W hW).2.2.1 b.1).1
    have hB := (h.basic K L W hW).2.2.2.1 b
    have subringMembership_2 := h.contractInProof K L W hW f hf _ hB.1
    try dsimp only
    rw [maxIdentity_125, valuationIdentityIdentity_3]
    split_ifs with hfl
    · have h1 := ((hB.2 f).2.1.1 (subringMembership_2.2.2.1 hfl)).2
      have h2 := (b.2.vAddIffValuation _).2 h1
      rw [b.1.redEqOne, show b.2.valuationIdentity (1 : b.1.AlgebraicClosureMvPolynomialCarrier) = 0 by simp [valuationSubringInProof.valuationIdentity]]
      omega
    · have : b.2.valuationIdentity (b.1.polynomialIdentity f) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hu : b.1.V.valuation f = 1 :=
          le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
        have hlt := (b.2.valuationIdentityPos (b.1.polynomialIdentityIffValuation_2.2 hu)).1 hc
        exact hfl (fMemDetLog ((hB.2 f).2.1.2 ⟨hb'.1, hlt.le⟩))
      omega

include h hW hf in
theorem cIdentity_15 (c c' : SubringResidueFieldUnitData W f) (n : ℤ) : ∃ c'' : SubringResidueFieldUnitData W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧
    c''.D = c.D + n • c'.D ∧ ∀ V, c''.E V = c.E V + n • c'.E V := by
  refine ⟨⟨fun O => c.t O * c'.t O ^ n, c.D + n • c'.D, fun V => c.E V + n • c'.E V, fun b hb => ?_,
    fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only [map_mul, map_zpow₀, c.unit b hb, c'.unit b hb, one_zpow, one_mul]
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    have t0 := detLogNeZero h hW hf c hs.1 (hs.2 f).1
    have hZeroLtOneDistinct := detLogNeZero h hW hf c' hs.1 (hs.2 f).1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.specIdentity Q, c'.specIdentity Q]
    rw [valuationSubringInProof.orderIdentity_2 _ t0 (zpow_ne_zero _ hZeroLtOneDistinct), valuationSubringInProof.valuationIdentityIdentity]
    ring
  · have hu := c.unit b hb
    have hu' := c'.unit b hb
    have m1 := (b.1.V.valuation_le_one_iff _).1 hu.le
    have prodEqMul : c'.t (b.detLog f) ^ n ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_zpow₀, hu', one_zpow])
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.closed b hb, c'.closed b hb]
    rw [b.1.polynomialIdentityIdentity m1 prodEqMul, redIdentity_6 _ hu', valuationSubringInProof.orderIdentity_2 _ (b.1.polynomialIdentityIffValuation_2.2 hu)
      (zpow_ne_zero _ (b.1.polynomialIdentityIffValuation_2.2 hu')), valuationSubringInProof.valuationIdentityIdentity]
    ring

end LocalityNegPartDefTheory

theorem unfoldTwo_2 (h : ConnectedContractData) : PrimeSubfieldCondition_3 := by
  unfold PrimeSubfieldCondition_3 TranscendentalCondition ValuationSubringCondition_8 IsAlgClosedCharZeroCondition_9
  intro K L _ _ _ _ _ _ W hW f hf
  exact ⟨fun c => ⟨fun U hU hm => LocalityNegPartDefTheory.detLogNeZero h hW hf c hU hm, fun x hx hV =>
    ⟨fun U hU hm => LocalityNegPartDefTheory.presheafMemLocalRing h hW hf c hx hV hU hm, LocalityNegPartDefTheory.twoInProof_5 h hW hf c hx hV⟩⟩,
    LocalityNegPartDefTheory.residueFieldIdentity_9 h hW hf, fun c c' n => LocalityNegPartDefTheory.cIdentity_15 h hW hf c c' n⟩

end Arithmetic.FunctionFieldValuations
