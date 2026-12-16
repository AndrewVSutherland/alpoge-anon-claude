import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical

namespace FinrankAlgebraMapCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem genMembership_9 (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] (hB : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) {X : Frame Ω F}
    {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b.1 M) {m : ℕ} (hm : 1 ≤ m) {q : F}
    (hq : q ∈ X.R m 0) (h1 : ∀ i, M.mvPolynomialEqEval_2 X m i q ≤ 1) (β : S.endInProof) : q * M.gen X β ^ m ∈ M.idealMvPowerSeries β := by
  obtain ⟨-, hordImpl, hgen, -, -⟩ := k.form.formsImpl L Ω F t hB hg X b S M hM
  have hvalImpl : ∀ i, M.v i (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) = 1 → M.v i (q * M.gen X β ^ m) ≤ 1 := by
    intro i hi
    have hD : X.D (M.z i) ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    have e : q * M.gen X β ^ m = q / X.D (M.z i) ^ (m : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ m := by
      rw [zpow_neg_one, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, map_pow, hi, one_pow, mul_one]
    exact h1 i
  refine ⟨fun x hx => ?_, hvalImpl _ (hgen β).1, hvalImpl _ (hgen β).2.1⟩
  have evalDerivative_2 : x.oneLeFinrank (-(m * X.K x)) q := by
    have := (k.aevalEqAlgebraMap.placeCondition Ω F _ q).1 hq x
    simpa [Frame.R] using this
  have hgx : x.oneLeFinrank (m * X.K x) (M.gen X β ^ m) := by
    by_cases h0 : M.gen X β = 0
    · exact Or.inl (by simp [h0, show m ≠ 0 by omega])
    · exact Or.inr (by rw [x.orderIdentity_3 k.aevalEqAlgebraMap.unfoldVAdd h0, hordImpl β x hx])
  simpa using x.algebraMapInProof_3 k.aevalEqAlgebraMap.unfoldVAdd evalDerivative_2 hgx

theorem maxBound_180 (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) (hca : GenusFrameCondition_2) [IrreducibleSubmoduleCondition Ω F] (hB : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F)
    {X : Frame Ω F} {l : Finset F} {kkImpl : ℕ} (hcan : ValuationSubringValuationIdentity L t X l kkImpl) (hl : l.Nonempty) (b : FieldPointAbsoluteValueStrictData L t)
    {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hP : ModelRangeBoundGenParData X b.1 M ∅) {n : ℕ} (hn : 1 ≤ n) {v : F}
    (hvImpl : v ∈ X.R ((3 * n : ℕ) : ℤ) 0) :
    sInfValuationSubring (fun q : l => q.1) n b.1 v ≤ (max 1 (b.1 t))⁻¹ ^ (kkImpl * n) * sSupInProof X ((3 * n : ℕ) : ℤ) b.1 v := by
  have hM := hP.model
  obtain ⟨-, -, -, hcnImpl, -⟩ := k.form.formsImpl L Ω F t hB hg X b S M hM
  have hcvImpl := hcnImpl ((3 * n : ℕ) : ℤ) (by omega) v hvImpl
  set t0 : Ω := if 1 < b.1 t then t else 1 with ht0Impl
  have hMaxIdentity_16 : b.1 t0 = max 1 (b.1 t) := by
    by_cases h : 1 < b.1 t
    · simp [ht0Impl, h, h.le]
    · simp [ht0Impl, h, not_lt.1 h]
  have hMapZeroDistinct_3 : t0 ≠ 0 := by
    intro h0
    have := hMaxIdentity_16
    rw [h0, map_zero] at this
    exact absurd this.symm (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  have hValuationSubring_6 : ∀ V : ValuationSubring F, ValuationConditionConjCondition b.1 V →
      max 1 (V.valuation (algebraMap Ω F t)) = V.valuation (algebraMap Ω F t0) := by
    intro V hV
    by_cases h : 1 < b.1 t
    · have htne : t ≠ 0 := by
        rintro rfl
        simp at h
      have hinv : algebraMap Ω F t⁻¹ ∈ V := hV _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h).le)
      rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀] at hinv
      have h1 : 1 ≤ V.valuation (algebraMap Ω F t) := by
        have hNeInProof : V.valuation (algebraMap Ω F t) ≠ 0 := by simp [htne]
        exact (inv_le_one₀ (zero_lt_iff.2 hNeInProof)).1 hinv
      simp [ht0Impl, h, h1]
    · have ht : algebraMap Ω F t ∈ V := hV _ (not_lt.1 h)
      rw [← V.valuation_le_one_iff] at ht
      simp [ht0Impl, h, ht]
  have key : ∀ c : Ω, c ≠ 0 → sSupInProof X ((3 * n : ℕ) : ℤ) b.1 v ≤ b.1 c * max 1 (b.1 t) ^ (kkImpl * n) →
      sInfValuationSubring (fun q : l => q.1) n b.1 v ≤ b.1 c := by
    intro c hc hle
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨c, hc, rfl, fun V hV => ?_⟩
    obtain ⟨β, hβ⟩ := prodEqZero.centre L Ω F t hB X b S M hM.pre V hV
    have hCoeffDistinct := hca L Ω F t hB hg X l kkImpl hcan b S M ∅ hP β V hβ
    obtain ⟨q, algebraMapInProof_162, hqs⟩ := l.exists_mem_eq_sup hl V.valuation
    rw [hValuationSubring_6 V hV, hqs] at hCoeffDistinct
    have hValuationDistinct_61 : V.valuation (algebraMap Ω F t0) ≠ 0 := by simp [hMapZeroDistinct_3]
    have hq0Impl : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at hCoeffDistinct
      exact pow_ne_zero _ hValuationDistinct_61 hCoeffDistinct.symm
    have hg0 : M.gen X β ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow (by norm_num), mul_zero] at hCoeffDistinct
      exact pow_ne_zero _ hValuationDistinct_61 hCoeffDistinct.symm
    set c1 : Ω := c * t0 ^ (kkImpl * n) with hc1
    have hC1Nonneg : c1 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hMapZeroDistinct_3)
    have hw : (c1⁻¹ • v) * M.gen X β ^ (3 * n) ∈ M.idealMvPowerSeries β := by
      refine genMembership_9 k hB hg hM (by omega) ((X.R _ 0).smul_mem _ hvImpl) (fun i => ?_) β
      simp only [EtaleCoordinates.mvPolynomialEqEval_2, smul_div_assoc]
      rw [hM.toValuationAlgebraMapInjRedData.mulIdentity_27, map_inv₀]
      have h1 : M.mvPolynomialEqEval_2 X ((3 * n : ℕ) : ℤ) i v ≤ b.1 c1 := by
        rw [hc1, map_mul, map_pow, hMaxIdentity_16]
        exact (hcvImpl ▸ Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X ((3 * n : ℕ) : ℤ) i v) (Finset.mem_univ i)).trans hle
      have hb1 : b.1 c1 ≠ 0 := by simp [hC1Nonneg]
      calc (b.1 c1)⁻¹ * M.v i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ)) ≤ (b.1 c1)⁻¹ * b.1 c1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hb1
    refine ⟨⟨q, algebraMapInProof_162⟩, v / (algebraMap Ω F c * q ^ n), ?_, ?_⟩
    · have ha : v / (algebraMap Ω F c * q ^ n) = ((c1⁻¹ • v) * M.gen X β ^ (3 * n)) *
          (algebraMap Ω F t0 ^ (kkImpl * n) / (q * M.gen X β ^ 3) ^ n) := by
        have : algebraMap Ω F t0 ≠ 0 := by simp [hMapZeroDistinct_3]
        have : algebraMap Ω F c ≠ 0 := by simp [hc]
        rw [hc1, Algebra.smul_def, map_inv₀, map_mul, map_pow]
        field_simp
        ring
      rw [ha]
      refine V.mul_mem _ _ (hβ _ hw) ?_
      rw [← V.valuation_le_one_iff, map_div₀, map_pow, map_pow, map_mul, map_pow, hCoeffDistinct, pow_mul]
      exact (div_self (pow_ne_zero _ (pow_ne_zero _ hValuationDistinct_61))).le
    · have : algebraMap Ω F c ≠ 0 := by simp [hc]
      rw [Algebra.smul_def]
      field_simp
  by_cases h0 : sSupInProof X ((3 * n : ℕ) : ℤ) b.1 v = 0
  · rw [h0, mul_zero]
    obtain ⟨c, hc0, hc1⟩ := b.oneStrictBound_7
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨N, hN⟩ := b.powLtR hpos hc1
    have := key (c ^ N) (pow_ne_zero _ hc0) (by rw [h0]; positivity)
    exact lt_irrefl _ (this.trans_lt hN)
  · have hNeInProof : (Finset.univ : Finset S.ι).Nonempty := by
      by_contra hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
      exact h0 (by rw [hcvImpl, hNeInProof, Finset.sup_empty]; rfl)
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup hNeInProof fun i => M.mvPolynomialEqEval_2 X ((3 * n : ℕ) : ℤ) i v
    obtain ⟨c0, hc0⟩ := hM.group i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ))
    have hCnNonneg : sSupInProof X ((3 * n : ℕ) : ℤ) b.1 v = b.1 c0 := by rw [hcvImpl, hi, EtaleCoordinates.mvPolynomialEqEval_2, hc0]
    have hC0NeDivNeZero : c0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hCnNonneg, map_zero])
    have hT : max 1 (b.1 t) ^ (kkImpl * n) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
    have := key (c0 / t0 ^ (kkImpl * n)) (div_ne_zero hC0NeDivNeZero (pow_ne_zero _ hMapZeroDistinct_3)) (by
      rw [map_div₀, map_pow, hMaxIdentity_16, div_mul_cancel₀ _ hT, hCnNonneg])
    rw [map_div₀, map_pow, hMaxIdentity_16] at this
    rw [hCnNonneg, inv_pow, mul_comm]
    exact this


theorem addLeQ_2 {isNonarchimedeanFactorial la Q c a g kkImpl : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
    la + (3 * n) * (3 * n - 1) / 2 * isNonarchimedeanFactorial + (3 * n * a + 1 - g) * (kkImpl * n) ≤ n ^ 2 / 2 * Q + c * (n + 1)) :
    9 * isNonarchimedeanFactorial + 6 * kkImpl * a ≤ Q := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := 9 * isNonarchimedeanFactorial + 6 * kkImpl * a - Q with hδ
  have hValueNonneg : 0 < δ := by linarith
  set R := 4 * |c| + 2 * |la| + 3 * |isNonarchimedeanFactorial| + 2 * |(1 - g) * kkImpl| with hR
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have h1 := h (N + 1) (by omega)
  push_cast at h1
  set x : ℝ := N + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hxR : R < x * δ := by
    rw [div_lt_iff₀ hValueNonneg] at hN
    nlinarith
  have key : x ^ 2 * δ ≤ 2 * c * (x + 1) - 2 * la + 3 * x * isNonarchimedeanFactorial - 2 * ((1 - g) * kkImpl) * x := by
    rw [hδ]; nlinarith
  have hb : 2 * c * (x + 1) - 2 * la + 3 * x * isNonarchimedeanFactorial - 2 * ((1 - g) * kkImpl) * x ≤ x * R := by
    have e1 : c * (x + 1) ≤ |c| * (2 * x) := by
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have e2 : -la ≤ |la| * x := by
      have := neg_abs_le la
      have := abs_nonneg la
      nlinarith
    have e3Impl : x * isNonarchimedeanFactorial ≤ x * |isNonarchimedeanFactorial| := mul_le_mul_of_nonneg_left (le_abs_self isNonarchimedeanFactorial) (by linarith)
    have e4 : -(((1 - g) * kkImpl) * x) ≤ |(1 - g) * kkImpl| * x := by
      have := neg_abs_le ((1 - g) * kkImpl)
      nlinarith
    rw [hR]; nlinarith
  nlinarith


theorem maxEqJ (prodEqZero : UnderRingsCentreRedData) (hB : ElimInrCondition L t) (aevalEqZero : BothOffVData L t) (j : ℕ) :
    SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs ((max 1 (b.1 t))⁻¹ ^ j)) ∧
      eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs ((max 1 (b.1 t))⁻¹ ^ j)) = j := by
  obtain ⟨hS, hM, -⟩ := prodEqZero.redInProof_3 L Ω t hB
  have e : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs ((max 1 (b.1 t))⁻¹ ^ j)) = (-(j : ℝ)) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t)) := by
    funext b
    simp only [subEqCard_2, logInvEq, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine ⟨?_, by rw [aevalEqZero.vInProof.smul _ _ hS, hM]; ring⟩
  exact aevalEqZero.map₂ (fun x _ => -(j : ℝ) * x) _ _ (by simp) hS hS

theorem submoduleEqZero_2 (aevalEqZero : BothOffVData L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) :
    integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V), r = 0 → ∀ w : V → ℝ≥0, integralIdentity Ω w e = 1 := by
    rintro r e rfl w
    simp [integralIdentity]
  have h0 : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [h _ _ (finrank_bot Ω V), valueEqZero_15]
    rfl
  rw [integralIdentity_2, h0, aevalEqZero.vInProof.aevalIff]

end FinrankAlgebraMapCondition

open FinrankAlgebraMapCondition in
theorem frameInProof_51 : PrimeConditionCondition_23 := by
  intro k prodEqZero hca hMulLeMulOfNonnegLeftIdentity_2 frameInProof_118 hDegreeIdentity_2 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hI C hCX
  set s : E.l → F := fun q => q.1 with hs
  obtain ⟨⟨hs0, hhs⟩, -⟩ := frameInProof_118 L Ω F t hB hg ρ r E η ξ hE
  have hFrame_37 : aMemB Ω s = (3 : ℤ) • E.X.K := hhs
  have hMvPolynomialIdentity_33 := hI.aevalEqAlgebraMap F E.X.x rfl E.l s hs0
  obtain ⟨hff, hFLNePolynomial⟩ := (hDegreeIdentity_2 L Ω F t hB hg ρ r E η ξ hE K hx B hI).2
  have hAlgebraMapIdentity_33 := k.aevalEqAlgebraMap.ratFunc_7 Ω F E.X
  set D : ℝ := (finrank Ω⟮E.X.x⟯ F : ℝ)
  set xNeZeroIsHomogeneousXNotMem := idealInclusion (algebraMap F K ∘ s) with hClosedBallMembership
  have hsym := hI.symm (ringHomBound K t) xNeZeroIsHomogeneousXNotMem
  have hAlgebraMapLeT : D * B (algebraMapInProof t K E) (algebraMapInProof t K E) = (D * B xNeZeroIsHomogeneousXNotMem xNeZeroIsHomogeneousXNotMem - 2 * E.k * (D * B (ringHomBound K t) xNeZeroIsHomogeneousXNotMem)) / 9 := by
    simp only [algebraMapInProof, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def] at hFLNePolynomial ⊢
    rw [← hClosedBallMembership] at hFLNePolynomial ⊢
    rw [hsym] at *
    push_cast at hFLNePolynomial ⊢
    rw [hff] at hFLNePolynomial ⊢
    ring
  have hfX : D * B (ringHomBound K t) xNeZeroIsHomogeneousXNotMem = 3 * (2 * genusImpl Ω F - 2) := by
    simp only [algebraMapInProof, map_smul, map_sub, Rat.smul_def] at hFLNePolynomial
    rw [← hClosedBallMembership, hff] at hFLNePolynomial
    push_cast at hFLNePolynomial
    linarith
  have hK : (E.X.K.asIdealEqP : ℝ) = 2 * genusImpl Ω F - 2 := by exact_mod_cast hAlgebraMapIdentity_33
  have hdegImpl : 0 < (aMemB Ω s).asIdealEqP := by
    rw [hFrame_37, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hAlgebraMapIdentity_33]
    have : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
    nlinarith
  obtain ⟨c, hc⟩ := hMvPolynomialIdentity_33.volume hdegImpl
  rw [hAlgebraMapLeT, hfX]
  suffices h : 9 * C.isNonarchimedeanFactorial + 6 * E.k * (2 * genusImpl Ω F - 2) ≤ D * B xNeZeroIsHomogeneousXNotMem xNeZeroIsHomogeneousXNotMem by linarith
  refine addLeQ_2 (la := C.la) (c := c) (g := genusImpl Ω F) fun n hn => ?_
  obtain ⟨hSumIdentity_30, hvol⟩ := hc n
  set m : ℤ := ((3 * n : ℕ) : ℤ) with hm
  have hm2Impl : (2 : ℤ) ≤ m := by omega
  have hHeightIdentity_2 := (k.heightInProof_2 L Ω F t hB hg C).2.2 m hm2Impl
  have hToLexIdentity_2 := (k.toLexInProof_2 L Ω F t hB hg C m hm2Impl).1
  simp only [hCX] at hHeightIdentity_2 hToLexIdentity_2
  have hW : pImpl Ω (n • aMemB Ω s) = E.X.R m 0 := by
    rw [hFrame_37, Frame.R, add_zero, ← natCast_zsmul, smul_smul]
    congr 1
    rw [hm]
    push_cast
    ring_nf
  have hdim := k.aevalEqAlgebraMap.ratFunc_10 Ω F (m • E.X.K) (by
    rw [EqnLocallyOpensToBaseData.minpolyLeNatDegree, hAlgebraMapIdentity_33]
    have : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
    nlinarith)
  rw [EqnLocallyOpensToBaseData.minpolyLeNatDegree, hAlgebraMapIdentity_33, ← add_zero (m • E.X.K), ← Frame.R] at hdim
  have hd : (finrank Ω (E.X.R m 0) : ℝ) = 3 * n * (2 * genusImpl Ω F - 2) + 1 - genusImpl Ω F := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdim
    push_cast at this
    rw [this, hm]
    push_cast
    ring
  have aevalEqZero := k.meanInProof hB
  obtain ⟨mvPolynomialInProof_1025, spanUniv_33⟩ := maxEqJ prodEqZero hB aevalEqZero (E.k * n)
  have hl : E.l.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
    hs0 (funext fun q => absurd q.2 (by simp [h]))
  have hml := (k.spanRange_3.degree L Ω t hB F F F).map_le (C.ν m) (fun b => sInfValuationSubring s n b.1) LinearMap.id
    (E.X.R m 0) (fun b => (max 1 (b.1 t))⁻¹ ^ (E.k * n)) hToLexIdentity_2 (by rw [Submodule.map_id, ← hW]; exact hSumIdentity_30)
    (fun b => pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))) _) mvPolynomialInProof_1025 (fun b v hvImpl => by
      obtain ⟨S, M, hP⟩ := (hMulLeMulOfNonnegLeftIdentity_2 L Ω F t hB hg ρ r E η ξ hE).1 b
      have := maxBound_180 k prodEqZero hca hB hg hE.can hl b hP hn hvImpl
      show sInfValuationSubring s n b.1 v ≤ _ * sSupInProof C.X m b.1 v
      rw [hCX]
      exact this)
  rw [Submodule.map_id, LinearMap.ker_id, inf_bot_eq, submoduleEqZero_2 aevalEqZero, spanUniv_33, hHeightIdentity_2, hd] at hml
  rw [hW] at hvol
  have hmcImpl : (m : ℝ) = 3 * n := by rw [hm]; push_cast; ring
  rw [hmcImpl] at hml
  push_cast at hml hvol ⊢
  linarith

end Arithmetic.Parshin.CanonicalClassInequality
