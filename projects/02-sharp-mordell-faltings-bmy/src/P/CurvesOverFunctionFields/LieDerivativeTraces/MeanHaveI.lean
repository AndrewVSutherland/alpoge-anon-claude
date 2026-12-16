import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open IntermediateField
open scoped NNReal Classical

namespace BposOnFinsetSumTheory

theorem qEqZero_19 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [CharZero L] (b : FieldPointAbsoluteValueStrictData L t) (q : ℚ)
    (h : b.1 (q : Ω) < 1) : q = 0 := by
  by_contra hq
  have := b.2.1 (q : L) (Rat.cast_ne_zero.mpr hq)
  rw [map_ratCast] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem coeffSubEqAddNeg {Ω : Type} [Field Ω] (v : Valuation Ω ℝ≥0) {x y : Ω} (hx : v x < 1) (hy : v y < 1) :
    v (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem toPIdentity {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : ElimInrCondition L t) (b : FieldPointAbsoluteValueStrictData L t)
    (τ : Ω) (ρ ρ' : ℚ) (h : AlgebraMapCondition_18 b τ ρ) (h' : AlgebraMapCondition_18 b τ ρ') : ρ = ρ' := by
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have key : ∀ x : Ω, b.1 (x - ρ) < 1 → b.1 (x - ρ') < 1 → ρ = ρ' := fun x h1 h2 => by
    have := coeffSubEqAddNeg b.1 h2 h1
    rw [show x - (ρ' : Ω) - (x - ρ) = ((ρ - ρ' : ℚ) : Ω) by push_cast; ring] at this
    exact sub_eq_zero.mp (qEqZero_19 b _ this)
  rcases b.2.2 with hi | ⟨c, hc⟩
  · exact key _ (h.1 hi) (h'.1 hi)
  · exact key _ (h.2 c hc) (h'.2 c hc)

end BposOnFinsetSumTheory

set_option maxHeartbeats 2000000 in
open BposOnFinsetSumTheory in
theorem meanHaveI_2 : DerivativeConditionCondition_5 := by
  intro IsDomainHenselianLocalRingCondition SubmoduleCompletionIterateCondition L Ω _ _ _ t hB τ φ hφ
  have ExpSpanBoundCondition := SubmoduleCompletionIterateCondition.mean L Ω t hB
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine ⟨fun b ρ hρ => toPIdentity hB b τ ρ (φ b) hρ (hφ b), ?_⟩
  obtain ⟨N, -, hs, -⟩ := ExpSpanBoundCondition.level ⟨⊥, inferInstance⟩ {τ}
  have hτ : τ ∈ N.1 := hs _ (by simp)
  have ht : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  obtain ⟨hPolynomialMembership, π, hsurj, -, hlg, hsmImpl, hK⟩ := ExpSpanBoundCondition.maximalIdealEqLog N
  letI := hPolynomialMembership
  set matrixGt_3 : N.1 := ⟨t, ht⟩ with hNormEqLtOfLeOfLt
  set htlInProof : N.1 := ⟨τ, hτ⟩ with hAlgebraMapMemIdentity
  have hnc : ∀ c : L, matrixGt_3 ≠ algebraMap L N.1 c := fun c h => hB.trans (by
    have : t = algebraMap L Ω c := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_algebraMap c)
  have ht0Impl : matrixGt_3 ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨D, hD⟩ := IsDomainHenselianLocalRingCondition.frameCondition L N.1 matrixGt_3 hnc
  set X : Frame L N.1 := ⟨matrixGt_3, D, hD⟩ with hX
  have hKX := hK X rfl
  have loc : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.finrankBound (π b) htlInProof ∧ (m : ℝ) * b.mvPolynomialIdentity N = 1 := by
    intro b
    have hu := (ExpSpanBoundCondition.valuationIdentity_2 N b).1
    set P := π b with hP
    have bpos : ∀ x : N.1, x ≠ 0 → (0 : ℝ) < b.1 (x : Ω) := fun x hx => by
      have : b.1 (x : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hx (Subtype.ext h))
      exact_mod_cast pos_iff_ne_zero.mpr this
    have hBpos : ∀ x : N.1, b.1 (x : Ω) < 1 → P.oneLeFinrank 1 x := fun x h => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have hl := Real.log_neg (bpos x hx) (by exact_mod_cast h)
        have e := hlg b x
        unfold logLeNatAbs at e
        have : (0 : ℝ) < P.valuationIdentity x := by
          by_contra hh; push_neg at hh; nlinarith
        exact_mod_cast (show (0 : ℤ) < P.valuationIdentity x by exact_mod_cast this)
    have fin : ∀ (s h : N.1) (K0 : ℤ), s ≠ 0 → htlInProof = (algebraMap L N.1 (φ b : L) + h) * (D s / s) → P.oneLeFinrank 1 h →
        P.oneLeFinrank (-K0 - 1) (D s / s) → X.K P = K0 → logLeNatAbs (b.1 (s : Ω)) = 1 →
        ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.finrankBound P htlInProof ∧ (m : ℝ) * b.mvPolynomialIdentity N = 1 := by
      intro s h K0 hs0 hLe_54 hh hw hK0 hls
      refine ⟨P.valuationIdentity s, ?_, ?_⟩
      · have hreg : X.finrankBound P (h * (D s / s)) = 0 := by
          apply IsDomainHenselianLocalRingCondition.ratFunc_16 L N.1 X P
          have := PlaceImpl.algebraMapInProof_3 P IsDomainHenselianLocalRingCondition.unfoldVAdd hh hw
          rw [hK0]; convert this using 1; ring
        have differentiableOnEqExp : X.finrankBound P (X.D s / s) = (P.valuationIdentity s : L) := IsDomainHenselianLocalRingCondition.ratFunc_27 L N.1 X P s hs0
        rw [hLe_54, add_mul, (IsDomainHenselianLocalRingCondition.ratFunc_13 L N.1 X P _ _ 0).1, (IsDomainHenselianLocalRingCondition.ratFunc_13 L N.1 X P (D s / s) 0 (φ b : L)).2,
          hreg, add_zero]
        rw [show X.D = D from rfl] at differentiableOnEqExp
        rw [differentiableOnEqExp]; push_cast; ring
      · rw [← hls, hlg b s]
    rcases b.2.2 with hi | ⟨c, hc⟩
    ·
      set s : N.1 := matrixGt_3⁻¹ with hsdef
      have hs0 : s ≠ 0 := inv_ne_zero ht0Impl
      have hDs : D s / s = -s := by
        rw [hsdef, Derivation.leibniz_inv, hD, smul_eq_mul, mul_one]
        field_simp
      have hls : logLeNatAbs (b.1 (s : Ω)) = 1 := by
        rw [hsdef, show ((matrixGt_3⁻¹ : N.1) : Ω) = t⁻¹ from rfl, map_inv₀]
        unfold logLeNatAbs at hi ⊢
        rw [NNReal.coe_inv, Real.log_inv]; linarith
      set m := P.valuationIdentity s with hm
      have hmuImpl : (m : ℝ) * b.mvPolynomialIdentity N = 1 := by rw [← hls, hlg b s]
      have hKEqPeriodPair := hKX b
      rw [hi] at hKEqPeriodPair
      have hExpBound_11 : X.K P = -m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.mvPolynomialIdentity N = ((-m - 1 : ℤ) : ℝ) * b.mvPolynomialIdentity N := by
          push_cast; rw [hKEqPeriodPair]; norm_num; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (-matrixGt_3 * htlInProof - algebraMap L N.1 (φ b : L)) (-m - 1) hs0 ?_ ?_ ?_ hExpBound_11 hls
      · rw [hDs, hsdef]; field_simp; ring
      · apply hBpos
        have := (hφ b).1 hi
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (PlaceImpl.valuationIdentityIff P (neg_ne_zero.mpr hs0)).mpr ?_
        rw [PlaceImpl.valuationIdentityIdentity_6 P IsDomainHenselianLocalRingCondition.unfoldVAdd]; omega
    ·
      set s : N.1 := matrixGt_3 - algebraMap L N.1 c with hsdef
      have hs0 : s ≠ 0 := fun h => hnc c (sub_eq_zero.mp h)
      have hDs : D s / s = 1 / s := by
        rw [hsdef, map_sub, hD, Derivation.map_algebraMap, sub_zero]
      have hls : logLeNatAbs (b.1 (s : Ω)) = 1 := hc
      set m := P.valuationIdentity s with hm
      have hmuImpl : (m : ℝ) * b.mvPolynomialIdentity N = 1 := by rw [← hls, hlg b s]
      have hbt : 0 ≤ logLeNatAbs (b.1 t) := by
        have h1 : b.1 (t - algebraMap L Ω c) < 1 := by
          have hp := bpos s hs0
          have : Real.log (b.1 (s : Ω)) = -1 := by unfold logLeNatAbs at hls; linarith
          have h2 : (b.1 (s : Ω) : ℝ) < 1 := by
            rw [← Real.exp_log hp, this, ← Real.exp_zero, Real.exp_lt_exp]; norm_num
          exact_mod_cast h2
        have h2 : b.1 (algebraMap L Ω c) ≤ 1 := by
          by_cases hc0 : c = 0
          · rw [hc0, map_zero, map_zero]; exact zero_le_one
          · rw [b.2.1 c hc0]
        have h3 : b.1 t ≤ 1 := by
          have := Valuation.map_add b.1 (t - algebraMap L Ω c) (algebraMap L Ω c)
          rw [sub_add_cancel] at this
          exact le_trans this (max_le h1.le h2)
        unfold logLeNatAbs
        have : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h3)
        linarith
      have hKEqPeriodPair := hKX b
      rw [min_eq_left hbt] at hKEqPeriodPair
      have hExpBound_11 : X.K P = m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.mvPolynomialIdentity N = ((m - 1 : ℤ) : ℝ) * b.mvPolynomialIdentity N := by
          push_cast; rw [hKEqPeriodPair]; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (s * htlInProof - algebraMap L N.1 (φ b : L)) (m - 1) hs0 ?_ ?_ ?_ hExpBound_11 hls
      · rw [hDs]; field_simp; ring
      · apply hBpos
        have := (hφ b).2 c hc
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (PlaceImpl.valuationIdentityIff P (one_div_ne_zero hs0)).mpr ?_
        rw [one_div, PlaceImpl.orderIdentity P IsDomainHenselianLocalRingCondition.unfoldVAdd hs0]; omega
  choose m hm using loc
  set matrixInProof_86 := Function.surjInv hsurj with hBNotMemRoots
  set r : PlaceImpl L N.1 → ℚ := fun P => φ (matrixInProof_86 P) * m (matrixInProof_86 P) with hr
  have hres : ∀ P, (r P : L) = X.finrankBound P htlInProof := fun P => by
    have e := (hm (matrixInProof_86 P)).1
    rw [Function.surjInv_eq hsurj P] at e
    exact e
  have depGt_2 : ∀ b, r (π b) = φ b * m b := fun b =>
    Rat.cast_injective ((hres (π b)).trans (hm b).1.symm)
  have huvInProof : ∀ b, (φ b : ℝ) = (r (π b) : ℝ) * b.mvPolynomialIdentity N := fun b => by
    rw [depGt_2 b]; push_cast; rw [mul_assoc, (hm b).2, mul_one]
  obtain ⟨S, hS0, hLogIdentity_10⟩ := IsDomainHenselianLocalRingCondition.ratFunc_25 L N.1 X htlInProof
  have supp : ∀ P, (fun P => (r P : ℝ)) P ≠ 0 → P ∈ S := fun P hP => by
    by_contra errInProof_14
    apply hP
    have := hS0 P errInProof_14
    rw [← hres P] at this
    simp only [Rat.cast_eq_zero] at this ⊢
    exact this
  set ψ : PlaceImpl L N.1 →₀ ℝ := Finsupp.onFinset S (fun P => (r P : ℝ)) supp with hψ
  have hBallMembership_8 : (fun b => (φ b : ℝ)) = fun b => ψ (π b) * b.mvPolynomialIdentity N := funext fun b => by
    rw [hψ, Finsupp.onFinset_apply, huvInProof b]
  rw [hBallMembership_8]
  refine ⟨(hsmImpl ψ).1, ?_⟩
  rw [(hsmImpl ψ).2, hψ, Finsupp.onFinset_sum _ (fun _ => rfl)]
  have hUnivEqLog : ((∑ P ∈ S, r P : ℚ) : L) = 0 := by
    rw [Rat.cast_sum, Finset.sum_congr rfl (fun P _ => hres P)]
    exact hLogIdentity_10
  have h0 : ∑ P ∈ S, r P = 0 := by exact_mod_cast hUnivEqLog
  rw [show ∑ P ∈ S, (r P : ℝ) = ((∑ P ∈ S, r P : ℚ) : ℝ) by push_cast; rfl, h0]
  simp

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
