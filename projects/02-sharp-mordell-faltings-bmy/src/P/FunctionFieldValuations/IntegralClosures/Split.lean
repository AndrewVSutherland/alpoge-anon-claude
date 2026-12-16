import P.FunctionFieldValuations.IntegralClosures.MvPolynomialEqTotalDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateRatTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} [H : RealDepData W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AnalyticOnNhdSubfieldCondition L W} {V : OrderEmbOfFinCondition L W}
  {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

theorem uNeWithZero {k F : Type} [Field k] [Field F] [Algebra k F] {P : valuationSubringInProof k F} {u : F} (h : P.valuationIdentity u = 1) :
    u ≠ 0 ∧ P.1 u = WithZero.exp (-1) ∧ P.1 u < 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [valuationSubringInProof.valuationIdentity] at h
  exact ⟨u0, by rw [P.subtypeIdentity u0, h], (P.valuationIdentityPos u0).1 (by omega)⟩

theorem oneBound_205 {k F : Type} [Field k] [Field F] [Algebra k F] {P : valuationSubringInProof k F} {u x : F} (h : P.valuationIdentity u = 1)
    (hx : P.1 x < 1) : P.1 (x / u) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have := (P.valuationIdentityPos x0).2 hx
  rw [map_div₀, P.subtypeIdentity x0, (uNeWithZero h).2.1, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem polynomialIdentityIdentity_21 (hx : x ∈ b.1.V) {a a' : W} (h : b.2.1 (b.1.polynomialIdentity (x - algebraMap K L a)) < 1)
    (h' : b.2.1 (b.1.polynomialIdentity (x - algebraMap K L a')) < 1) :
    b.1.polynomialIdentity (x - algebraMap K L a) = b.1.polynomialIdentity (x - algebraMap K L a') := by
  rw [polynomialIdentityIdentity_14 hx] at h h' ⊢
  rw [polynomialIdentityIdentity_14 hx, aEqB_14 _ h h']

theorem bIdentity_16 (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (hb' : b'.1 ∈ isReducedCompleteOrthogonal W f) (e : b.detLog f = b'.detLog f) (ne : b ≠ b') :
    b ∈ ν.N ∧ ∀ b'' : AnalyticOnNhdSubfieldCondition L W, b''.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = b''.detLog f → b'' = b ∨ b'' = b' :=
  (H.h.exact K L W H.rat f m Q ν).2.1 b b' hb hb' e ne

variable (f b z) in
structure OverSpecOpensData (a : W) : Prop where
  on : b.1 ∈ isReducedCompleteOrthogonal W f
  mem : z ∈ subringInProof_23 W.toSubring f
  lt : b.ring.valuation (f - algebraMap K L a) < 1
  one : b.2.valuationIdentity (b.1.polynomialIdentity z) = 1
  two : ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f → b' ≠ b → b.detLog f = b'.detLog f →
    b'.2.1 (b'.1.polynomialIdentity z) < b'.2.1 (b'.1.polynomialIdentity (f - algebraMap K L a)) ∧
      b'.2.valuationIdentity (b'.1.polynomialIdentity (f - algebraMap K L a)) = 1 ∧ b.2.valuationIdentity (b.1.polynomialIdentity (f - algebraMap K L a)) = 1
  unit : ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f → b'.ring.valuation (f - algebraMap K L a) < 1 → b.detLog f ≠ b'.detLog f →
    b'.2.1 (b'.1.polynomialIdentity z - 1) < b'.2.1 (b'.1.polynomialIdentity (f - algebraMap K L a))

theorem univLeAdd (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.detLog f = b.detLog f → ∃ a ∈ W, b'.2.valuationIdentity (b'.1.polynomialIdentity (f - algebraMap K L a)) = 1) :
    ∃ z a, OverSpecOpensData f z b a := by
  obtain ⟨a, ha⟩ := mvPolynomialEqAeval_7 hr
  have lt (b' : AnalyticOnNhdSubfieldCondition L W) (e : b.detLog f = b'.detLog f) := valuationLtOne_23 ν.tr (basicRat b) (basicRat b') e
    (subringLeDetLog ν.tr (basicRat b) hr (algebraMapMemSubring_5 a)) ha
  have hN' (b') (h : b' ∈ ν.N) (e : b.detLog f = b'.detLog f) : b'.2.valuationIdentity (b'.1.polynomialIdentity (f - algebraMap K L a)) = 1 := by
    obtain ⟨a', m', h'⟩ := hN b' h e.symm
    rwa [polynomialIdentityIdentity_21 (ν.on b' h).1 (a' := ⟨a', m'⟩) (valuationIffPolynomialIdentity.1 (lt b' e)).2 (uNeWithZero h').2.2]
  obtain ⟨z, hz, h⟩ := supportMemIdeal ν (valuationStrictBound_8 ν.tr a)
    (fun b' => if b.detLog f = b'.detLog f then if b' = b then b'.2.u else 0 else 1)
    (fun b' => if b' = b then b'.2.1 b'.2.u else b'.2.1 (b'.1.polynomialIdentity (f - algebraMap K L a))) (fun b' h1 _ => by
      constructor
      · split_ifs <;> simp [(oneStrictBound_9 _).le]
      · split_ifs <;> simp [valueNeZero_83, polynomialIdentityNeZero h1]) fun b₁ _ b₂ _ _ e => by
      have z (b' : AnalyticOnNhdSubfieldCondition L W) : b'.2.ev (if b' = b then b'.2.u else 0) = 0 := b'.2.optionEquivLeftEqAeval (by
        split_ifs <;> simp [oneStrictBound_9])
      have o (b' : AnalyticOnNhdSubfieldCondition L W) : b'.2.ev 1 = 1 := b'.2.optionEquivLeftEqAeval (by simp)
      rw [← e]
      by_cases c : b.detLog f = b₁.detLog f
      · rw [if_pos c, if_pos c, z, z]
      · rw [if_neg c, if_neg c, o, o]
  refine ⟨z, a, hb, hz, ha, ?_, fun b' h1 ne e => ⟨?_, hN' b' (bIdentity_16 ν h1 hb e.symm ne).1 e,
    hN' b (bIdentity_16 ν hb h1 e ne.symm).1 rfl⟩, fun b' h1 h2 ne => ?_⟩
  · have := h b ⟨hb, ha⟩ hb hr
    simp only [if_true] at this
    rw [valuationSubringInProof.valuationIdentity, b.2.1.map_eq_of_sub_lt this]
    exact b.2.withZeroIdentity.2.1
  · simpa [ne, e] using h b' ⟨h1, lt b' e⟩ h1 (algebraMapMemV_2 (lt b' e))
  · have : b' ≠ b := fun c => ne (c ▸ rfl)
    simpa [ne, this] using h b' ⟨h1, h2⟩ h1 (algebraMapMemV_2 h2)

variable {a : W} (c : OverSpecOpensData f z b a)
include c

theorem OverSpecOpensData.finrankIdentity : f ∈ b.ring := algebraMapMemV_2 c.lt

theorem OverSpecOpensData.valuationLtOne_41 : b.ring.valuation z < 1 := valuationIffPolynomialIdentity.2 ⟨by
  by_contra h; exact (uNeWithZero c.one).1 (b.1.polynomialIdentityEqZero_3 h), (uNeWithZero c.one).2.2⟩

theorem OverSpecOpensData.unit' (h1 : b'.1 ∈ isReducedCompleteOrthogonal W f) (h2 : b'.ring.valuation (f - algebraMap K L a) < 1)
    (ne : b.detLog f ≠ b'.detLog f) : b'.2.1 (b'.1.polynomialIdentity z) = 1 := by
  simpa using b'.2.1.map_eq_of_sub_lt (x := 1) (by simpa using (c.unit b' h1 h2 ne).trans (valuationIffPolynomialIdentity.1 h2).2)

include ν

theorem OverSpecOpensData.flat (hx : x ∈ subringInProof_23 W.toSubring f) : ∃ (c₀ c₁ : W) (x' : L),
    x = algebraMap K L c₀ + (f - algebraMap K L a) * algebraMap K L c₁ + x' ∧ b.ring.valuation x' < 1 ∧
      ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f → b' ≠ b → b.detLog f = b'.detLog f →
        b'.2.1 (b'.1.polynomialIdentity x') < b'.2.1 (b'.1.polynomialIdentity (f - algebraMap K L a)) := by
  have hl := subringLeDetLog ν.tr (basicRat b) c.finrankIdentity
  obtain ⟨c₀, h₀⟩ := mvPolynomialEqAeval_7 (logHeightLeFinrank_4 ν.tr (basicRat b) (hl hx))
  have m₀ := sub_mem hx (algebraMapMemSubring_2 (R := W.toSubring) c₀.2)
  by_cases h : ∃ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f ∧ b' ≠ b ∧ b.detLog f = b'.detLog f
  · obtain ⟨b', h1, ne, e⟩ := h
    have o := (c.two b' h1 ne e).2.1
    have l := valuationIffPolynomialIdentity.1 (valuationLtOne_23 ν.tr (basicRat b) (basicRat b') e (hl m₀) h₀)
    have mt := cardLePow_5 ν.tr h1 (algebraMapMemSubring_5 a)
    obtain ⟨c₁, e₁⟩ := residue_surjective
      (b'.2.ev (b'.1.polynomialIdentity (x - algebraMap K L c₀) / b'.1.polynomialIdentity (f - algebraMap K L a)))
    have m₁ := (b'.1.above _).2 c₁.2
    refine ⟨c₀, c₁, x - algebraMap K L c₀ - (f - algebraMap K L a) * algebraMap K L c₁, by ring, ?_,
      fun b'' h2 ne' e' => ?_⟩
    · refine b.ring.valuation.map_sub_lt h₀ ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le c.lt (valuationIffComap.2 ((basicRat b _).2 c₁.2))
    · obtain rfl := ((bIdentity_16 ν c.on h1 e ne.symm).2 b'' h2 e').resolve_left ne'
      have := b''.2.specMapIdentity (oneBound_205 o l.2)
      rw [← e₁, div_sub' (uNeWithZero o).1, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using (uNeWithZero o).1)] at this
      rwa [b''.1.redIdentity l.1 (mul_mem mt m₁), b''.1.polynomialIdentityIdentity mt m₁, b''.1.polynomialIdentityEqAlgebraMap]
  · exact ⟨c₀, 0, _, by simp, h₀, fun b' h1 h2 h3 => (h ⟨b', h1, h2, h3⟩).elim⟩

theorem OverSpecOpensData.split (hx : x ∈ subringInProof_23 W.toSubring f) : ∃ c₀ μ : W, W.valuation (μ : K) < 1 ∧ ∃ u ∈ subringInProof_23 W.toSubring f,
    ∃ v ∈ subringInProof_23 W.toSubring f, ∃ r ∈ subringInProof_23 W.toSubring f,
      x = algebraMap K L c₀ + ((f - algebraMap K L a) * u + z * v + algebraMap K L μ * r) := by
  obtain ⟨c₀, c₁, x', e, h1, h2⟩ := c.flat ν hx
  have ht := algebraMapMemSubring_5 (f := f) a
  have hx' : x' ∈ subringInProof_23 W.toSubring f := by
    have := sub_mem hx (add_mem (algebraMapMemSubring_2 (R := W.toSubring) c₀.2) (mul_mem ht (algebraMapMemSubring_2 c₁.2)))
    rwa [e, add_sub_cancel_left] at this
  have r₀ := oneBound_205 c.one (valuationIffPolynomialIdentity.1 h1).2
  set α : ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1.AlgebraicClosureMvPolynomialCarrier := fun b' => if b.detLog f = b'.detLog f ∧ b' ≠ b then
    algebraMap _ _ (b.2.ev (b.1.polynomialIdentity x' / b.1.polynomialIdentity z)) else if b'.ring.valuation (f - algebraMap K L a) < 1 then
      b'.1.polynomialIdentity x' / b'.1.polynomialIdentity z else 0 with hα
  obtain ⟨v, hvImpl, h⟩ := supportMemIdeal ν (valuationStrictBound_8 ν.tr a) α (fun b' => b'.2.1 (b'.1.polynomialIdentity (f - algebraMap K L a)))
    (fun b' k1Impl k2Impl => ⟨by
      simp only [hα]
      split_ifs with i1Impl i2Impl
      · exact algebraMapLeOne _ _
      · by_cases e : b.detLog f = b'.detLog f
        · obtain rfl : b' = b := by simpa [e] using i1Impl
          exact r₀
        · rw [map_div₀, c.unit' k1Impl i2Impl e, div_one]; exact polynomialIdentityLeOne ν.tr k2Impl hx'
      · simp, by simp [polynomialIdentityNeZero k1Impl]⟩) fun b₁ n₁ b₂ n₂ k e => by
      by_cases i : b.detLog f = b₁.detLog f
      · have (b' : AnalyticOnNhdSubfieldCondition L W) (i : b.detLog f = b'.detLog f) : b'.2.ev (α b') = b.2.ev (b.1.polynomialIdentity x' / b.1.polynomialIdentity z) := by
          rcases eq_or_ne b' b with rfl | ne
          · simp [hα, c.lt]
          · exact b'.2.optionEquivLeftEqAeval (by simp [hα, i, ne])
        rw [this _ i, this _ (i.trans e)]
      · have i' : ¬ b.detLog f = b₂.detLog f := e ▸ i
        have l := subringLeDetLog ν.tr (basicRat b₁) k ht
        simp only [hα, i, i', false_and, if_false]
        by_cases j : b₁.ring.valuation (f - algebraMap K L a) < 1
        · rw [if_pos j, if_pos (valuationLtOne_23 ν.tr (basicRat b₁) (basicRat b₂) e l j)]
          exact valuationLeOneIffMapDivMem ν.tr k e hx' c.mem (c.unit' (ν.on _ n₁) j i)
        · rw [if_neg j, if_neg fun j' => j (valuationLtOne_23 ν.tr (basicRat b₂) (basicRat b₁) e.symm
            (show _ ∈ b₂.detLog f from e ▸ l) j'), (b₁.2.valuationIff_7 (by simp)).2 (by simp),
            (b₂.2.valuationIff_7 (by simp)).2 (by simp)]
  obtain ⟨u, hu, μ, hμ, r, hr, e'⟩ := mvPolynomialEqTotalDegree ν a (sub_mem hx' (mul_mem c.mem hvImpl)) fun b' k1Impl k2Impl => by
    have k := algebraMapMemV_2 k2Impl
    have := h b' ⟨k1Impl, k2Impl⟩ k1Impl k
    rw [b'.1.redIdentity (cardLePow_5 ν.tr k1Impl hx') (cardLePow_5 ν.tr k1Impl (mul_mem c.mem hvImpl)),
      b'.1.polynomialIdentityIdentity (cardLePow_5 ν.tr k1Impl c.mem) (cardLePow_5 ν.tr k1Impl hvImpl)]
    by_cases i : b.detLog f = b'.detLog f ∧ b' ≠ b
    · refine b'.2.1.map_sub_lt (h2 b' k1Impl i.2 i.1) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' (polynomialIdentityLeOne ν.tr k hvImpl)).trans_lt (c.two b' k1Impl i.2 i.1).1
    · simp only [hα, i, k2Impl, if_true, if_false] at this
      have z0 : b'.1.polynomialIdentity z ≠ 0 := by
        by_cases e : b.detLog f = b'.detLog f
        · obtain rfl : b' = b := by simpa [e] using i
          exact (uNeWithZero c.one).1
        · exact fun z0 => by simpa [z0] using c.unit' k1Impl k2Impl e
      rw [b'.2.1.map_sub_swap, ← mul_div_cancel₀ (b'.1.polynomialIdentity x') z0, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (polynomialIdentityLeOne ν.tr k c.mem)).trans_lt this
  exact ⟨c₀, μ, hμ, u + algebraMap K L c₁, add_mem hu (algebraMapMemSubring_2 c₁.2), v, hvImpl, r, hr, by
    linear_combination e + e'⟩

end Arithmetic.FunctionFieldValuations.BivariateRatTheory
