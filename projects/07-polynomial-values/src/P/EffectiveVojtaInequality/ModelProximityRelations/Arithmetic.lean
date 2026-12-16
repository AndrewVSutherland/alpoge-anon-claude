module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight

public section

namespace Arithmetic.V.EffectiveForm.PrimeCharPCondition
open AbcStatement NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem addBound_129 (hG : ValuationCondition G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem bLePow (hG : ValuationCondition G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := addBound_129 hG b; omega).trans (ih _)

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (bLePow hG m b'))

private theorem powBoundInProof_38 {G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have hPowEqLeTrans_5 : G^[1] b ≤ G^[99] b := powBoundInProof_6 hJImpl.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := addBound_129 hJImpl.1 b
  exact (powBoundInProof_6 hJImpl.1 (hn.trans (h1.trans hPowEqLeTrans_5)) le_rfl).trans (hJImpl.2 b)

private theorem boundedDegree {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sizeBound_2 {σ : Type} {S : MvPolynomialSmallAevalIsLeftData σ} {g g' : ℕ} (h : g ≤ g') (hS : S.CardNatAbsCondition g) :
    S.CardNatAbsCondition g' :=
  ⟨hS.1.trans h, fun j => boundedDegree h (hS.2.1 j), fun i => boundedDegree h (hS.2.2 i)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem mulLeMulOfNonnegRight {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : LogDiscrCondition g x v) :
    LogDiscrCondition g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem dLeMul {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem arithmeticInProof_12 : AbcStatementRelativeInequalityAt_2 := by
  intro G G' hJImpl next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hSubmoduleCompletionWitt isIntegralInProof_181 hV hdisc hc
  have hG := hJImpl.1
  have hCardEqCardLeOfInjective : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have hd0Impl : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have sqrtCard_3 : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (bLePow hG 1 g').trans (powBoundInProof_38 hJImpl (by omega))) hr0.le)
  have elimPos : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => dLeMul sqrtCard_3 hr0.le (valueNonneg_2 y) hy
  have hstepImpl : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact powBoundInProof_38 hJImpl (by omega)
  have hstep' : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast hstepImpl
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := powBoundInProof_6 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := bLePow hG _ _
    have h3 := addBound_129 hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast bLePow hG _ g') hr0.le)
  have round : ∀ k (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F), k ≤ g → S.CardNatAbsCondition (G^[2 * k] g) →
      S.RelativeInequalityAt c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (Exceptional (G' g) (x ∘ .inl) ∨ ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G' g) ∧
          S'.RelativeInequalityAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G^[2 * (k + 1)] g) ∧ S'.RelativeInequalityAt c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS isIntegralInProof_181 hc
    have hgk : g ≤ G^[2 * k] g := bLePow hG _ _
    have hEBound_2 : G^[2 * k] g ≤ G (G^[2 * k] g) := bLePow hG 1 _
    have hOneLeSz : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact powBoundInProof_38 hJImpl (by omega)
    have hPowIdentity_110 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have hPowEqPowBound_50 : G^[2 * (k + 1)] g ≤ G' g := powBoundInProof_38 hJImpl (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (hCardEqCardLeOfInjective.trans (hgk.trans hEBound_2))
      (sizeBound_2 hEBound_2 hS) isIntegralInProof_181
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => boundedDegree hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c hSubmoduleCompletionWitt isIntegralInProof_181 (mulLeMulOfNonnegRight hgk hV)
        ((mul_le_mul_of_nonneg_right hstep' hd0Impl).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right hstep' (valueNonneg_2 _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (exceptionalInProof hOneLeSz hx))
    · obtain ⟨S', c', hS', hMulEqNNReal_2, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', sizeBound_2 (hPowIdentity_110 ▸ hPowEqPowBound_50) hS', hMulEqNNReal_2, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact elimPos _ (hc j)
      · refine Or.inr ⟨S', c', hPowIdentity_110 ▸ hS', hMulEqNNReal_2, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', hMulEqNNReal_2, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', sizeBound_2 (hPowIdentity_110 ▸ hPowEqPowBound_50) hS', hMulEqNNReal_2, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact elimPos _ (hc j)
      · exact hj
  have key : ∀ m k (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.CardNatAbsCondition (G^[2 * k] g) → S.RelativeInequalityAt c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional (G' g) (x ∘ .inl) ∨ ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G' g) ∧
        S'.RelativeInequalityAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS isIntegralInProof_181 hc
      rcases round k S c (by omega) hS isIntegralInProof_181 hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS isIntegralInProof_181 hc
      rcases round k S c (by omega) hS isIntegralInProof_181 hc with h | ⟨S', c', hS', hMulEqNNReal_2, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' hMulEqNNReal_2 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) isIntegralInProof_181 hc

end Arithmetic.V.EffectiveForm.PrimeCharPCondition
