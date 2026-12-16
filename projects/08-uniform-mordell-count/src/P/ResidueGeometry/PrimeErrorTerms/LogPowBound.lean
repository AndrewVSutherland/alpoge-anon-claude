import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe
import P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldNonneg

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

theorem partsDep : PrimeNeZeroCondition_40 := by
  intro n σ _ _ α γ hNeInProof a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealTheory.cardBoundIdentity_3 hNeInProof ha
  have dep : ∀ (l : Λ) m, subMembership (fun j => CombToNNRealTheory.cardBound η Λ a (α, l, j)) (m + 1) ≤
      subMembership (fun j => CombToNNRealTheory.cardBound η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealTheory.subMembershipIdentity_5, CombToNNRealTheory.subMembershipIdentity_5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tendstoGtElimDistinct 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealTheory.aevalNeIdeal E α γ (zMod_32 (N v))) (CombToNNRealTheory.cardBound η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealTheory.zModIdentity_34 (N v)
    simpa only [one_mul, CombToNNRealTheory.expEqPolynomialIdentity] using CombToNNRealTheory.combIdentity_3 hE hNeInProof 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealTheory.exists_liftImpl hs
  simp only [label]
  rw [CombToNNRealTheory.expEqPolynomialIdentity, CombToNNRealTheory.expEqPolynomialIdentity, CombToNNRealTheory.combIdentity_3 hE hNeInProof 𝒥 hβ hχ dep, CombToNNRealTheory.combIdentity_4 𝒥 hE, hENNRealGt,
    CombToNNRealTheory.evalIdentityEqUniv hN fun t => 𝒥.comb (CombToNNRealTheory.aevalNeIdeal E α γ t) (CombToNNRealTheory.cardBound η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealTheory.sumEqCard 𝒥 hE hNeInProof hK hη existsCongr hl (b := CombToNNRealTheory.cardBound η Λ b)
    (fun l m => by simp only [CombToNNRealTheory.completionIdentity, CombToNNRealTheory.subMembershipIdentity_5, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (CombToNNRealTheory.sumBound_29 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealTheory.combLeCard 𝒥 (CombToNNRealTheory.zModInfty hE hNeInProof t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealTheory.valueNonneg_31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealTheory.numberFieldNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealTheory.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

theorem cardNonneg_9 (n k t J lam L zilberPinkHeightsIdentity card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (hJImpl : 20 ≤ J)
    (hPowLeJ_8 : t ^ 7 ≤ J) (hL : 0 ≤ L) (hLLeLam : L ≤ lam)
    (realInProof_51 : |zilberPinkHeightsIdentity - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hk0Impl : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have J0Impl : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hValuePos_3 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have hOneBound_26 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hLLeLam 2
  rw [abs_le] at realInProof_51
  have hLBound_2 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right hOneBound_26 (sq_nonneg L)
  have rowIdentity_2 : 0 ≤ zilberPinkHeightsIdentity := by nlinarith [sq_nonneg L]
  have hLamEqSqNonneg : zilberPinkHeightsIdentity ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hcomapImpl : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hcomapImpl 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with hQEqAdd
  have LatticeSubmoduleCondition : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX xNeZeroIsHomogeneousXNotMem (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have hPowEqBy_15 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hJImpl 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have e3Impl : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right hPowLeJ_8 (sq_nonneg J)
      nlinarith
    have e4 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have A0Impl : 0 ≤ n * lam ^ 2 := by positivity
  have hCardEqLam : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [hQEqAdd]; ring
  have MvPolynomialIccCondition : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have T2Impl : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left MvPolynomialIccCondition A0Impl
  have T1 : t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLamEqSqNonneg hn) hValuePos_3
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have hLamEqMulNonneg_3 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg A0Impl (div_nonneg LatticeSubmoduleCondition P0.le)
  rw [hCardEqLam]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) := mul_nonneg hValuePos_3 (mul_nonneg hn rowIdentity_2)
    linarith
  · linarith

theorem logPowBound : PrimesConditionCondition := by
  intro evalEvalInProof_14 A d n W
  have hB := W.containsSpecialLinearLog
  have hT := W.logInProof_11
  have hJImpl : (0 : ℝ) ≤ W.J := by linarith [hB.powBoundInProof_9]
  have hη := valueNonneg_19 hT.largeImpl
  obtain ⟨𝒥, measurableSetInProof_35, -⟩ := hT.matrixNeZero
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ ResidueGeometry.hiEnd (subringMembership W.J) x ≤ ((leCeilPrimes W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast logBound_17)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hNeInProof ha hk
    obtain ⟨hc, h1, h2⟩ := powBoundInProof_135 hJImpl hP
    obtain ⟨hCNImpl, hζ⟩ := measurableSetInProof_35 P h1 h2
    have coreInProof : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := evalEvalInProof_14 hNeInProof a ha k (P : ℕ) (A.res P) (subringMembership W.J) W.Λ (𝒥 P h1 h2) ((leCeilPrimes W.b W.J : ℕ) : ℝ) hCNImpl hη.1 hη.2
      hl coreInProof
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.powBoundInProof_9; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((leCeilPrimes W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have hdivImpl : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((leCeilPrimes W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((leCeilPrimes W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.subringMembershipCard_4 k (∑ q, (a q : ℝ)) = subringMembership W.J * (n * zilberPinkHeightsIdentity W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((leCeilPrimes W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hdivImpl) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.hLe_6.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hLogIdentity_12 : (20 : ℝ) ≤ Real.log W.J := by linarith
    have hPowLeJ_8 : Real.log W.J ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.hBBound; omega)) hB.hPowLeJ
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := rangeBoundSqNonneg (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := cardNonneg_9 n k (Real.log W.J) W.J ((leCeilPrimes W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (zilberPinkHeightsIdentity W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) hLogIdentity_12 hB.powBoundInProof_9 hPowLeJ_8 hL.le logBound_17 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end Arithmetic.E.PairMemDomUpperData
