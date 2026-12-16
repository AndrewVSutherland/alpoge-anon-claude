module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.PNeNatDegree
public import P.EffectiveFunctionFields.IntegralPointCorollaries.SumLeAdd
public import P.EffectiveFunctionFields.IntegralPointCorollaries.SubLeFinrank

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

private theorem wLeAdd {W H M K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (h : W - 1 ≤ (405 * H + 400 * W + 450) / (10 ^ 4 * K + 1) + M) : W ≤ H / K + 2 * M + 10 := by
  have hK0 : 0 < K := by linarith
  have hD : 0 < 10 ^ 4 * K + 1 := by positivity
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD] at h
  set U := H / K with hU
  have hHUImpl : H = U * K := by rw [hU, div_mul_cancel₀ _ hK0.ne']
  have hU0Impl : 0 ≤ U := div_nonneg hH hK0.le
  rw [hHUImpl] at h
  have hpos : 0 < 10 ^ 4 * K - 399 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_nonneg hU0Impl (sub_nonneg.2 hK), mul_nonneg hM (sub_nonneg.2 hK)]

theorem errHcard : LiftCondition_232 := by
  intro hloc _ hHEqEval N Q err hSLeUniv k F _ _ a b c T hQ hc hΔ hT hcard
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 10 ^ 4 * (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hQ hcard
  set T' : Set ((Unit ⊕ Fin 4 → F) × (Unit → Unit ⊕ Fin 4 → F)) :=
    (fun p : F × F => (elimInProof_70 a p.1 p.2, elimInProof_84 a p.1 p.2)) ''
      {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0} with hT'
  have isLeftInProof_7 : ∀ q ∈ T', EndCondition mvPolynomialInProof_623 (corollariesIntegral_2 a b c) q.1 q.2 := by
    rintro _ ⟨p, ⟨hpT, -, hy, -⟩, rfl⟩
    exact endConditionMvPolynomial_2 c (hT p hpT).1 hy
  have hdenseImpl : OverValuationCondition_2 (N g) T' := by
    intro H hH hdegImpl
    obtain ⟨P, hP0, hPdeg, hEvalEqAeval_2⟩ := pNeNatDegree_5 H hH
    have hle : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) ≤ ((2 * N g + 20 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * P.natDegree + 20 ≤ 2 * N g + 20)
    obtain ⟨p, hpT, hPp, hx, hy, hdy, hx1, hy1⟩ :=
      evalNePow_2 hP0 (fun p hp => (hT p hp).1) (hle.trans_lt hcard)
    refine ⟨_, ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩, ?_⟩
    have hcomp : elimInProof_70 a p.1 p.2 ∘ Sum.inl = fun _ => p.1 := rfl
    rw [hcomp, ← hEvalEqAeval_2]
    exact hPp
  have hCard : Fintype.card (Fin 5 ⊕ Unit ⊕ Fin 4) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hg]
    omega
  obtain ⟨q, hExpEqExpLeExp_6, finsuppSingle_53⟩ := hSLeUniv g (Fin 5) Unit (Fin 4) mvPolynomialInProof_623 hCard
    (boundedDegreeMvPolynomial_45 (by omega)) F hQ (corollariesIntegral_2 a b c) T' isLeftInProof_7 hdenseImpl
  obtain ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩ := hExpEqExpLeExp_6
  refine ⟨p, hpT, ?_⟩
  have hPolynomialMembership := (hT p hpT).1
  have derivationInProof_133 := subLeFinrank hloc hc hΔ hPolynomialMembership hx hy hdy hx1 hy1
    (fun w h6Impl algebraMapInProof_149 ha hb hD => (hT p hpT).2 w h6Impl algebraMapInProof_149 ha hb hD) finsuppSingle_53
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by linarith
  have hl : ∀ z : F, logHeight₁ z = finrank ℚ F * ht z := fun z => by
    rw [ht, mul_div_cancel₀ _ hd0Impl.ne']
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) hd0Impl.le
  have hsum := sumLeAdd_8 a b c p.1 p.2
  have hxy := (hHEqEval F a b p.1 p.2 hPolynomialMembership hΔ).1
  simp only [hl, ← Finset.mul_sum] at derivationInProof_133
  set S := ∑ j, ht (corollariesIntegral_2 a b c j) + ∑ l, ht (elimInProof_70 a p.1 p.2 l) with hS
  set e := err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) with he
  set M := max 0 e with hM
  have hM0Impl : 0 ≤ M := le_max_left _ _
  have hed : e / finrank ℚ F ≤ M := (div_le_div_of_nonneg_right (le_max_right 0 e) hd0Impl.le).trans
    (div_le_self hM0Impl hd1Impl)
  have hE : (1 / ((g : ℝ) + 1) * (finrank ℚ F * ∑ j, ht (corollariesIntegral_2 a b c j) +
      finrank ℚ F * ∑ l, ht (elimInProof_70 a p.1 p.2 l)) + e) / finrank ℚ F = S / ((g : ℝ) + 1) + e / finrank ℚ F := by
    rw [hS]
    field_simp
  rw [hE] at derivationInProof_133
  have hToNatIdentity : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by
    rw [hg]
    push_cast
    ring
  have hSLeMul : S ≤ 405 * (ht a + ht b + ht c) + 400 * logHeightFinrank_2 a b p.1 + 450 := by
    nlinarith [hnn a, hnn b, hnn c, hnn p.1, hnn p.2]
  have hGPos : 0 < (g : ℝ) + 1 := by positivity
  have hmainImpl : logHeightFinrank_2 a b p.1 - 1 ≤
      (405 * (ht a + ht b + ht c) + 400 * logHeightFinrank_2 a b p.1 + 450) / (10 ^ 4 * ((k : ℝ) + 1) + 1) + M := by
    rw [← hToNatIdentity]
    calc logHeightFinrank_2 a b p.1 - 1 ≤ S / ((g : ℝ) + 1) + e / finrank ℚ F := derivationInProof_133
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hSLeMul hGPos.le) hed
  have hfin := wLeAdd (add_nonneg (add_nonneg (hnn a) (hnn b)) (hnn c)) hM0Impl
    (by have := k.cast_nonneg (α := ℝ); linarith) hmainImpl
  rwa [hM, he, hg] at hfin

end Corollaries.Integral
