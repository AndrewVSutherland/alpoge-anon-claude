module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3
public import P.DiophantineApplications.RationalDistanceSets.MulHeightEqExp

@[expose] public section

namespace Corollaries.RationalDistanceSets

open NumberField Module Real AbcStatement Corollaries.CharZeroTrdegCondition Corollaries.IsSquareCosphericalTheory

private lemma qDistinct {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}
    {S : Set K} {B M : ℕ} (hB : B < M) (hS : EncardCondition σ S B) {e : Fin M → K}
    (he : Function.Injective e) (triMapIntCastEq : ∀ i, e i ∈ S) : ∃ i, ∀ q : ℚ, e i ≠ q := by
  by_contra! h
  have hmaps : Set.MapsTo e Set.univ
      {z ∈ S | 0 * z * σ z + 1 * z + (-1) * σ z + 0 = 0} := by
    intro i _
    obtain ⟨q, hq⟩ := h i
    refine ⟨triMapIntCastEq i, ?_⟩
    rw [hq, map_ratCast]
    ring
  have hle := (Set.encard_le_encard_of_injOn hmaps he.injOn).trans
    (hS 0 1 (-1) 0 (by simp))
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le] at hle
  omega

private lemma addBound_758 {h J M T r r' D : ℝ} (hh : 0 ≤ h) (hJImpl : 1 ≤ J) (hr : r ≤ M * J)
    (hr' : r' ≤ M * J) (hD : D ≤ 10 * J) (hM : 0 ≤ M) (hT : 136 * (2 * M + 10) ≤ T) :
    1 / T * (h + r + r' + D) ≤ (h + J) / 136 := by
  have hT0Impl : 0 < T := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ hT0Impl (by norm_num)]
  nlinarith

private lemma powLeAdd_52 {m h J s : ℝ} (hm : 10200 ≤ m) (hh : 0 ≤ h) (hJImpl : 0 ≤ J)
    (hs : s ≤ 12 * (2 * m) * (h + J) + (4 * (2 * m) + 1) + h) :
    3 * s / m ^ 2 ≤ (h + J) / 136 + 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg hh hJImpl)]

theorem hPdegNotLe : CorollariesCondition_282 := by
  intro hSiegelEqBy_2 hAevalGtElim_2 spanUniv_33 hOneGt B m t R C hB hm hLogExp naturalInProof_79 K _ _ σ S e J hK hS valuationCondition_94 he triMapIntCastEq
    hJImpl hSubIdentity_4
  obtain ⟨P, hP0, hPdeg, hPe, hCoeffEqBy_9⟩ :=
    hSiegelEqBy_2 (2 * m) (m ^ 2) (by nlinarith) K σ e J hK (by linarith) hSubIdentity_4
  refine ⟨P, hP0, hPdeg, ?_⟩
  by_contra hX
  rw [not_le] at hX
  have heImpl : InjectiveCondition_2 (σ ∘ e) := ⟨σ.injective.comp he.1, fun a => by simpa using he.2 a⟩
  obtain ⟨x, ⟨hxS, hPx, hx⟩, hxe, hexc⟩ := naturalInProof_79 K e (σ ∘ e) _ hK he heImpl hX
  refine hx ⟨hxe, ?_⟩
  obtain ⟨i, hi⟩ := qDistinct hB valuationCondition_94 he.1 triMapIntCastEq
  have oneLeExpExp : encardInProof e ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    calc encardInProof e ≤ ∑ _a : Fin (m ^ 2), J := Finset.sum_le_sum fun a _ => hSubIdentity_4 a
      _ = ((m ^ 2 : ℕ) : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hPolynomialIdentity_9 : encardInProof (σ ∘ e) ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    simpa [encardInProof, corollariesEq] using oneLeExpExp
  have hsq (i : Fin (m ^ 2)) : IsSquare ((x - e i) * σ (x - e i)) := by
    obtain ⟨q, hq⟩ := hS x hxS (e i) (triMapIntCastEq i)
    exact ⟨q, by rw [hq, sq]⟩
  obtain ⟨a, b, c, hab, hac, hbc, hPowIdentity_9⟩ :=
    spanUniv_33 K (m ^ 2) e (σ ∘ e) x (by have := Nat.le_self_pow two_ne_zero m; omega) he hxe
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hhx := valueNonneg_2 x
  have hdisc : log |(discr K : ℝ)| ≤ 10 * J := by linarith [hOneGt K (e i) hK hi, hSubIdentity_4 i]
  have hT : 136 * (2 * ((m ^ 2 : ℕ) : ℝ) + 10) ≤ (t : ℝ) + 1 := by exact_mod_cast hLogExp
  have hHdiscIdentity := addBound_758 hhx hJImpl oneLeExpExp hPolynomialIdentity_9 hdisc (Nat.cast_nonneg _) hT
  have hsmImpl : valuationWithZero e (σ ∘ e) x ≤
      12 * (2 * (m : ℝ)) * (ht x + J) + (4 * (2 * m) + 1) + ht x := by
    have hP := hCoeffEqBy_9 x
    push_cast at hP
    linarith [hAevalGtElim_2 K σ (m ^ 2) e x P hsq hPe hPx]
  have hHPdeg := powLeAdd_52 (by exact_mod_cast hm) hhx (by linarith) hsmImpl
  push_cast at hPowIdentity_9 hHdiscIdentity ⊢
  linarith [Real.log_two_lt_d9]

end Corollaries.RationalDistanceSets
