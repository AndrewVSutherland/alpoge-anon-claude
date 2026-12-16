module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical

private theorem powBoundInProof_1638 {m : ℤ → ℝ} (hm : Monotone m) {lo ρ : ℝ}
    (hLoBound_4 : ∀ l, lo ≤ m l) (hρ : 0 < ρ) (G : Finset ℤ) (hG : ∀ l ∈ G, m l ≤ ρ * m (l + 5))
    (hspImpl : ∀ x ∈ G, ∀ y ∈ G, x < y → x + 5 ≤ y) :
    ∀ b, (∀ x ∈ G, x + 5 ≤ b) → lo * (1 / ρ) ^ #G ≤ m b := by
  induction G using Finset.induction_on_max with
  | empty => intro b _; simpa using hLoBound_4 b
  | insert a s hasImpl ih =>
    intro b hb
    have hasDerivAtGtSingle : a ∉ s := fun h => lt_irrefl a (hasImpl a h)
    rw [Finset.card_insert_of_notMem hasDerivAtGtSingle, pow_succ, ← mul_assoc]
    have h1 : lo * (1 / ρ) ^ #s ≤ m a := by
      refine ih (fun l hl => hG l (Finset.mem_insert_of_mem hl))
        (fun x hx y hy => hspImpl x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) a
        (fun x hx => hspImpl x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (hasImpl x hx))
    have h2 : m a ≤ ρ * m (a + 5) := hG a (Finset.mem_insert_self a s)
    have h3 : m (a + 5) ≤ m b := hm (hb a (Finset.mem_insert_self a s))
    have h4 : m a * (1 / ρ) ≤ m (a + 5) := by
      rw [mul_one_div, div_le_iff₀ hρ]; linarith
    calc lo * (1 / ρ) ^ #s * (1 / ρ) ≤ m a * (1 / ρ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ m b := h4.trans h3

private theorem logBound_686 {m : ℤ → ℝ} (hm : Monotone m) {lo hi ρ : ℝ} (hlo : 0 < lo)
    (hLoBound_4 : ∀ l, lo ≤ m l) (hHiBound : ∀ l, m l ≤ hi) (hρ : 0 < ρ) (F : Finset ℤ)
    (hF : ∀ l ∈ F, m l ≤ ρ * m (l + 5)) : (#F : ℝ) * Real.log (1 / ρ) ≤ 5 * Real.log (hi / lo) := by
  have hhi : 0 < hi := hlo.trans_le ((hLoBound_4 0).trans (hHiBound 0))
  have hMap_294 : ∀ r : ℤ, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ) ≤ Real.log (hi / lo) := by
    intro r
    set G := F.filter fun l => l % 5 = r
    obtain ⟨M, hM⟩ := G.bddAbove
    have key := powBoundInProof_1638 hm hLoBound_4 hρ G
      (fun l hl => hF l (Finset.mem_filter.1 hl).1)
      (fun x hx y hy hxy => by
        have := (Finset.mem_filter.1 hx).2
        have := (Finset.mem_filter.1 hy).2
        omega)
      (M + 5) (fun x hx => by have := hM hx; omega)
    have hle : lo * (1 / ρ) ^ #G ≤ hi := key.trans (hHiBound _)
    have hpos : 0 < lo * (1 / ρ) ^ #G := by positivity
    have := Real.log_le_log hpos hle
    rw [Real.log_mul hlo.ne' (by positivity), Real.log_pow] at this
    rw [Real.log_div hhi.ne' hlo.ne']
    linarith
  have hcard : #F = ∑ r ∈ Finset.Ico (0 : ℤ) 5, #(F.filter fun l => l % 5 = r) :=
    Finset.card_eq_sum_card_fiberwise fun l _ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]; omega
  rw [hcard, Nat.cast_sum, Finset.sum_mul]
  calc ∑ r ∈ Finset.Ico (0 : ℤ) 5, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ)
      ≤ ∑ _r ∈ Finset.Ico (0 : ℤ) 5, Real.log (hi / lo) := Finset.sum_le_sum fun r _ => hMap_294 r
    _ = 5 * Real.log (hi / lo) := by simp

private theorem clogStrictBound {d d' : ℝ} (hd' : 0 < d') (h : d' ≤ d / 2) :
    Int.clog 2 d' < Int.clog 2 d := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  have hd : d ≤ ((2 : ℕ) : ℝ) ^ Int.clog 2 d := Int.self_le_zpow_clog h2 d
  have : d' ≤ ((2 : ℕ) : ℝ) ^ (Int.clog 2 d - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]
    push_cast at hd ⊢
    linarith
  have := (Int.le_zpow_iff_clog_le h2 hd').mp this
  omega

private theorem minBound {t : ℝ} (h0 : 0 ≤ t) (h6Impl : t ≤ 6) :
    ((min ⌊t⌋₊ 5 : ℕ) : ℝ) ≤ t ∧ t ≤ ((min ⌊t⌋₊ 5 : ℕ) : ℝ) + 1 := by
  have hf : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hf' : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  rcases le_total ⌊t⌋₊ 5 with h | h
  · rw [min_eq_left h]; exact ⟨hf, hf'.le⟩
  · rw [min_eq_right h]
    have : (5 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h
    push_cast
    constructor <;> linarith

private theorem powBoundInProof_1310 {δ u v w₀ : ℝ} (hδ : 0 < δ) (h1 : 0 ≤ (u - w₀) * 6 / δ)
    (h2 : (u - w₀) * 6 / δ ≤ 6) (h3 : 0 ≤ (v - w₀) * 6 / δ) (h4 : (v - w₀) * 6 / δ ≤ 6)
    (he : min ⌊(u - w₀) * 6 / δ⌋₊ 5 = min ⌊(v - w₀) * 6 / δ⌋₊ 5) : (u - v) ^ 2 ≤ δ ^ 2 / 36 := by
  obtain ⟨a1, a2⟩ := minBound h1 h2
  obtain ⟨b1Impl, b2Impl⟩ := minBound h3 h4
  rw [he] at a1 a2
  have k1Impl : (u - w₀) * 6 / δ - (v - w₀) * 6 / δ = (u - v) * 6 / δ := by ring
  have k2Impl : |(u - v) * 6 / δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_one hδ] at k2Impl
  have k4 : 0 ≤ |u - v| := abs_nonneg _
  rw [← sq_abs]
  nlinarith

private theorem powBoundInProof_1369 (S : Finset ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ a ∈ S, (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D) : (#S : ℝ) ≤ 36 ^ D := by
  induction hn : #S using Nat.strong_induction_on generalizing S D with
  | _ n ih =>
  subst hn
  rcases le_or_gt #S 1 with h1 | h1
  · calc (#S : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ 36 ^ D := Real.one_le_rpow (by norm_num) hD
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  obtain ⟨natDegreeEqEval, hpq, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun z => ‖z.1 - z.2‖) ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
  have hp : natDegreeEqEval.1 ∈ S := (mem_product.mp hpq).1
  have hq : natDegreeEqEval.2 ∈ S := (mem_product.mp hpq).2
  set δ := ‖natDegreeEqEval.1 - natDegreeEqEval.2‖ with hδ
  have hle : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ δ := fun a ha b hb => hmax (a, b) (mem_product.mpr ⟨ha, hb⟩)
  have hValuationEqZeroLtIff : 0 < δ := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hle x hx y hy)
  have signIdentity : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ δ / 2 ≤ ‖a - b‖ := by
    intro a ha
    have htriImpl : δ ≤ ‖a - natDegreeEqEval.1‖ + ‖a - natDegreeEqEval.2‖ := by
      calc δ = ‖(a - natDegreeEqEval.2) - (a - natDegreeEqEval.1)‖ := by rw [hδ]; congr 1; ring
        _ ≤ ‖a - natDegreeEqEval.2‖ + ‖a - natDegreeEqEval.1‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    by_cases h : δ / 2 ≤ ‖a - natDegreeEqEval.1‖
    · refine ⟨natDegreeEqEval.1, hp, ?_, h⟩
      intro he
      rw [he, sub_self, norm_zero] at h
      linarith
    · refine ⟨natDegreeEqEval.2, hq, ?_, by linarith⟩
      intro he
      rw [he, sub_self, norm_zero, add_zero] at htriImpl
      linarith
  have hD1 : 0 ≤ D - 1 := by
    obtain ⟨b, hb, hba, -⟩ := signIdentity x hx
    have h3 : 1 ≤ #((S.erase x).image fun b => Int.clog 2 ‖x - b‖) :=
      card_pos.mpr ⟨_, mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩⟩
    have h4 := hS x hx
    have h5 : (1 : ℝ) ≤ (#((S.erase x).image fun b => Int.clog 2 ‖x - b‖) : ℝ) := by exact_mod_cast h3
    linarith
  obtain ⟨x₀, hSliceEqHmemS, hx₀⟩ := Finset.exists_min_image S (fun z => z.re) ⟨x, hx⟩
  obtain ⟨y₀, hByIdentity_156, hy₀⟩ := Finset.exists_min_image S (fun z => z.im) ⟨x, hx⟩
  set cell : ℂ → ℕ × ℕ :=
    fun z => (min ⌊(z.re - x₀.re) * 6 / δ⌋₊ 5, min ⌊(z.im - y₀.im) * 6 / δ⌋₊ 5) with hcell
  have hreImpl : ∀ a ∈ S, 0 ≤ (a.re - x₀.re) * 6 / δ ∧ (a.re - x₀.re) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.re - x₀.re := sub_nonneg.mpr (hx₀ a ha)
    have h1 : a.re - x₀.re ≤ δ := by
      have := Complex.abs_re_le_norm (a - x₀)
      rw [Complex.sub_re] at this
      linarith [le_abs_self (a.re - x₀.re), hle a ha x₀ hSliceEqHmemS]
    exact ⟨by positivity, by rw [div_le_iff₀ hValuationEqZeroLtIff]; linarith⟩
  have himImpl : ∀ a ∈ S, 0 ≤ (a.im - y₀.im) * 6 / δ ∧ (a.im - y₀.im) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.im - y₀.im := sub_nonneg.mpr (hy₀ a ha)
    have h1 : a.im - y₀.im ≤ δ := by
      have := Complex.abs_im_le_norm (a - y₀)
      rw [Complex.sub_im] at this
      linarith [le_abs_self (a.im - y₀.im), hle a ha y₀ hByIdentity_156]
    exact ⟨by positivity, by rw [div_le_iff₀ hValuationEqZeroLtIff]; linarith⟩
  have hValuationIff : ∀ a ∈ S, ∀ b ∈ S, cell a = cell b → ‖a - b‖ ≤ δ / 4 := by
    intro a ha b hb he
    simp only [hcell, Prod.mk.injEq] at he
    have hr := powBoundInProof_1310 hValuationEqZeroLtIff (hreImpl a ha).1 (hreImpl a ha).2 (hreImpl b hb).1 (hreImpl b hb).2 he.1
    have hi := powBoundInProof_1310 hValuationEqZeroLtIff (himImpl a ha).1 (himImpl a ha).2 (himImpl b hb).1 (himImpl b hb).2 he.2
    have hn : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [← not_lt]
    intro hc
    nlinarith [norm_nonneg (a - b)]
  have hstepImpl : ∀ c, ∀ a ∈ S.filter (fun z => cell z = c),
      (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D - 1 := by
    intro c a haTImpl
    have ha : a ∈ S := (mem_filter.mp haTImpl).1
    obtain ⟨b, hb, hba, hfarImpl⟩ := signIdentity a ha
    have hElimMembership : Int.clog 2 ‖a - b‖ ∈ (S.erase a).image fun b => Int.clog 2 ‖a - b‖ :=
      mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩
    have hsub : (((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) ⊆
        ((S.erase a).image fun b => Int.clog 2 ‖a - b‖).erase (Int.clog 2 ‖a - b‖) := by
      intro k hk
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hk
      obtain ⟨hMemEraseHa_2, hMemEraseHa⟩ := mem_erase.mp ha'
      obtain ⟨hGerm_2, hCoeffDistinct⟩ := mem_filter.mp hMemEraseHa
      refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨a', mem_erase.mpr ⟨hMemEraseHa_2, hGerm_2⟩, rfl⟩⟩
      have hpos : 0 < ‖a - a'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hMemEraseHa_2))
      have hclImpl : ‖a - a'‖ ≤ δ / 4 := hValuationIff a ha a' hGerm_2 ((mem_filter.mp haTImpl).2.trans hCoeffDistinct.symm)
      exact (clogStrictBound hpos (by linarith)).ne
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hElimMembership] at h1
    have h2 := hS a ha
    have h3 : 1 ≤ #((S.erase a).image fun b => Int.clog 2 ‖a - b‖) := card_pos.mpr ⟨_, hElimMembership⟩
    have h4 : (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤
        (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub h3]; exact_mod_cast h1
    linarith
  have hFilterEqBy_15 : ∀ c, (#(S.filter (fun z => cell z = c)) : ℝ) ≤ 36 ^ (D - 1) := by
    intro c
    have hlt : #(S.filter (fun z => cell z = c)) < #S := by
      apply card_lt_card
      rw [Finset.filter_ssubset]
      by_cases h : cell natDegreeEqEval.1 = c
      · refine ⟨natDegreeEqEval.2, hq, fun h' => ?_⟩
        have := hValuationIff natDegreeEqEval.1 hp natDegreeEqEval.2 hq (h.trans h'.symm)
        linarith
      · exact ⟨natDegreeEqEval.1, hp, h⟩
    exact ih _ hlt _ (D - 1) hD1 (hstepImpl c) rfl
  have hmaps : Set.MapsTo cell ↑S ↑(range 6 ×ˢ range 6) := by
    intro z _
    rw [mem_coe, mem_product, mem_range, mem_range]
    exact ⟨(min_le_right _ _).trans_lt (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ c ∈ range 6 ×ˢ range 6, (#(S.filter (fun z => cell z = c)) : ℝ)
      ≤ ∑ _c ∈ range 6 ×ˢ range 6, (36 : ℝ) ^ (D - 1) := sum_le_sum fun c _ => hFilterEqBy_15 c
    _ = 36 ^ D := by
      rw [sum_const, card_product, card_range, nsmul_eq_mul, Real.rpow_sub_one (by norm_num : (36 : ℝ) ≠ 0)]
      push_cast
      ring

private theorem sumBound_132 {X : Finset ℂ} {ν : ℂ → ℝ} (hν : ∀ y ∈ X, 0 ≤ ν y) {x x' : ℂ} {r R : ℝ}
    (h₁ : 2 * r < ‖x - x'‖) (h₂ : ‖x - x'‖ + r ≤ R) :
    (∑ y ∈ X with ‖y - x‖ ≤ r, ν y) + (∑ y ∈ X with ‖y - x'‖ ≤ r, ν y) ≤ ∑ y ∈ X with ‖y - x‖ ≤ R, ν y := by
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_filter] at hy ⊢
      rcases hy with ⟨distInProof_15, hy⟩ | ⟨distInProof_15, hy⟩
      · exact ⟨distInProof_15, by linarith [norm_nonneg (x - x')]⟩
      · refine ⟨distInProof_15, ?_⟩
        calc ‖y - x‖ = ‖(y - x') + (x' - x)‖ := by congr 1; ring
          _ ≤ ‖y - x'‖ + ‖x' - x‖ := norm_add_le _ _
          _ ≤ R := by rw [norm_sub_rev x' x]; linarith
    · intro y hy _
      exact hν y (Finset.mem_filter.1 hy).1
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    have : ‖x - x'‖ ≤ ‖y - x'‖ + ‖y - x‖ := by
      calc ‖x - x'‖ = ‖(y - x') - (y - x)‖ := by congr 1; ring
        _ ≤ ‖y - x'‖ + ‖y - x‖ := norm_sub_le _ _
    linarith [hy.2, hy'.2]

private theorem asLtMul {θ As clogInProof_4 SubmoduleCompletionIterateCondition clogInProof_3 BsImpl finrankZModSubmodule CharZeroGeneralTypeCondition clogInProof_2 : ℝ} (hθ : 0 < θ) (hIcoMembership : θ < 1 / 4)
    (hAs : 0 ≤ As) (hValueNonneg_136 : 0 ≤ clogInProof_4) (hBs : 0 ≤ BsImpl) (hValueNonneg_70 : 0 ≤ finrankZModSubmodule) (hA : As + clogInProof_4 ≤ SubmoduleCompletionIterateCondition) (hA' : As + clogInProof_4 ≤ clogInProof_3)
    (hB : BsImpl + finrankZModSubmodule ≤ CharZeroGeneralTypeCondition) (hB' : BsImpl + finrankZModSubmodule ≤ clogInProof_2) (ha : (1 - θ) * SubmoduleCompletionIterateCondition < As ∨ (1 - θ) * CharZeroGeneralTypeCondition < BsImpl)
    (ha' : (1 - θ) * clogInProof_3 < clogInProof_4 ∨ (1 - θ) * clogInProof_2 < finrankZModSubmodule) : As < 2 * θ * SubmoduleCompletionIterateCondition ∨ BsImpl < 2 * θ * CharZeroGeneralTypeCondition := by
  have hOneLeExp : 0 < 1 - θ := by linarith
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · exfalso
    have e₁ : (1 - θ) * (As + clogInProof_4) ≤ (1 - θ) * SubmoduleCompletionIterateCondition := mul_le_mul_of_nonneg_left hA hOneLeExp.le
    have e₂ : (1 - θ) * (As + clogInProof_4) ≤ (1 - θ) * clogInProof_3 := mul_le_mul_of_nonneg_left hA' hOneLeExp.le
    have e₃ : θ * (As + clogInProof_4) ≤ (As + clogInProof_4) / 4 := by nlinarith
    nlinarith
  · right
    have hDivLeOneIdentity : 0 ≤ clogInProof_2 := by linarith
    have e₁ : BsImpl < θ * clogInProof_2 := by linarith
    have e₂ : θ * clogInProof_2 ≤ clogInProof_2 / 4 := by nlinarith
    have e₃ : clogInProof_2 < 2 * CharZeroGeneralTypeCondition := by linarith
    have e₄ : θ * clogInProof_2 < θ * (2 * CharZeroGeneralTypeCondition) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · left
    have hClog_3 : 0 ≤ clogInProof_3 := by linarith
    have e₁ : As < θ * clogInProof_3 := by linarith
    have e₂ : θ * clogInProof_3 ≤ clogInProof_3 / 4 := by nlinarith
    have e₃ : clogInProof_3 < 2 * SubmoduleCompletionIterateCondition := by linarith
    have e₄ : θ * clogInProof_3 < θ * (2 * SubmoduleCompletionIterateCondition) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · exfalso
    have e₁ : (1 - θ) * (BsImpl + finrankZModSubmodule) ≤ (1 - θ) * CharZeroGeneralTypeCondition := mul_le_mul_of_nonneg_left hB hOneLeExp.le
    have e₂ : (1 - θ) * (BsImpl + finrankZModSubmodule) ≤ (1 - θ) * clogInProof_2 := mul_le_mul_of_nonneg_left hB' hOneLeExp.le
    have e₃ : θ * (BsImpl + finrankZModSubmodule) ≤ (BsImpl + finrankZModSubmodule) / 4 := by nlinarith
    nlinarith

private theorem monotoneGtSum {X : Finset ℂ} {ν : ℂ → ℝ} {lo : ℝ} (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y)
    (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) (k : ℤ) :
    Monotone (fun l : ℤ => ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, lo ≤ ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y ≤ 1) := by
  have h0 : ∀ y ∈ X, 0 ≤ ν y := fun y hy => hlo.le.trans (hν y hy)
  refine ⟨fun l l' hll => ?_, fun l => ?_, fun l => ?_⟩
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · intro y hy _
      exact h0 y (Finset.mem_filter.1 hy).1
  · calc lo ≤ ν x := hν x hx
      _ ≤ _ := Finset.single_le_sum (f := ν) (fun y hy => h0 y (Finset.mem_filter.1 hy).1)
          (Finset.mem_filter.2 ⟨hx, by simp only [sub_self, norm_zero]; positivity⟩)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y hy _ => h0 y hy)).trans hs

private theorem ncardLeLog_3 {X : Finset ℂ} {ν : ℂ → ℝ} {θ lo : ℝ} (hIcoMembership : θ < 1)
    (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y) (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) :
    ((sizesInProof X ν θ x).ncard : ℝ) * θ ≤ 5 * Real.log (1 / lo) := by
  obtain ⟨hmono, hLoBound_4, hHiBound⟩ := monotoneGtSum hlo hν hs hx 0
  have hOneLeLo : lo ≤ 1 := (hLoBound_4 0).trans (hHiBound 0)
  have differentiableOnEqExp : 0 ≤ Real.log (1 / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  by_cases hfin : (sizesInProof X ν θ x).Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    have key := logBound_686 hmono hlo hLoBound_4 hHiBound (ρ := 1 - θ) (by linarith)
      hfin.toFinset (fun l hl => by
        rw [Set.Finite.mem_toFinset] at hl
        simp only [sizesInProof, Set.mem_ofPred_eq] at hl
        simpa only [add_zero] using hl)
    have hLogEqBy_267 : θ ≤ Real.log (1 / (1 - θ)) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - θ by linarith)]
    calc (#hfin.toFinset : ℝ) * θ ≤ #hfin.toFinset * Real.log (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hLogEqBy_267 (Nat.cast_nonneg _)
      _ ≤ 5 * Real.log (1 / lo) := key
  · rw [Set.Infinite.ncard hfin]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem inlInrLog_2 : NcardLogCondition_2 := by
  intro θ N X₁ X₂ ν₁ ν₂ hθ hIcoMembership hN hν₁ hν₂ hs₁ hs₂
  have inlInr : (0 : ℝ) < N := by exact_mod_cast hN
  have hClog : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hLogEqLogLeLog_3 : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  have hLogIdentity_24 : Real.log (1 / (1 / (N : ℝ))) = Real.log N := by rw [one_div_one_div]
  have hLogLePow_20 : Real.log (1 / (1 / (N : ℝ) ^ 2)) = 2 * Real.log N := by
    rw [one_div_one_div, Real.log_pow]; norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := ncardLeLog_3 (θ := θ) (by linarith) hClog hν₁ hs₁ hx
    rw [hLogIdentity_24] at this
    rw [le_div_iff₀ hθ]
    linarith
  · have := ncardLeLog_3 (θ := θ) (by linarith) hLogEqLogLeLog_3 hν₂ hs₂ hx
    rw [hLogLePow_20] at this
    rw [le_div_iff₀ hθ]
    linarith
  intro σ c hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hj : ⌊Real.logb 2 ‖c‖⌋ = Int.log 2 ‖c‖ := by exact_mod_cast Real.floor_logb_natCast (b := 2) hc0.le
  set j := ⌊Real.logb 2 ‖c‖⌋ with hJInvEqPow
  have hcj : (2 : ℝ) ^ j ≤ ‖c‖ := by
    rw [hj]; exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) hc0
  have hNormEqBy_7 : ‖c‖ < 2 * (2 : ℝ) ^ j := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) ‖c‖
    push_cast at this
    rw [zpow_add₀ two_ne_zero, zpow_one] at this
    rw [hj]
    linarith
  have hL : 0 < Real.log (1 / (2 * θ)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hD : 0 ≤ 15 * Real.log N / Real.log (1 / (2 * θ)) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN))) hL.le
  apply powBoundInProof_1369 _ _ hD
  intro a ha
  obtain ⟨ha₁, ha₂, hUnivGtGood⟩ : σ - a ∈ X₁ ∧ a * c ∈ X₂ ∧
      j ∉ Set.image2 (· - ·) (sizesInProof X₂ ν₂ θ (a * c)) (sizesInProof X₁ ν₁ θ (σ - a)) := by
    simp only [Finset.mem_filter, Finset.mem_image] at ha
    obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := ha
    exact ⟨by simpa using hy, h₂, h₃⟩
  obtain ⟨mono₁, lo₁, hi₁⟩ := monotoneGtSum hClog hν₁ hs₁ ha₁ (-2)
  obtain ⟨mono₂, lo₂, hi₂⟩ := monotoneGtSum hLogEqLogLeLog_3 hν₂ hs₂ ha₂ (j + -2)
  have hMulEqMulNonneg_16 : ∀ y ∈ X₁, 0 ≤ ν₁ y := fun y hy => hClog.le.trans (hν₁ y hy)
  have hMulEqMulNonneg_24 : ∀ y ∈ X₂, 0 ≤ ν₂ y := fun y hy => hLogEqLogLeLog_3.le.trans (hν₂ y hy)
  set S := ((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    j ∉ Set.image2 (· - ·) (sizesInProof X₂ ν₂ θ (a * c)) (sizesInProof X₁ ν₁ θ (σ - a))) with hS
  let m₁ : ℤ → ℝ := fun l => ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + -2), ν₁ y
  let m₂ : ℤ → ℝ := fun l => ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + (j + -2)), ν₂ y
  set L := (S.erase a).image fun b => Int.clog 2 ‖a - b‖ with hLdef
  have hsub : L ⊆ L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5)) ∪ L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5)) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hba, hbSImpl⟩ := Finset.mem_erase.1 hb
    obtain ⟨hb₁, hb₂, hClog_6⟩ : σ - b ∈ X₁ ∧ b * c ∈ X₂ ∧
        j ∉ Set.image2 (· - ·) (sizesInProof X₂ ν₂ θ (b * c)) (sizesInProof X₁ ν₁ θ (σ - b)) := by
      simp only [hS, Finset.mem_filter, Finset.mem_image] at hbSImpl
      obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := hbSImpl
      exact ⟨by simpa using hy, h₂, h₃⟩
    have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hba))
    set k := Int.clog 2 ‖a - b‖ with hLogHeight_12
    set l := k + -2 with starInProof_9
    have hu : (0 : ℝ) < 2 ^ l := zpow_pos two_pos l
    have hvImpl : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
    have hupImpl : ‖a - b‖ ≤ 4 * (2 : ℝ) ^ l := by
      have := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) ‖a - b‖
      push_cast at this
      rw [← hLogHeight_12, show k = l + 2 by omega, zpow_add₀ two_ne_zero] at this
      linarith
    have hlowImpl : 2 * (2 : ℝ) ^ l < ‖a - b‖ := by
      have := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) hd
      push_cast at this
      rw [← hLogHeight_12, show k - 1 = l + 1 by omega, zpow_add₀ two_ne_zero, zpow_one] at this
      linarith
    have p₅ : (2 : ℝ) ^ (l + 5) = 32 * 2 ^ l := by rw [zpow_add₀ two_ne_zero]; norm_num; ring
    have pj : (2 : ℝ) ^ (l + j) = 2 ^ l * 2 ^ j := zpow_add₀ two_ne_zero l j
    have hPowIdentity_473 : (2 : ℝ) ^ (l + j + 5) = 32 * (2 ^ l * 2 ^ j) := by
      rw [zpow_add₀ two_ne_zero, pj]; norm_num; ring
    have hAuxBnd : ‖(σ - a) - (σ - b)‖ = ‖a - b‖ := by
      rw [show (σ - a) - (σ - b) = b - a by ring, norm_sub_rev]
    have hMatrixConditionIdentity_2 : ‖(σ - b) - (σ - a)‖ = ‖a - b‖ := by rw [show (σ - b) - (σ - a) = a - b by ring]
    have powBoundInProof_14 : ‖a * c - b * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul]
    have hNBound_12 : ‖b * c - a * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul, norm_sub_rev]
    have r₁ : 2 * (2 : ℝ) ^ l < ‖a - b‖ := hlowImpl
    have r₂ : ‖a - b‖ + (2 : ℝ) ^ l ≤ 2 ^ (l + 5) := by rw [p₅]; linarith
    have r₃ : 2 * (2 : ℝ) ^ (l + j) < ‖a - b‖ * ‖c‖ := by
      rw [pj]; nlinarith [mul_le_mul_of_nonneg_left hcj hd.le]
    have r₄ : ‖a - b‖ * ‖c‖ + (2 : ℝ) ^ (l + j) ≤ 2 ^ (l + j + 5) := by
      rw [pj, hPowIdentity_473]
      have : ‖a - b‖ * ‖c‖ ≤ 4 * 2 ^ l * ‖c‖ := mul_le_mul_of_nonneg_right hupImpl hc0.le
      nlinarith
    have hA := sumBound_132 hMulEqMulNonneg_16 (x := σ - a) (x' := σ - b) (hAuxBnd ▸ r₁) (hAuxBnd ▸ r₂)
    have hA' := sumBound_132 hMulEqMulNonneg_16 (x := σ - b) (x' := σ - a) (hMatrixConditionIdentity_2 ▸ r₁) (hMatrixConditionIdentity_2 ▸ r₂)
    have hB := sumBound_132 hMulEqMulNonneg_24 (x := a * c) (x' := b * c) (powBoundInProof_14 ▸ r₃) (powBoundInProof_14 ▸ r₄)
    have hB' := sumBound_132 hMulEqMulNonneg_24 (x := b * c) (x' := a * c) (hNBound_12 ▸ r₃) (hNBound_12 ▸ r₄)
    have hSumStrictBound : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact hUnivGtGood ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have typeB : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact hClog_6 ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have nn : ∀ (X : Finset ℂ) (ν : ℂ → ℝ) (p : ℂ → Prop) [DecidablePred p], (∀ y ∈ X, 0 ≤ ν y) →
        0 ≤ ∑ y ∈ X with p y, ν y := fun X ν p _ h =>
      Finset.sum_nonneg fun y hy => h y (Finset.mem_filter.1 hy).1
    rcases asLtMul hθ hIcoMembership (nn _ _ _ hMulEqMulNonneg_16) (nn _ _ _ hMulEqMulNonneg_16) (nn _ _ _ hMulEqMulNonneg_24) (nn _ _ _ hMulEqMulNonneg_24)
      hA (by linarith) hB (by linarith) hSumStrictBound typeB with h | h
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₁]
      rw [show k + 5 + -2 = l + 5 by omega]
      exact h
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₂]
      rw [show k + 5 + (j + -2) = l + j + 5 by omega, show k + (j + -2) = l + j by omega]
      exact h
  have c₁ := logBound_686 mono₁ hClog lo₁ hi₁ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  have c₂ := logBound_686 mono₂ hLogEqLogLeLog_3 lo₂ hi₂ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  rw [hLogIdentity_24] at c₁
  rw [hLogLePow_20] at c₂
  have hcard : (#L : ℝ) ≤ #(L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) +
      #(L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [le_div_iff₀ hL]
  nlinarith

end Corollaries.SumProduct
