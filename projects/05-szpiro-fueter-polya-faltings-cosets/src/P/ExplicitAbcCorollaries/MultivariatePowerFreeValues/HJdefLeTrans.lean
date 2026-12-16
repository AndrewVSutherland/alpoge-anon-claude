module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial Finset Filter Real

private theorem mulBoundInProof_138 (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
    (hr : f.natDegree ≤ r) (E : Finset ℤ)
    (hE : ∀ m ∈ E, ∃ i < J, f.eval (m + (i : ℤ)) = 0) : #E ≤ r * J := by
  classical
  calc #E ≤ #((f.roots.toFinset ×ˢ range J).image (fun q => q.1 - (q.2 : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨i, hi, h0⟩ := hE m hm
        rw [mem_image]
        refine ⟨(m + i, i), ?_, by ring⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ r * J := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hr)

theorem hJdefLeTrans : CorollariesCondition_91 := by
  classical
  intro separableInProof_20 argumentInProof_19 cardCondition_62 r A η δ hη hδ
  obtain ⟨j₀, hMulLeAdd⟩ := cardCondition_62 r A η hη
  set J : ℕ := ⌈3 * (j₀ : ℝ) / δ⌉₊ + 1 with hJdef
  refine ⟨⌈9 * (r : ℝ) / δ⌉₊ + 1, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hMulLeAdd J
  have hz1Impl : 1 ≤ z := le_trans (Nat.le_add_left _ _) hz
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hz1Impl
  have hIdealEqBy : (0 : ℝ) < J := by rw [hJdef]; positivity
  have hJ1 : (1 : ℝ) ≤ J := by
    rw [hJdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈3 * (j₀ : ℝ) / δ⌉₊]
  have h9Impl : 9 * (r : ℝ) ≤ z * δ := by
    have hc : ⌈9 * (r : ℝ) / δ⌉₊ ≤ z := by omega
    exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (by exact_mod_cast hc))
  have h3 : 3 * (j₀ : ℝ) ≤ J * δ := by
    refine (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans ?_)
    rw [hJdef]; push_cast; linarith
  have logHeightLeFinrank : ∀ᶠ X in atTop, X₁ ≤ X ∧ (J : ℝ) ≤ X ∧ (z : ℝ) ≤ X ^ (η / 2) ∧
      (j₀ : ℝ) + r * J ≤ δ * X ^ η / 3 := by
    refine (eventually_ge_atTop X₁).and ((eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and ?_))
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (3 * ((j₀ : ℝ) + r * J) / δ)]
      with X hX
    rw [div_le_iff₀ hδ] at hX
    linarith
  obtain ⟨X₀, hValuationIdentity_3⟩ := eventually_atTop.1 logHeightLeFinrank
  refine ⟨X₀, fun X hX f u v D a H hf hdegImpl hcoefImpl hrootsInProof_8 ha haHImpl hH => ?_⟩
  obtain ⟨hHzpos_2, hLogLeAbcStatement, maxNonnegative_9, hRatFuncEqHahnSeries⟩ := hValuationIdentity_3 X hX
  have hClosedBallMembership : 0 < X := by linarith
  have hCastNonnegIdentity_8 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hUnderIdentity : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add hClosedBallMembership]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle maxNonnegative_9 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hSdef
  have h1 := separableInProof_20 f u v D hrootsInProof_8 a H z hz1Impl
  have hCardEqCardLe : #{m ∈ Ioc (a - ((J * 1 : ℕ) : ℤ)) (a + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply mulBoundInProof_138 f hf r J hdegImpl
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have hScIdentity_5 : (((a - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have hLtOfLtOfLeIdentity_2 : (m : ℝ) ≤ ((a + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at hScIdentity_5 hLtOfLtOfLeIdentity_2
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have hcountImpl := hX₁ X hHzpos_2 f u v D m hf hdegImpl hcoefImpl hrootsInProof_8 habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans hcountImpl)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨hIMemRange, hiS⟩ := hi
      rw [hSdef, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, hpD, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using hIMemRange, p, hp, hUnderIdentity p hHp, hpD, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have hAddBound_18 := argumentInProof_19 S a H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    hAddBound_18.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hCardEqCardLe) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have hSLeMul : (#S : ℝ) ≤ 2 * δ * H / 3 := by
    have hk : (J : ℝ) * #S ≤ J * (2 * δ * H / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 hCastNonnegIdentity_8, mul_le_mul_of_nonneg_left hRatFuncEqHahnSeries hIdealEqBy.le,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hδ.le hIdealEqBy.le)]
    exact le_of_mul_le_mul_left hk hIdealEqBy
  have hmid : 3 * (f.natDegree : ℝ) * H / z ≤ δ * H / 3 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    have hd : (f.natDegree : ℝ) ≤ r := by exact_mod_cast hdegImpl
    nlinarith [mul_le_mul_of_nonneg_right hd hCastNonnegIdentity_8, mul_le_mul_of_nonneg_right h9Impl hCastNonnegIdentity_8]
  have hsub : {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆
      {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
        (p : ℤ) ^ 2 ∣ f.eval m} ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨hmI, p, hp, hPowEqPolynomial_2, hpD, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [mem_filter]
      exact ⟨hmI, p, hp, hPowEqPolynomial_2, hpz, fun h => hpD (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [hSdef, mem_filter]
      exact ⟨hmI, p, hp, hPowEqPolynomial_2, not_le.1 hpz, hpD, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  exact hc.trans (by linarith)

end Corollaries
