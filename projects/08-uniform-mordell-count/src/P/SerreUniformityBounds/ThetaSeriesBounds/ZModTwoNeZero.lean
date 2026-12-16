module

public import P.SerreUniformityBounds.ThetaSeriesBounds.IccLeLog

@[expose] public section

namespace Corollaries

open Finset Real CardCondition_26

private def zMod_258 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) : ZMod p :=
  α * (u.1 : ZMod p) * (t.1 : ZMod p) + β * ((u.1 : ZMod p) * (t.2 : ZMod p) +
    (u.2 : ZMod p) * (t.1 : ZMod p)) + γ * (u.2 : ZMod p) * (t.2 : ZMod p)

private lemma zModIdentity_213 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) :
    zMod_258 α β γ u t = zMod_258 α β γ t u := by
  unfold zMod_258; ring

private def zMod_257 {p : ℕ} [Fact p.Prime] (α β γ y : ZMod p) : ZMod p :=
  if β + γ * y = 0 then -β / γ else -(α + β * y) / (β + γ * y)

private lemma injectiveZMod_11 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) : Function.Injective (zMod_257 α β γ) := by
  intro y y' h
  unfold zMod_257 at h
  split_ifs at h with h1 h2 h2
  · have : γ * (y - y') = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hγ
    · exact sub_eq_zero.mp h3
  · exfalso; apply hd
    rw [div_eq_div_iff hγ h2] at h
    linear_combination h
  · exfalso; apply hd
    rw [div_eq_div_iff h1 hγ] at h
    linear_combination -h
  · rw [div_eq_div_iff h1 h2] at h
    have : (α * γ - β ^ 2) * (y - y') = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hd
    · exact sub_eq_zero.mp h3

private lemma zModIdentity_239 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p}
    (hd : α * γ - β ^ 2 ≠ 0) {x₁ x₂ y₁ y₂ : ZMod p} (hx : x₁ ≠ 0) (hy : y₁ ≠ 0)
    (h : α * x₁ * y₁ + β * (x₁ * y₂ + x₂ * y₁) + γ * x₂ * y₂ = 0) :
    x₂ / x₁ = zMod_257 α β γ (y₂ / y₁) := by
  have hx2 : x₂ = x₂ / x₁ * x₁ := (div_mul_cancel₀ x₂ hx).symm
  have hy2 : y₂ = y₂ / y₁ * y₁ := (div_mul_cancel₀ y₂ hy).symm
  generalize x₂ / x₁ = x at hx2 ⊢
  generalize y₂ / y₁ = y at hy2 ⊢
  subst hx2 hy2
  have E : α + β * x + β * y + γ * x * y = 0 := by
    have : x₁ * y₁ * (α + β * x + β * y + γ * x * y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero hx hy)
    · exact h'
  unfold zMod_257
  split_ifs with hb
  · exfalso; apply hd
    have h1 : α + β * y = 0 := by linear_combination E - x * hb
    linear_combination γ * h1 - β * hb
  · rw [eq_div_iff hb]; linear_combination E

private lemma iccLeAdd_9 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  set submoduleInProof_39 := Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M
  have hordle : #submoduleInProof_39 = (2 * N + 1) * (2 * M + 1) := by
    rw [card_product, Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
  have hsub : {z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} ⊆
      ({((0 : ℤ), (0 : ℤ))} ×ˢ submoduleInProof_39) ∪
        ({u ∈ submoduleInProof_39 | u.1 = 0} ×ˢ {t ∈ submoduleInProof_39 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) := by
    rintro ⟨⟨u₁, lamSubmodule⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [submoduleInProof_39, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨⟨hu1, hPlaceIdentity_3⟩, hu2, hMulInvIdentity⟩, ht⟩, h1, h2⟩ := hz
    subst h1
    simp only [submoduleInProof_39, mem_union, mem_product, mem_singleton, mem_filter, mem_Icc, Prod.mk.injEq]
    by_cases hu : lamSubmodule = 0
    · exact Or.inl ⟨by simp [hu], ht⟩
    · right
      have hNeInProof : (lamSubmodule : ZMod p) ≠ 0 :=
        zModNeZero_17 hu (by have := abs_le.mpr ⟨hu2, hMulInvIdentity⟩; omega)
      simp only [zMod_258, Int.cast_zero] at h2
      have h3 : (lamSubmodule : ZMod p) * (β * t₁ + γ * t₂) = 0 := by linear_combination h2
      exact ⟨⟨⟨⟨hu1, hPlaceIdentity_3⟩, hu2, hMulInvIdentity⟩, trivial⟩, ht, (mul_eq_zero.mp h3).resolve_left hNeInProof⟩
  have hA : #{u ∈ submoduleInProof_39 | u.1 = 0} ≤ 2 * M + 1 := by
    have := card_le_card_of_injOn (s := {u ∈ submoduleInProof_39 | u.1 = 0}) Prod.snd
      (t := Icc (-(M : ℤ)) M) (by
        intro u hu
        simp only [submoduleInProof_39, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.2) (by
        rintro ⟨u₁, lamSubmodule⟩ hu ⟨w₁, w₂⟩ hw (h : lamSubmodule = w₂)
        simp only [submoduleInProof_39, coe_filter, Set.mem_ofPred_eq] at hu hw
        rw [hu.2, hw.2, h])
    rw [Int.card_Icc] at this; omega
  have hB : #{t ∈ submoduleInProof_39 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0} ≤ 2 * N + 1 := by
    have := card_le_card_of_injOn (s := {t ∈ submoduleInProof_39 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})
      Prod.fst (t := Icc (-(N : ℤ)) N) (by
        intro u hu
        simp only [submoduleInProof_39, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.1) (by
        rintro ⟨u₁, lamSubmodule⟩ hu ⟨w₁, w₂⟩ hw (h : u₁ = w₁)
        simp only [submoduleInProof_39, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hu hw
        subst h
        by_contra hNeInProof
        have hne' : lamSubmodule - w₂ ≠ 0 := fun h' => hNeInProof (by rw [sub_eq_zero.mp h'])
        have hc := zModNeZero_17 (p := p) hne' (by
          have := abs_le.mpr (⟨by omega, by omega⟩ : -(2 * (M : ℤ)) ≤ lamSubmodule - w₂ ∧ lamSubmodule - w₂ ≤ 2 * M)
          omega)
        apply hc
        have h3 : γ * ((lamSubmodule - w₂ : ℤ) : ZMod p) = 0 := by
          push_cast; linear_combination hu.2 - hw.2
        exact (mul_eq_zero.mp h3).resolve_left hγ)
    rw [Int.card_Icc] at this; omega
  calc #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0}
      ≤ #(({((0 : ℤ), (0 : ℤ))} ×ˢ submoduleInProof_39) ∪
        ({u ∈ submoduleInProof_39 | u.1 = 0} ×ˢ {t ∈ submoduleInProof_39 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})) :=
        card_le_card hsub
    _ ≤ #({((0 : ℤ), (0 : ℤ))} ×ˢ submoduleInProof_39) +
        #({u ∈ submoduleInProof_39 | u.1 = 0} ×ˢ {t ∈ submoduleInProof_39 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) :=
        card_union_le _ _
    _ ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
        rw [card_product, card_singleton, one_mul, hordle, card_product]
        have := Nat.mul_le_mul hA hB
        nlinarith

private lemma iccLeAdd_6 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.2.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  refine le_trans (card_le_card_of_injOn Prod.swap ?_ ?_) (iccLeAdd_9 p α β γ hγ N M hMp)
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.1, by rw [zModIdentity_213]; exact hz.2.2⟩
  · intro z _ w _ h
    exact Prod.swap_injective h

private lemma iccBound_21 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (N M : ℕ) (hNLeP : N < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zMod_258 α β γ z.1 z.2 = 0} ≤
    #{z ∈ ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} := by
  set S := {a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M
  set σ : ℤ × ℤ → ZMod p := fun u => (u.2 : ZMod p) / (u.1 : ZMod p) with hσ
  have hsub : {z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zMod_258 α β γ z.1 z.2 = 0} ⊆
      {z ∈ S ×ˢ S | σ z.1 = zMod_257 α β γ (σ z.2)} := by
    rintro ⟨⟨u₁, lamSubmodule⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨hu1, hu2⟩, ht1Impl, ht2Impl⟩, h1, h2, h3⟩ := hz
    simp only [S, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨hu1, h1⟩, hu2⟩, ⟨ht1Impl, h2⟩, ht2Impl⟩, ?_⟩
    have hx : (u₁ : ZMod p) ≠ 0 :=
      zModNeZero_17 h1 (by have := abs_le.mpr hu1; omega)
    have hy : (t₁ : ZMod p) ≠ 0 :=
      zModNeZero_17 h2 (by have := abs_le.mpr ht1Impl; omega)
    exact zModIdentity_239 hd hx hy h3
  have h2 := mulLeAdd_37 S S σ (fun t => zMod_257 α β γ (σ t))
  have h3 : #{z ∈ S ×ˢ S | zMod_257 α β γ (σ z.1) = zMod_257 α β γ (σ z.2)} =
      #{z ∈ S ×ˢ S | σ z.1 = σ z.2} := by
    congr 1
    exact filter_congr fun z _ => (injectiveZMod_11 hγ hd).eq_iff
  have h4 := card_le_card hsub
  change _ ≤ #{z ∈ S ×ˢ S | σ z.1 = σ z.2}
  omega

private lemma logBound_55 (a b P : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hBNotMemRoots : 4 * b < P) :
    2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) + 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) +
      (4 * (2 * a) * (2 * b) / P + 1) *
        (8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2) ≤
      10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hP : 0 < P := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe_2 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have hale : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have hMulEqLeMulOfOneLeLeft_4 : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have haaImpl : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab (by linarith)
  have hLogEqBy_31 : 0 ≤ log a := log_nonneg ha
  have hLogIdentity_3 : log (2 * a) = log 2 + log a := log_mul two_ne_zero (by linarith)
  have hl2Impl : log 2 < 1 := by have := log_two_lt_d9; linarith
  have hLogEqLogNonneg : 0 < log 2 := log_pos one_lt_two
  have hL0Impl : 0 ≤ 1 + log (2 * a) := by rw [hLogIdentity_3]; linarith
  have hL1Impl : 1 + log (2 * a) ≤ 2 * (1 + log a) := by rw [hLogIdentity_3]; linarith
  have hL2 : (1 + log (2 * a)) ^ 2 ≤ 4 * (1 + log a) ^ 2 := by
    have := pow_le_pow_left₀ hL0Impl hL1Impl 2
    linarith [show (2 * (1 + log a)) ^ 2 = 4 * (1 + log a) ^ 2 by ring]
  have hLe_53 : 1 ≤ (1 + log a) ^ 2 := one_le_pow₀ (by linarith)
  have hY : a * b ≤ a * b * (1 + log a) ^ 2 := le_mul_of_one_le_right (by linarith) hLe_53
  have hLogIdentity_215 : a * b * (1 + log (2 * a)) ^ 2 ≤ a * b * (4 * (1 + log a) ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have e1 : 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) = 32 * (a * b) + 8 * a + 8 * b + 2 := by
    ring
  have e2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 =
      32 * (a * b * (1 + log (2 * a)) ^ 2) + 16 * (a * a) + 8 * a + 1 := by ring
  have t2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 ≤
      153 * (a * b * (1 + log a) ^ 2) := by
    rw [e2]; nlinarith
  have hX : 0 ≤ a * b / P := by positivity
  have hPowBoundIdentity_5 : 4 * (2 * a) * (2 * b) / P = 16 * (a * b / P) := by ring
  have t3Impl := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 16 * (a * b / P) + 1)
  have hXY : 0 ≤ a * b / P * (a * b * (1 + log a) ^ 2) := by positivity
  rw [hPowBoundIdentity_5, e1]
  have e3Impl : 10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 =
      10 ^ 5 * (a * b * (1 + log a) ^ 2) + 10 ^ 5 * (a * b / P * (a * b * (1 + log a) ^ 2)) := by
    ring
  have e4 : (16 * (a * b / P) + 1) * (153 * (a * b * (1 + log a) ^ 2)) =
      2448 * (a * b / P * (a * b * (1 + log a) ^ 2)) + 153 * (a * b * (1 + log a) ^ 2) := by ring
  rw [e3Impl]
  linarith

private lemma iccLeLog_13 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (hBLtP : 4 * B < p) :
    (#{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ))
        ×ˢ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        zMod_258 α β γ z.1 z.2 = 0} : ℝ) ≤
      10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2 := by
  set submoduleInProof_39 := Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
    Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)
  have hsplit : {z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | zMod_258 α β γ z.1 z.2 = 0} ⊆
      ({z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} ∪
        {z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.2.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0}) ∪
        {z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zMod_258 α β γ z.1 z.2 = 0} := by
    intro z hz
    simp only [mem_filter, mem_union] at hz ⊢
    by_cases h1 : z.1.1 = 0
    · exact Or.inl (Or.inl ⟨hz.1, h1, hz.2⟩)
    by_cases h2 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz.1, h2, hz.2⟩)
    exact Or.inr ⟨hz.1, h1, h2, hz.2⟩
  have hcard := (card_le_card hsplit).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have absoluteValueInProof_13 := iccLeAdd_9 p α β γ hγ (2 * A) (2 * B) (by omega)
  have logHeightInProof_8 := iccLeAdd_6 p α β γ hγ (2 * A) (2 * B) (by omega)
  have hPCImpl := iccBound_21 p α β γ hγ hd (2 * A) (2 * B) (by omega)
  have hE := iccLeLog_5 p (2 * A) (2 * B) (by omega)
  have isAdicCompleteIdeal_2 : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
  have cBImpl : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
  have hSubmoduleBound_9 : (#{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zMod_258 α β γ z.1 z.2 = 0} : ℝ) ≤
      (4 * (2 * (A : ℝ)) * (2 * (B : ℝ)) / p + 1) *
        (8 * (2 * (A : ℝ) * (2 * (B : ℝ)) * (1 + log (2 * (A : ℝ))) ^ 2) +
          (2 * (2 * (A : ℝ)) + 1) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).mpr hPCImpl |>.trans hE
    rw [isAdicCompleteIdeal_2, cBImpl] at this
    exact this
  have hSubmoduleBound_8 : (#{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr absoluteValueInProof_13
    push_cast at this ⊢
    exact this
  have hSubmoduleBound_7 : (#{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.2.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr logHeightInProof_8
    push_cast at this ⊢
    exact this
  have hUnivEqHcard : (#{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | zMod_258 α β γ z.1 z.2 = 0} : ℝ) ≤
      #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} +
      #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.2.1 = 0 ∧ zMod_258 α β γ z.1 z.2 = 0} +
      #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zMod_258 α β γ z.1 z.2 = 0} := by
    exact_mod_cast hcard
  have := logBound_55 A B p (by exact_mod_cast hA) (by exact_mod_cast hAB) (by exact_mod_cast hBLtP)
  linarith

private lemma zModEqAdd_20 {p : ℕ} (x y : ZMod p) :
    (![x, y] : Fin 2 → ZMod p) = x • ![1, 0] + y • ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma quadraticMapIdentity {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y : ZMod p) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have haddImpl : ∀ v w, Q (v + w) = Q v + Q w + QuadraticMap.polar Q v w := fun v w => by
    simp only [QuadraticMap.polar]; ring
  rw [zModEqAdd_20, haddImpl, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

private lemma quadraticMapIdentity_3 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y x' y' : ZMod p) :
    QuadraticMap.polar Q ![x, y] ![x', y'] = 2 * Q ![1, 0] * x * x' +
      QuadraticMap.polar Q ![1, 0] ![0, 1] * (x * y' + y * x') + 2 * Q ![0, 1] * y * y' := by
  rw [zModEqAdd_20 x y, zModEqAdd_20 x' y']
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    smul_eq_mul, nsmul_eq_mul]
  rw [QuadraticMap.polar_comm (⇑Q) ![0, 1] ![1, 0]]
  push_cast; ring

private lemma quadraticMapNeZero {p : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (hnd : ∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) (hc : Q ![0, 1] ≠ 0)
    (valueNeZero_38 : (2 : ZMod p) ≠ 0) :
    2 * Q ![1, 0] * (2 * Q ![0, 1]) - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  intro hdisc
  have hvImpl := hnd ![2 * Q ![0, 1], -QuadraticMap.polar Q ![1, 0] ![0, 1]] (fun u => by
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, quadraticMapIdentity_3]
    linear_combination (u 0) * hdisc)
  have h0 := congrFun hvImpl 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact mul_ne_zero valueNeZero_38 hc h0

theorem zModTwoNeZero_2 : PrimeQuadraticFormCondition_2 := by
  intro p _ Q A B s hnd hc hA hAB hBLtP
  have valueNeZero_38 : (2 : ZMod p) ≠ 0 := by
    have := zModNeZero_17 (p := p) (x := 2) two_ne_zero
      (by rw [abs_two]; exact_mod_cast (by omega : 2 < p))
    simpa using this
  have hγ : 2 * Q ![0, 1] ≠ 0 := mul_ne_zero valueNeZero_38 hc
  have hd := quadraticMapNeZero Q hnd hc valueNeZero_38
  set submoduleInProof_39 := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B with submoduleIcc
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 := mulLeAdd_37 submoduleInProof_39 submoduleInProof_39
    (fun v : ℤ × ℤ => Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
    (fun v : ℤ × ℤ => ((s : ℤ) : ZMod p) * Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
  have h1Impl : #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | ((s : ℤ) : ZMod p) * Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} =
      #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    congr 1
    exact filter_congr fun z _ => mul_right_inj' hs
  have h2 : #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) ×ˢ
          (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        zMod_258 (2 * Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (2 * Q ![0, 1])
          z.1 z.2 = 0} := by
    refine card_le_card_of_injOn
      (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2))) ?_ ?_
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ hz
      simp only [submoduleInProof_39, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6Impl⟩, h7, h8Impl⟩, h⟩ := hz
      push_cast
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega,
        by omega⟩, ?_⟩
      rw [quadraticMapIdentity Q (v₁ : ZMod p) v₂, quadraticMapIdentity Q (w₁ : ZMod p) w₂] at h
      simp only [zMod_258]
      push_cast
      linear_combination 2 * h
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ _ ⟨⟨v₁', v₂'⟩, ⟨w₁', w₂'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq]
      omega
  have h3 := iccLeLog_13 p _ _ _ hγ hd A B hA hAB hBLtP
  have h4 : #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ submoduleInProof_39 ×ˢ submoduleInProof_39 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    rw [h1Impl] at h1; omega
  exact (Nat.cast_le.mpr (h4.trans h2)).trans h3

end Corollaries
