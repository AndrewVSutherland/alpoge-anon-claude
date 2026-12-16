module

public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

open MvPolynomial

namespace SwapProdMkProdCommApplyTheory

theorem mulNonneg_12 (n : ℕ) : 0 ≤ (n : ℤ) * ((n : ℤ) - 1) := by
  rcases n with _ | n
  · simp
  · push_cast
    nlinarith

theorem powBoundInProof_819 (E : ℕ × ℕ ≃ ℕ) (G c H : ℤ) (hH : 1 ≤ H)
    (hE : ∀ x y : ℕ, 2 * (E (x, y) : ℤ) =
      2 * G + ((x : ℤ) + y) * ((x : ℤ) + y - 1) + 2 * ((x : ℤ) + y) * c + 2 * H * x) :
    H = 1 ∧ c = 1 ∧ G = 0 := by
  have hG : 0 ≤ G := by
    have h := hE 0 0
    norm_num at h
    omega
  have hHc : H = 1 ∧ 1 ≤ c := by
    by_contra hNeInProof
    have aMemB : c ≤ 0 ∨ 2 ≤ H := by omega
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = |c| := ⟨c.natAbs, Int.natCast_natAbs c⟩
    have hct : c ≤ (t : ℤ) := ht ▸ le_abs_self c
    have ht0Impl : (0 : ℤ) ≤ (t : ℤ) := by positivity
    have hm0 : 0 ≤ (H - 1) * (t : ℤ) - c := by
      rcases aMemB with h | h
      · nlinarith
      · nlinarith
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (H - 1) * (t : ℤ) - c :=
      ⟨_, Int.toNat_of_nonneg hm0⟩
    have h1 := hE t m
    have h2 := hE 0 (t + m + 1)
    push_cast at h1 h2
    have hcol : E (t, m) = E (0, t + m + 1) := by
      have h3 : 2 * (E (t, m) : ℤ) = 2 * E (0, t + m + 1) := by
        linear_combination h1 - h2 - 2 * hm
      have h5 : (E (t, m) : ℤ) = E (0, t + m + 1) := by omega
      exact_mod_cast h5
    have h4 := congrArg Prod.snd (E.injective hcol)
    simp only at h4
    omega
  obtain ⟨rfl, hc⟩ := hHc
  have hc1 : c ≤ 1 := by
    by_contra hc2Impl
    obtain ⟨⟨x, y⟩, hxy⟩ := E.surjective (G + 1).toNat
    have h := hE x y
    rw [hxy, Int.toNat_of_nonneg (by omega)] at h
    rcases Nat.eq_zero_or_pos (x + y) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      norm_num at h
    · have hn : (1 : ℤ) ≤ (x : ℤ) + y := by exact_mod_cast h0
      have hp := mulNonneg_12 (x + y)
      push_cast at hp
      have hx : (0 : ℤ) ≤ x := by positivity
      nlinarith
  obtain rfl : c = 1 := le_antisymm hc1 hc
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := E.surjective 0
  have h := hE x y
  rw [hxy] at h
  have hp := mulNonneg_12 (x + y)
  push_cast at hp h
  have hx : (0 : ℤ) ≤ x := by positivity
  have hy : (0 : ℤ) ≤ y := by positivity
  linarith

theorem gIdentity_32 (E : ℕ × ℕ ≃ ℕ) (d e g : ℚ) (hde : e < d)
    (hE : ∀ x y : ℕ, 2 * (E (x, y) : ℚ) = ((x : ℚ) + y) ^ 2 + d * x + e * y + g) :
    g = 0 ∧ d = 3 ∧ e = 1 := by
  obtain ⟨G, hG⟩ : ∃ G : ℤ, (G : ℚ) = E (0, 0) := ⟨E (0, 0), by simp⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (c : ℚ) = E (0, 1) - E (0, 0) := ⟨(E (0, 1) : ℤ) - E (0, 0), by simp⟩
  obtain ⟨H, hH⟩ : ∃ H : ℤ, (H : ℚ) = E (1, 0) - E (0, 1) := ⟨(E (1, 0) : ℤ) - E (0, 1), by simp⟩
  have h00Impl := hE 0 0
  have h01Impl := hE 0 1
  have h10Impl := hE 1 0
  norm_num at h00Impl h01Impl h10Impl
  have hg : g = 2 * G := by linarith
  have he : e = 2 * c - 1 := by linarith
  have hd : d = e + 2 * H := by linarith
  have expInProof_149 : 1 ≤ H := by
    have hpos : (0 : ℚ) < H := by linarith
    have : 0 < H := by exact_mod_cast hpos
    omega
  obtain ⟨rfl, rfl, rfl⟩ := powBoundInProof_819 E G c H expInProof_149 fun x y => by
    have h := hE x y
    have h' : ((2 * (E (x, y) : ℤ) : ℤ) : ℚ) = ((2 * G + ((x : ℤ) + y) * ((x : ℤ) + y - 1) +
        2 * ((x : ℤ) + y) * c + 2 * H * x : ℤ) : ℚ) := by
      push_cast
      rw [h, hd, he, hg]
      ring
    exact_mod_cast h'
  norm_num [hg, he, hd]

theorem mulEqPow_92 (f : BinaryPolynomial) (d e g : ℚ)
    (hf : 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g) (x y : ℕ) :
    2 * val f ((x : ℤ), (y : ℤ)) = ((x : ℚ) + y) ^ 2 + d * x + e * y + g := by
  have h := congrArg (eval ![(x : ℚ), (y : ℚ)]) hf
  simpa [val, ev] using h

end SwapProdMkProdCommApplyTheory

theorem ltTrichotomyEquiv : BinaryPolynomialCondition_3 := by
  intro f d e g ⟨E, hE⟩ hf
  have h : ∀ x y : ℕ, 2 * (E (x, y) : ℚ) = ((x : ℚ) + y) ^ 2 + d * x + e * y + g :=
    fun x y => by
      rw [← hE x y]
      exact SwapProdMkProdCommApplyTheory.mulEqPow_92 f d e g hf x y
  rcases lt_trichotomy d e with hlt | heq | hgt
  · obtain ⟨hg, he, hd⟩ := SwapProdMkProdCommApplyTheory.gIdentity_32 ((Equiv.prodComm ℕ ℕ).trans E) e d g hlt
      fun x y => by
        simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
        rw [h y x]
        ring
    exact ⟨hg, Or.inr ⟨hd, he⟩⟩
  · exfalso
    have h10Impl := h 1 0
    have h01Impl := h 0 1
    norm_num at h10Impl h01Impl
    have h3 : (E (1, 0) : ℚ) = E (0, 1) := by
      subst heq
      linarith
    have h4 := E.injective (by exact_mod_cast h3 : E (1, 0) = E (0, 1))
    simp at h4
  · obtain ⟨hg, hd, he⟩ := SwapProdMkProdCommApplyTheory.gIdentity_32 E d e g hgt h
    exact ⟨hg, Or.inl ⟨hd, he⟩⟩

end Arithmetic.Deduction.BinaryValues
