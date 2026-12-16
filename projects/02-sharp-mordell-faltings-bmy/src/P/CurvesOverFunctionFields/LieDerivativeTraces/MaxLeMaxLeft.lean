import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix

namespace Arithmetic.FunctionFieldCurves.Height

open scoped Classical

theorem maxLeMaxLeft : MatrixPositivityCondition := by
  intro hA hBuImpl hNlt depInProof_134 conjInProof_2 depInProof_133 hAddIdentity_10 L Ω F _ _ _ _ _ _ t hb hg C ε hε
  obtain ⟨hka, hpos⟩ := hAddIdentity_10 L Ω F t hb hg C
  set c : ℕ := max 2 ⌈(1 + |C.la|) / ε⌉₊
  have hc2Impl : (2 : ℕ) ≤ c := le_max_left _ _
  have realInProof_113 : 1 + |C.la| ≤ ε * c := by
    have h1 : (1 + |C.la|) / ε ≤ (c : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨s, hs, hs0, hEqInProof_42⟩ := depInProof_133 L Ω F t hb hg C (c : ℤ) (by exact_mod_cast hc2Impl)
  have hvs : -arithmeticInProof_9 (C.ν c) s ≤ ε * c := by
    have hg1 : (1 : ℝ) ≤ ((genusImpl Ω F : ℝ) - 1) := by
      have : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast hg
      linarith
    have hc1 : (3 : ℝ) ≤ 2 * (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ c := by exact_mod_cast hc2Impl
      linarith
    have hD : (1 : ℝ) ≤ (2 * (c : ℝ) - 1) * ((genusImpl Ω F : ℝ) - 1) := by nlinarith
    have hk : 0 ≤ (c : ℝ) * ((c : ℝ) - 1) / 2 * C.isNonarchimedeanFactorial := by
      have : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
      positivity
    push_cast at hEqInProof_42
    have hla : -|C.la| ≤ C.la := neg_abs_le _
    nlinarith [abs_nonneg C.la]
  obtain ⟨E, hE, -, hmul⟩ := conjInProof_2 L Ω F t hb hg C c (by exact_mod_cast hc2Impl) s hs hs0
  obtain ⟨cF, n₀, hToBlocksEqSym⟩ := depInProof_134 L Ω F t hb hg C 0 (fun x h hh => hpos x h hh) E hE
  have gam_3 : ∀ n ≥ (2 : ℤ), SubmoduleSpanCondition_2 (C.ν n) (C.X.R n 0) := fun n hn => (hBuImpl L Ω F t hb hg C n hn).1
  have mono : ∀ n ≥ (2 : ℤ), ∀ a a', a ≤ a' → FinrankIntegralIdentityCondition (C.ν n) (C.X.R n 0) a → FinrankIntegralIdentityCondition (C.ν n) (C.X.R n 0) a' :=
    fun n hn a a' h => (hNlt L Ω t hb F (C.ν n) (C.X.R n 0) a (gam_3 n hn)).2.1 a' h
  have ex : ∀ m : ℕ, ∃ a, FinrankIntegralIdentityCondition (C.ν (2 + m)) (C.X.R (2 + m) 0) a := fun m =>
    (hA.degree L Ω t hb F F F).bounded _ _ (gam_3 _ (by omega))
  choose a ha using ex
  set K : ℕ := (max 2 n₀ + c - 2).toNat
  set B : ℝ := ∑ m ∈ Finset.range K, |a m - ε * (2 + m)|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B + |cF| + |arithmeticInProof_9 (C.ν c) s|, ?_⟩
  have key : ∀ m : ℕ, FinrankIntegralIdentityCondition (C.ν (2 + m)) (C.X.R (2 + m) 0)
      (ε * ((2 + m : ℤ) : ℝ) + (B + |cF| + |arithmeticInProof_9 (C.ν c) s|)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    by_cases hm : m < K
    · refine mono _ (by omega) _ _ ?_ (ha m)
      have h1 : a m - ε * (2 + m) ≤ B :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |a m - ε * (2 + m)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hm))
      push_cast
      linarith [abs_nonneg cF, abs_nonneg (arithmeticInProof_9 (C.ν c) s)]
    · have hmcImpl : c ≤ m := by omega
      have hn₀ : n₀ ≤ 2 + (m :    ℤ) := by omega
      have h1 := ih (m - c) (by   omega)
      have h2 := (hmul (2 + ((m   - c : ℕ) : ℤ)) (by omega)).2 _ h1
      have heq : (c : ℤ) + (2     + ((m - c : ℕ) : ℤ)) = 2 + m := by omega
      rw [heq] at h2
      have hRealEqTrue : ((2 + ((m -  c : ℕ) : ℤ) : ℤ) : ℝ) + c = ((2 + m : ℤ) : ℝ) := by
        exact_mod_cast (show (2   + ((m - c : ℕ) : ℤ)) + c = 2 + m by omega)
      have hnn : (0 : ℝ) ≤ ((2    + ((m - c : ℕ) : ℤ) : ℤ) : ℝ) := by positivity
      have h3 := (hToBlocksEqSym _ hn₀).2 le_rfl _ ?_ h2
      · refine mono _ (by omega)  _ _ ?_ h3
        rw [← hRealEqTrue]
        nlinarith
      · have := le_abs_self cF
        have := le_abs_self (arithmeticInProof_9 (C.ν c) s)
        nlinarith
  intro n hn
  have h := key (n - 2).toNat
  rwa [show (2 : ℤ) + ((n - 2).toNat : ℤ) = n by omega] at h

end Arithmetic.FunctionFieldCurves.Height
