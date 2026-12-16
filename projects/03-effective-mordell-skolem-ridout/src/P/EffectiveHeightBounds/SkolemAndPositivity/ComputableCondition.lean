import P.EffectiveHeightBounds.SkolemAndPositivity.ClassDichotomyEffectivePositivity
import P.EffectiveHeightBounds.SkolemAndPositivity.ArithmeticRoth3

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

def IsRecurrenceSkolemPeriodCondition_8 (a b c g κ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a' : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a' u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      dominantCount β Q = 6 → ¬IsCriticalClass 7 β Q → ¬IsStableClass β Q → ¬IsOscillatingClass β Q →
        ∃ (l z : ℂ) (A B C g₀ : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / ((a k H : ℝ) + 1) ≤ A ∧
          A ≤ b k H ∧ |B| ≤ b k H ∧ |C| ≤ c k H ∧
          (∀ q : ℕ, 0 < q → 1 / ((κ k H : ℝ) + 1) ^ q ≤ ‖l ^ q - 1‖) ∧
          (∀ m : ℕ, l ^ m ≠ z → 1 / ((κ k H : ℝ) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖) ∧
          (1 / ((g k H : ℝ) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) ∧
          ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = dominantModulus β ^ m *
            ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀)

def ComputableCondition_109 : Prop :=
  ∃ a b c g κ : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧ Computable₂ g ∧
    Computable₂ κ ∧ IsRecurrenceSkolemPeriodCondition_8 a b c g κ

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computableGt_157 {α : Type} [Primcodable α] {M a b c g κ : α → ℕ}
    (hM : Computable M) (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (hg : Computable g) (hκ : Computable κ) :
    Computable fun x => arithmeticRoth_77 (M x) (a x) (b x) (c x) (g x) (κ x) := by
  have add := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_add.to_comp.comp hf hf' : Computable fun x => f x + f' x)
  have mul := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_mul.to_comp.comp hf hf' : Computable fun x => f x * f' x)
  have pow := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (primrecInProof.to_comp.comp hf hf' : Computable fun x => f x ^ f' x)
  have coeffEqSupport := fun n : ℕ => (Computable.const n : Computable fun _ : α => n)
  unfold arithmeticRoth_77
  exact mul (coeffEqSupport 16) (pow hκ (add (add (add (add hM (mul hg (add (mul (coeffEqSupport 72) hb)
    (mul (coeffEqSupport 32) hc)))) (mul (coeffEqSupport 16) (pow hκ hM))) (mul (mul (coeffEqSupport 18) ha) hc)) (coeffEqSupport 24)))

theorem dominantModulusPos {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : ∀ i, β i ≠ 0) (hD : dominantCount β Q = 6) : 0 < s ∧ 0 < dominantModulus β := by
  obtain ⟨i, hi⟩ : (dominantIndices β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    simp [dominantCount, h] at hD
  refine ⟨Fin.pos i, ?_⟩
  have : ‖β i‖ = dominantModulus β := (Finset.mem_filter.mp hi).2
  rw [← this]
  exact norm_pos_iff.mpr (hβ i)

theorem computableCondition_69 (signThresholdEffective_3 : SignThresholdEffective) (computableCondition_149 : ComputableCondition_17)
    (cardCondition : ComputableCondition_109) : ComputableCondition_43 := by
  obtain ⟨GaussianRealDistCondition, hNS, hS⟩ := signThresholdEffective_3
  obtain ⟨commuteInProof_2, W, hNlt, hW, hL⟩ := computableCondition_149
  obtain ⟨a, b, c, g, κ, ha, hb, hc, hg, hκ, hP⟩ := cardCondition
  refine ⟨fun p => max (max p.1 (commuteInProof_2 p.2.1 p.2.2) + W p.2.1 p.2.2)
    (arithmeticRoth_77 (max p.1 (GaussianRealDistCondition p.2.1 p.2.2)) (a p.2.1 p.2.2 + 1) (b p.2.1 p.2.2)
      (c p.2.1 p.2.2) (g p.2.1 p.2.2 + 1) (κ p.2.1 p.2.2 + 1)), ?_, ?_⟩
  · have hN : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have hk : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have two := fun {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) =>
      (hf.comp hk hH : Computable fun p : ℕ × ℕ × ℕ => f p.2.1 p.2.2)
    have succ := fun {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) =>
      (Primrec.nat_add.to_comp.comp hf (Computable.const 1) :
        Computable fun p : ℕ × ℕ × ℕ => f p + 1)
    have valuationBound := fun {f f' : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hf' : Computable f') =>
      (Primrec.nat_max.to_comp.comp hf hf' : Computable fun p => max (f p) (f' p))
    exact valuationBound (Primrec.nat_add.to_comp.comp (valuationBound hN (two hNlt)) (two hW))
      (computableGt_157 (valuationBound hN (two hNS)) (succ (two ha)) (two hb) (two hc)
        (succ (two hg)) (succ (two hκ)))
  · intro N k H a' u hu r hr s β Q hf hD hcrit hstab
    by_cases isOscillatingClass : IsOscillatingClass β Q
    · obtain ⟨m, hm1, hm2Impl, hneg⟩ := hL k H a' u hu r hr s β Q hf isOscillatingClass
        (max N (commuteInProof_2 k H)) (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, le_trans hm2Impl.le (le_max_left _ _), hneg⟩
    obtain ⟨hs, hρ⟩ := dominantModulusPos hf.2.1 hD
    obtain ⟨l, z, A, B, C, g₀, hl, hz, hA, hAb, hBBound_6, hC, hl1Impl, hNormStrictBound, hcaseImpl, hV⟩ :=
      hP k H a' u hu r hr s β Q hf hD hcrit hstab isOscillatingClass
    have hAddIdentity_331 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := fun n => by push_cast; ring
    obtain ⟨m, hm1, hm2Impl, hneg⟩ := mLePow_4 (a := a k H + 1) (g := g k H + 1)
      (κ := κ k H + 1) hl hz (Nat.succ_pos _) (by rw [hAddIdentity_331]; exact hA) hAb hBBound_6 hC (by omega)
      (by rw [hAddIdentity_331]; exact hl1Impl) (by rw [hAddIdentity_331]; exact hNormStrictBound)
      (hcaseImpl.imp (fun h => ⟨Nat.succ_pos _, by rw [hAddIdentity_331]; exact h⟩) id) (max N (GaussianRealDistCondition k H))
    refine ⟨m, le_trans (le_max_left _ _) hm1, le_trans hm2Impl (le_max_right _ _), ?_⟩
    have hDominantPartEqBy : dominantPart β Q m m < 0 := by
      rw [hV]
      exact mul_neg_of_pos_of_neg (pow_pos hρ m) hneg
    have hpos := hS k H a' u hu r hr s β Q hf hs m (le_trans (le_max_right _ _) hm1)
    have : (u (skolemPeriod k * m + r) : ℝ) < 0 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) hDominantPartEqBy.le
      linarith
    exact_mod_cast this

end Arithmetic.Roth.Positivity
