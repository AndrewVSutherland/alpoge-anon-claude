module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.GaloisPrimeEstimates.ParameterInequalities.CardGtInjOn

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem injectiveNeZMod (ω : TotalDegreeRegularCondition) {T : ℝ} (hT : 1 ≤ T) (k q₀ : ℕ) [NeZero q₀] {u u' : ℤ}
    (hu : Real.log (1 + |(u : ℝ)|) ≤ T) (hu' : Real.log (1 + |(u' : ℝ)|) ≤ T)
    (hk : Real.log (1 + (k + 2 + q₀ : ℝ)) ≤ T) :
    ∃ (c : Fin k → ℤ) (ul : ZMod q₀ → ℤ), Function.Injective c ∧
      (∀ v, 1 ≤ c v ∧ c v ≤ k + 2 ∧ c v ≠ u ∧ c v ≠ u') ∧
      (∀ v, ((ul v : ℤ) : ZMod q₀) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + q₀) ∧
      (∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) ∧ (∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T) ∧
      ω.EvalGtNcardCondition (4 * ((k : ℝ) + 1) ^ 2 * (T + 1) / ω.Λ) fun P =>
        Function.Injective (fun v => (c v : ZMod (P : ℕ))) ∧
          ∀ v, (c v : ZMod (P : ℕ)) ≠ u ∧ (c v : ZMod (P : ℕ)) ≠ u' := by
  classical
  have hT0Impl : (0 : ℝ) ≤ T := le_trans zero_le_one hT
  have hexpImpl : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x) ≤ T → x ≤ Real.exp T := by
    intro x hx h
    have h1 : 1 + x ≤ Real.exp T := (Real.log_le_iff_le_exp (by linarith)).1 h
    linarith
  have hkT : (k : ℝ) + 2 + q₀ ≤ Real.exp T := hexpImpl _ (by positivity) hk
  have logNumberField_3 : |(u : ℝ)| ≤ Real.exp T := hexpImpl _ (abs_nonneg _) hu
  have hExpEqAbsNonneg : |(u' : ℝ)| ≤ Real.exp T := hexpImpl _ (abs_nonneg _) hu'
  set S : Finset ℤ := ((Finset.Icc (1 : ℤ) (k + 2)).erase u).erase u' with hS
  have hIccEqIco : (Finset.Icc (1 : ℤ) (k + 2)).card = k + 2 := by
    rw [Int.card_Icc]; omega
  have hCardEqCardLeUniv : k ≤ S.card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.Icc (1 : ℤ) (k + 2)) (a := u)
    have h2 := Finset.pred_card_le_card_erase (s := (Finset.Icc (1 : ℤ) (k + 2)).erase u) (a := u')
    rw [hIccEqIco] at h1
    rw [hS]; omega
  obtain ⟨t, htsImpl, htc⟩ := Finset.exists_subset_card_eq hCardEqCardLeUniv
  let c : Fin k → ℤ := fun i => t.orderEmbOfFin htc i
  have mapZeroMapPow : Function.Injective c := (t.orderEmbOfFin htc).injective
  have hcSImpl : ∀ v, c v ∈ S := fun v => htsImpl (Finset.orderEmbOfFin_mem t htc v)
  have hc : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2 ∧ c v ≠ u ∧ c v ≠ u' := by
    intro v
    have h := hcSImpl v
    rw [hS, Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc] at h
    exact ⟨h.2.2.1, h.2.2.2, h.2.1, h.1⟩
  have hcR : ∀ v, |(c v : ℝ)| ≤ (k : ℝ) + 2 := by
    intro v
    obtain ⟨h1, h2, -, -⟩ := hc v
    have h1Impl : (1 : ℝ) ≤ c v := by exact_mod_cast h1
    have h2' : (c v : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast h2
    rw [abs_of_nonneg (by linarith)]; exact h2'
  have hq0Impl : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have hcTImpl : ∀ v, |(c v : ℝ)| ≤ Real.exp T := fun v => by linarith [hcR v]
  let ul : ZMod q₀ → ℤ := fun v =>
    (k : ℤ) + 3 + ((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℤ)
  have hul : ∀ v, ((ul v : ℤ) : ZMod q₀) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + q₀ := by
    intro v
    have hvalImpl := ZMod.val_lt (v - (((k : ℤ) + 3 : ℤ) : ZMod q₀))
    refine ⟨?_, ?_, ?_⟩
    · have hx : ((((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) : ZMod q₀) =
          v - (((k : ℤ) + 3 : ℤ) : ZMod q₀) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      change ((((k : ℤ) + 3) + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) : ℤ) : ZMod q₀) = v
      rw [Int.cast_add, hx]; ring
    · change (k : ℤ) + 2 < (k : ℤ) + 3 + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ)
      omega
    · change (k : ℤ) + 3 + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) ≤ k + 2 + q₀
      omega
  have hAddEqBy_60 : ∀ v, |(ul v : ℝ)| ≤ (k : ℝ) + 2 + q₀ := by
    intro v
    obtain ⟨-, h1, h2⟩ := hul v
    have h1Impl : ((k : ℤ) : ℝ) + 2 < (ul v : ℝ) := by exact_mod_cast h1
    have h2' : (ul v : ℝ) ≤ ((k : ℤ) : ℝ) + 2 + ((q₀ : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1Impl h2'
    rw [abs_of_nonneg (by positivity)]; exact h2'
  have hLogEqMulNonneg : ∀ x : ℝ, 0 ≤ x → x ≤ (k : ℝ) + 2 + q₀ → Real.log (1 + x) ≤ T := fun x hx hxk =>
    le_trans (Real.log_le_log (by linarith) (by linarith)) hk
  obtain ⟨N, s, hsN, cardInProof_126, isUnitSubmoduleSubfield, matrixCondition_95, hcard, predCardLeCardErase⟩ : ∃ (N : Finset ℤ) (s : ℤ), s ∉ N ∧
      (∀ v, c v ∈ insert s N) ∧ u ∈ insert s N ∧ u' ∈ insert s N ∧ N.card ≤ k + 1 ∧
      ∀ x ∈ insert s N, x = u ∨ x = u' ∨ ∃ v, c v = x := by
    by_cases hIdealGtElim : u = u'
    · refine ⟨Finset.univ.image c, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun v h => (hc v).2.2.1 h
      · intro v; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ v))
      · exact Finset.mem_insert_self _ _
      · rw [← hIdealGtElim]; exact Finset.mem_insert_self _ _
      · exact le_trans Finset.card_image_le (by simp)
      · intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Or.inl h
        · obtain ⟨v, -, hvImpl⟩ := Finset.mem_image.1 h
          exact Or.inr (Or.inr ⟨v, hvImpl⟩)
    · refine ⟨insert u (Finset.univ.image c), u', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        exact ⟨fun h => hIdealGtElim h.symm, fun v h => (hc v).2.2.2 h⟩
      · intro v
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ v)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
      · exact le_trans (Finset.card_insert_le _ _)
          (by have := (Finset.card_image_le (s := Finset.univ) (f := c)); simp at this; omega)
      · intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Or.inr (Or.inl h)
        rcases Finset.mem_insert.1 h with h' | h'
        · exact Or.inl h'
        · obtain ⟨v, -, hvImpl⟩ := Finset.mem_image.1 h'
          exact Or.inr (Or.inr ⟨v, hvImpl⟩)
  have hbound : ∀ x ∈ insert s N, |(x : ℝ)| ≤ Real.exp T := by
    intro x hx
    rcases predCardLeCardErase x hx with h | h | ⟨v, h⟩
    · rw [h]; exact logNumberField_3
    · rw [h]; exact hExpEqAbsNonneg
    · rw [← h]; exact hcTImpl v
  have hHn : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT0Impl
  have hM := cardGtInjOn ω (N := N) (s := s) (Hn := Real.exp T) hHn
    (fun x hx => hbound x (Finset.mem_insert_of_mem hx)) hsN (hbound s (Finset.mem_insert_self _ _))
  have hLogIdentity_3 : Real.log (2 * Real.exp T) ≤ T + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos T).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogNonneg : 0 ≤ Real.log (2 * Real.exp T) :=
    Real.log_nonneg (by linarith)
  have hUnivEqHcard : ((N.card : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
    have h : (N.card : ℝ) ≤ k + 1 := by exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
    nlinarith
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Real.exp T) / ω.Λ ≤
      4 * ((k : ℝ) + 1) ^ 2 * (T + 1) / ω.Λ :=
    (div_le_div_iff_of_pos_right ω.hValuePos_5).2 (mul_le_mul hUnivEqHcard hLogIdentity_3 hLogNonneg (by positivity))
  refine ⟨c, ul, mapZeroMapPow, hc, hul, fun v => hLogEqMulNonneg _ (abs_nonneg _) (by linarith [hcR v]),
    fun v => hLogEqMulNonneg _ (abs_nonneg _) (hAddEqBy_60 v), ?_⟩
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM hw fun P _ hP => ⟨?_, fun v => ⟨?_, ?_⟩⟩
  · intro a b hab
    exact mapZeroMapPow (hP (Finset.mem_coe.2 (cardInProof_126 a)) (Finset.mem_coe.2 (cardInProof_126 b)) hab)
  · intro h
    exact (hc v).2.2.1 (hP (Finset.mem_coe.2 (cardInProof_126 v)) (Finset.mem_coe.2 isUnitSubmoduleSubfield) h)
  · intro h
    exact (hc v).2.2.2 (hP (Finset.mem_coe.2 (cardInProof_126 v)) (Finset.mem_coe.2 matrixCondition_95) h)

end ZeroFreeHalfPlane
