import P.BombieriLangHeights.HeightTransferSites.ComputableJumpCondition
import P.BombieriLangHeights.HeightTransferSites.FinsumNonnegBasis

namespace Arithmetic.HeightTransfer

open MvPolynomial NumberField Height Module V.EffectiveForm

variable {M r N : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ}

theorem Site.WittVectorMvPolynomialCondition.elimSumSumType {X : Site M} {m k : ℕ} {f : X.K} (h : X.WittVectorMvPolynomialCondition B m k f) (l : ℕ) :
    X.WittVectorMvPolynomialCondition B m (k + l) f := fun O b a c d => (h O b a c d).imp fun u hu => ⟨hu.1, by
  convert mul_mem (pow_mem (d 0) l) hu.2.1 using 1
  rw [X.one, pow_add, one_div, inv_pow]
  field_simp, hu.2.2⟩

theorem Site.ComputableNumberFieldCondition.powNeZero_10 {X : Site M} {a b : ℕ} {v : Fin N → X.K} (h : X.ComputableNumberFieldCondition B a b v) : X.LogHeightCondition_3 B a b v := by
  obtain ⟨s, q, hs, hq, h⟩ := h
  refine fun t => ⟨s, q ^ t, hs, pow_ne_zero t hq, fun i => ?_⟩
  convert ((h i).pow t).elimSumSumType s using 1 <;> ring

theorem logPos_6 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : ∃ t, 0 < t ∧ t * g + t + g + 4 ≤ G^[6] g ∧
    2 * g + 1 ≤ G^[6] g ∧ (t : ℝ) * (1 / (g + 1)) = 2 * (g + 3) := by
  have two : g + 2 ≤ G^[1] g := hG.addBound_4 g
  have four : g + 4 ≤ G^[2] g := le_trans (by omega) (hG.add_memInProof two two)
  have h : 2 * (g + 1) * (g + 3) ≤ G^[3] g := hG.mulLeMax (le_trans (by omega) (hG.add_memInProof two two)) (by omega)
  have h' := hG.add_memInProof (hG.add_memInProof (hG.mulLeMax h (hG.bLePow 3 g)) (hG.up h (by norm_num))) (hG.up four (by norm_num))
  refine ⟨2 * (g + 1) * (g + 3), by positivity, h', hG.up (le_trans (by omega) (hG.add_memInProof two two)) (by norm_num), ?_⟩
  push_cast
  field_simp

variable {G G' : ℕ → ℕ}

theorem liftIff (hL : Lift G G') (g d : ℕ) : G (G^[6] g + d) ≤ G' (g + d) := hL.le (hL.1.powBoundInProof_4 (hL.1.add_memInProof
  (hL.1.powLeSize le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hL.1.bLePow 6 _)))) (by norm_num)

theorem logPosSec (adj : TopologicalSpaceSpaceCondition_2) (hL : Lift G G') (impArithmeticGt : MvPolynomialDataCondition_7 G) : MvPolynomialDataCondition_13 G' := by
  intro g M r N a b B e p X hd hX hab ne powNeZero_10 F _ _ y hy
  obtain ⟨t, t₀, ht, -, hε⟩ := logPos_6 hL.1 g
  obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) ne (powNeZero_10 t)
  have hn : X.n ≤ g + 1 := by have := X.dimBound; have := hd.1; omega
  refine (impArithmeticGt (G^[6] g) M r N (a * t + 1) (b * t + 1 + (X.n + 1)) B e _ X q (hd.pow t (by omega) (by omega))
    (hX.mono (by omega)) (by nlinarith) ne hq (fun i => by simpa only [map_pow] using sec i) F y hy).imp
    (exceptionalInProof (liftIff hL g _)) fun h => ?_
  rw [heightIdentity_7] at h
  have t₁ : (1 : ℝ) ≤ t := Nat.one_le_cast.2 t₀
  have hb : (G (G^[6] g + finrank ℚ F) : ℝ) ≤ t * G' (g + finrank ℚ F) :=
    (Nat.cast_le.2 (liftIff hL g _)).trans (le_mul_of_one_le_left (by positivity) t₁)
  have one : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le t₁)
  rw [mul_add (t : ℝ), mul_add (t : ℝ), ← mul_assoc, ← mul_assoc, mul_add (t : ℝ), mul_add (t : ℝ), hε]
  push_cast
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (countNonneg y))
    (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y))) hb

theorem factorialBoundLogPos (adj : TopologicalSpaceSpaceCondition_2) (hL : Lift G G') (transfer : MvPolynomialDataCondition_5 G) : MvPolynomialDataCondition_17 G' := by
  intro g M r N a b B e p hd hab F _ _ y hy ne powNeZero_10
  obtain ⟨t, t₀, ht, factorialBound, hε⟩ := logPos_6 hL.1 g
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine (transfer (G^[6] g) M r N B e p (a + 1 / (g + 1)) (b + 1 / (g + 1) / 2)
    (by simpa using hd.pow 1 (g' := G^[6] g) (by omega) (by omega)) (by positivity) (by positivity) F y hy ne
    fun X pos sp rel => ?_).trans ?_
  · obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) (ne.imp fun l hl h => hl (sp _ h))
      (powNeZero_10 X pos sp (fun ρ h => rel ρ (boundedDegree (by omega) h)) t)
    have hn : X.n ≤ g + 1 := by have := X.dimBound; have := hd.1; omega
    have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
    refine ⟨t, _, _, q, t₀, by nlinarith, ?_, ?_, hq, sec⟩ <;> push_cast <;> linarith
  · have : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 / (g + 1) / 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : (g + 1) * 2 ≤ G^[6] g + 1))
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y)))
      (Nat.cast_le.2 (liftIff hL g _))

end Arithmetic.HeightTransfer
