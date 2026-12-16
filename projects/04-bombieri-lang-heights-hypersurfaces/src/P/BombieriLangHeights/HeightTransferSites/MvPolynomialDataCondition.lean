import P.BombieriLangHeights.GeneralTypeModels.LogLiftCondition
import P.BombieriLangHeights.HeightTransferSites.ContainsSpecialLinear
import P.BombieriLangHeights.HeightTransferSites.BothLead

namespace Arithmetic.ProjectiveHeights

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer Brody TwoTopTheory

variable {K G G₁ G' : ℕ → ℕ}

theorem secInd (mono : MvPolynomialAlgebraicIndependent) (existsCountable : MvPolynomialCondition_7) (adj : TopologicalSpaceSpaceCondition_2) (lift : Lift K G) (mvPolynomialLeFinrank : MvPolynomialDataCondition_9 K)
    (hL : Lift G G') (impArithmeticGt : MvPolynomialDataCondition_4 G) : LevelWith G' := by
  intro g M r m B e X f hd hX m₀ hm ne sec ind F _ _ y hy
  have hG := hL.1
  have hM := hd.1
  have hn := X.dimBound
  obtain ⟨a, ha, s, q, s₀, q₀, effectiveForm_2⟩ : ∃ a ≤ G g, X.ComputableNumberFieldCondition B a 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.topIdentity_11 n₀ O hO.1) hO.2.1⟩
    have two : g + 2 ≤ K^[1] g := lift.1.addBound_4 g
    exact cRkRange (Q := fun g X B => ∃ v ≤ K^[4] g, IsClosedIsOpenCondition X B v) lift existsCountable mvPolynomialLeFinrank
      (fun _ _ _ _ _ _ _ valuationLtIsAlgebraic _ _ _ _ ⟨v, hvImpl, h⟩ => ⟨v, hvImpl.trans (lift.1.powLeSize le_rfl valuationLtIsAlgebraic), h⟩) g g M r B e X le_rfl
      hd hX ne n₀ ⟨_, lift.1.up (lift.1.derivIdealSheafIterate_pow_le (lift.1.mulLeMax (show X.n ≤ K^[1] g by omega) (hm.trans (by omega)))
        (lift.1.up (show X.n ≤ K^[1] g by omega) (by norm_num))) (by norm_num), mono M r m B X f n₀ m₀ sec ind⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X.n + 3 := ⟨_, rfl⟩
  obtain ⟨w, w₀, hw⟩ := adj M r (M + 1) (a * t) 0 B e X (fun i => X.x i ^ t) (fun j => (hd.2.1 j).1) ne
    ⟨s, q ^ t, s₀, pow_ne_zero _ q₀, fun i => by
      have := (effectiveForm_2 i).pow t
      rwa [mul_pow, ← pow_mul, mul_comm s t, pow_mul, mul_right_comm, zero_mul, zero_mul, ← zero_mul s] at this⟩
  have two : g + 2 ≤ G^[1] g := hG.addBound_4 g
  have four : 2 * g + 4 ≤ G^[2] g := le_trans (by omega) (hG.add_memInProof two two)
  have wt : a * t ≤ G^[3] g := hG.mulLeMax (hG.up (i := 1) ha (by norm_num)) (by omega)
  have factorialBound : a * t + (2 * g + 4) ≤ G^[4] g := hG.add_memInProof wt (hG.up four (by norm_num))
  have hb : G (G^[4] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.powBoundInProof_4 (hG.add_memInProof
    (hG.powLeSize le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.bLePow 4 _)))) (by norm_num)
  have ha' : G^[4] g ≤ G' g := hL.le le_rfl (by norm_num)
  have he : G (G^[4] g) ≤ G' g := hL.le (hG.powBoundInProof_4 le_rfl) (by norm_num)
  generalize G^[4] g = u at *
  refine (impArithmeticGt u M r (M + 1) (a * t + 1) (0 + (X.n + 1)) B e (fun i => MvPolynomial.X i ^ t) X w
    ⟨by omega, fun j => ⟨(hd.2.1 j).1, boundedDegree (by omega) (hd.2.1 j).2⟩,
      fun i => boundedDegree (by omega) (boundedDegree_4 (boundedDegreeMvPolynomial i) t)⟩ (hX.mono (by omega)) (by omega) ne w₀
    (fun i => by simpa only [map_pow, aeval_X] using hw i) F y hy).imp (exceptionalInProof he) fun h => ?_
  rw [heightIdentity_7] at h
  simp only [aeval_X] at h
  have hc : 0 ≤ count B e y := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have one : (1 / ((u : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have r₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show a * t + 1 ≤ G' g by omega)) hc
  have r₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hb) (zero_le_one.trans (oneLeLog_3 F))
  have r₃ := mul_le_mul_of_nonneg_right one (logHeight_nonneg y)
  have r₄ : (t : ℝ) = X.n + 3 := by exact_mod_cast ht
  rw [r₄, show ((0 + (X.n + 1) : ℕ) : ℝ) = X.n + 1 by simp] at h
  change _ * logHeight y ≤ _ at h
  linarith

def MvPolynomialDataCondition_6 (G : ℕ → ℕ) : Prop := ∀ (g M : ℕ) (X : Site M), M ≤ g → X.CardNatAbsCondition g → (0 < X.n → SearchHeights.CharZeroIntermediateFieldCondition X.K) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem countableEqEval {m₀ : ℕ → ℕ} (levels : CoeffCondition m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : LevelWith G) : MvPolynomialDataCondition_6 G' := by
  intro g M X hM hX gen F _ _ y hy
  have hG := hL.1
  have hn := X.dimBound
  have two : g + 2 ≤ G^[1] g := hG.addBound_4 g
  have vIdentity_2 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.WittVectorMvPolynomialCondition (fun _ : Fin 1 => 1) m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.topIdentity_11 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M X n₀ (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.powBoundInProof_4 (show X.n ≤ G^[1] g by omega)), fun i => (reg i).formInProof, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.powBoundInProof_4 (hG.add_memInProof
    (hG.powLeSize le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.bLePow 2 _)))) (by norm_num)
  refine (level (G^[2] g) M 1 m (fun _ => 1) (fun _ => 0) X f
    ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, boundedDegreeMvPolynomial_2⟩, (·.elim0)⟩ (hX.mono (by omega)) m₁ m₂ ⟨0, by simp⟩ sec
    ind F y hy).imp (exceptionalInProof (hL.le (hG.powBoundInProof_4 le_rfl) (by norm_num))) fun h => ?_
  rw [show count (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [count], mul_zero,
    zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (oneLeLog_3 F)))

theorem canonicalHeightsOneNeZero (hG : ValuationCondition G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (bGt : SizeCalculus.ModelCondition G) (algebraicIndependentGtIdeal : PrimeCharPCondition G G₁)
    (field : MvPolynomialDataCondition_6 G) : FamGenCondition G' := by
  intro g M hM F _ _ y hy
  obtain ⟨s, X, a, b, hX, sp, free⟩ := algebraicIndependentGtIdeal (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : s ≤ G₁^[2] g := (hG.bLePow 9 s).trans (b.trans (h₁.powBoundInProof_4 (h₁.addBound_4 g)))
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → SearchHeights.CharZeroIntermediateFieldCondition X.K
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.powBoundInProof_4 (h₁.add_memInProof (top.trans
      (h₁.powLeSize le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.bLePow 2 _))))) (by norm_num)
    exact .inl (((field s M X (by omega) hX gen F y sp).resolve_left fun h => free (exceptionalInProof one h)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (oneLeLog_3 F))))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := bGt.2.2.2.2.2.2.2.2.1 X.indepInProof_4 s _ X.x X.T ρ rfl hX (boundedDegree (by omega) hρ) h
  exact free ⟨H, H₀, boundedDegree one H₁, H₂ F y sp zero⟩

end Arithmetic.ProjectiveHeights
