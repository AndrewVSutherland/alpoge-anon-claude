module
public import P.SerreUniformityBounds.ThetaSeriesBounds.DualNumber
public import P.SerreUniformityBounds.ThetaSeriesBounds.PowBoundLeTrans
public import P.SerreUniformityBounds.ThetaSeriesBounds.PowBoundClear

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

open SumMulLeSqrtMulSqrtMatrixGroupsTheory

variable {p : ℕ} [Fact p.Prime]


private theorem sumPos_2 (hG : PrimeModularGroupCondition) (hp : corollariesInProof_4 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    0 < ∑ c, (dualNumber_7 κ c : ℝ) ^ 2 * (∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 := by
  obtain ⟨c0, hc0⟩ := dualNumberNeZero hn hκ
  have hs : (dualNumber_7 κ c0 : ℝ) ^ 2 = 1 := by
    rcases dualNumberIdentity_4 hκ c0 with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hc0
    · exact_mod_cast h
  have hpos : 0 < ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c0 i) τ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 ((hG p τ hp hτ hy).1 (c0 i))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun c => (dualNumber_7 κ c : ℝ) ^ 2 * (∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2)
    (fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ c0))
  rw [hs, one_mul]
  exact pow_pos hpos 2

private theorem dualNumber_22 (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) :
    (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 ≤
      48 ^ 3 * ∑ c, (dualNumber_7 κ c : ℝ) ^ 2 * (∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin 3 → ZMod 48 =>
      |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ))
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod 48)).card : ℝ) = 48 ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sq_abs]

private theorem conjIdentityLeLog (hboundInProof : PrimeZModCondition_21) (hp : corollariesInProof_4 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) {g : SL(2, ZMod p)} (h10Impl : g 1 0 = 0)
    (ha2Impl : g 0 0 ^ 2 = -1) :
    ‖conjIdentity (zMod_13 ρ g (expInProof_4 κ τ)) (expInProof_4 κ τ)‖ ≤
      (log p)⁻¹ *
        (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 := by
  have hPBound := mBound hp
  have h2 := zModNeZero_21 hPBound
  have ha1Impl : g 0 0 ≠ 1 := fun h => h2 (by rw [h] at ha2Impl; linear_combination ha2Impl)
  have hLinearCombinationDistinct : g 0 0 ≠ -1 := fun h => h2 (by rw [h] at ha2Impl; linear_combination ha2Impl)
  have ha0 : g 0 0 ≠ 0 := fun h => by
    rw [h] at ha2Impl
    exact one_ne_zero (by linear_combination ha2Impl : (1 : ZMod p) = 0)
  have hL : 0 ≤ (log p)⁻¹ := inv_nonneg.2 (Real.log_natCast_nonneg p)
  refine conjIdentityZMod hκ ρ g τ _ fun c c' hc _ => ?_
  have hcneImpl : c ≠ 0 := fun h => hc (h ▸ dualNumberEqZero_2 hn hκ)
  obtain ⟨i0, hi0Impl⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hcneImpl (funext h)
  have hb : ∀ i, ‖conjIdentity (ρ g *ᵥ zModExp_2 (c i) τ) (zModExp_2 (c' i) τ)‖ ≤
      (if i = i0 then (log p)⁻¹ else 1) *
        (corollariesInProof_162 (zModExp_2 (p := p) (c i) τ) * corollariesInProof_162 (zModExp_2 (p := p) (c' i) τ)) := by
    intro i
    refine (conjIdentityLeSum_2 hρ g h10Impl _ _).trans ?_
    split_ifs with hi
    · subst hi
      have := hboundInProof p τ (g 0 0) hp hτ hy ha1Impl hLinearCombinationDistinct ⟨2, by simp, Or.inr ha2Impl⟩ (c i) (c' i) hi0Impl
      unfold corollariesInProof_162
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [one_mul]
      exact sumLeMul_9 _ ha0 _ _
  have hprodImpl := normBoundInProof_24 (fun i => by split_ifs <;> [exact hL; exact zero_le_one])
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (log p)⁻¹)] at hprodImpl
  simp only [Finset.mem_univ, if_true] at hprodImpl
  exact hprodImpl

private theorem conjIdentityZMod_3 (hU : PrimeZModCondition_8) (hp : corollariesInProof_4 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : SubringZModCondition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {g : SL(2, ZMod p)} (h10Impl : g 1 0 ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ c c' : ZMod 48, ‖conjIdentity (ρ g *ᵥ zModExp_2 c τ) (zModExp_2 c' τ)‖ ≤
      s * (corollariesInProof_162 (zModExp_2 (p := p) c τ) * corollariesInProof_162 (zModExp_2 (p := p) c' τ))) :
    ‖conjIdentity (zMod_13 ρ g (expInProof_4 κ τ)) (expInProof_4 κ τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
        (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 := by
  set e := 100 * (1 + √(p / τ.im)) / √p
  have he : 0 ≤ e := by positivity
  refine conjIdentityZMod hκ ρ g τ _ fun c c' _ _ => ?_
  have hb : ∀ i, ‖conjIdentity (ρ g *ᵥ zModExp_2 (c i) τ) (zModExp_2 (c' i) τ)‖ ≤
      (if i = 0 then e else s) *
        (corollariesInProof_162 (zModExp_2 (p := p) (c i) τ) * corollariesInProof_162 (zModExp_2 (p := p) (c' i) τ)) := by
    intro i
    split_ifs
    · exact conjIdentity_9 hU hρ hp hτ g h10Impl _ _
    · exact hs _ _
  have hprodImpl := normBoundInProof_24 (fun i => by split_ifs <;> assumption)
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  have hm : ∏ i : Fin 3, (if i = 0 then e else s) = e * s ^ 2 := by
    simp only [Fin.prod_univ_three]
    simp
    ring
  rw [hm] at hprodImpl
  exact hprodImpl

private theorem mBoundLog (hG : PrimeModularGroupCondition) (hboundInProof : PrimeZModCondition_21) :
    CorollariesCondition_326 := by
  intro shiftInProof_6 hW hU p n _ κ ρ J a b c τ hp0 hn hκ hρ algebraMapInProof_151 hθ hc ha hb haJ hbJImpl ha0 hb0Impl hτ hy hS
  have hPBound : 5 ≤ p := mBound hp0
  have hL : (2 : ℝ) ^ 150 ≤ log p := powLeLog_4 hp0
  have h2p := logBound_438 hp0
  have hpf : ∀ _ : Unit, corollariesInProof_4 ≤ p := fun _ => hp0
  clear hp0
  have hAbsPosIdentity : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have hNNRealIdentity := sumPos_2 hG (hpf ()) hn hκ hτ hy
  have hDualNumberIdentity_4 := dualNumber_22 (p := p) κ τ
  have algOfSizeAlgebraMap_3 := dualNumber_17 hG (hpf ()) hκ ρ hτ hy
  have hTr : ∀ g ∈ zMod_21 J, g 1 0 = 0 → g ≠ 1 → g ≠ -1 →
      ‖conjIdentity (zMod_13 ρ g (expInProof_4 κ τ)) (expInProof_4 κ τ)‖ ≤
        (log p)⁻¹ * (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 :=
    fun g hCoeffLeN h10Impl h1 h2 => conjIdentityLeLog hboundInProof (hpf ()) hn hκ hρ hτ hy h10Impl
      (powIdentity_332 hPBound hc haJ hbJImpl ha0 hb0Impl hCoeffLeN h10Impl h1 h2)
  have hKr : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ c c' : ZMod 48, ‖conjIdentity (ρ g *ᵥ zModExp_2 c τ) (zModExp_2 c' τ)‖ ≤
        s * (corollariesInProof_162 (zModExp_2 (p := p) c τ) * corollariesInProof_162 (zModExp_2 (p := p) c' τ))) →
      ‖conjIdentity (zMod_13 ρ g (expInProof_4 κ τ)) (expInProof_4 κ τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
          (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 :=
    fun g h10Impl s hs0 hs => conjIdentityZMod_3 hU (hpf ()) hκ hρ hτ h10Impl hs0 hs
  have depInProof_135 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ c c' : ZMod 48,
      ‖conjIdentity (ρ g *ᵥ zModExp_2 c τ) (zModExp_2 c' τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p *
          (corollariesInProof_162 (zModExp_2 (p := p) c τ) * corollariesInProof_162 (zModExp_2 (p := p) c' τ)) :=
    fun g h10Impl c c' => conjIdentity_9 hU hρ (hpf ()) hτ g h10Impl c c'
  have hlowImpl := fun hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) => logBound_305 (hpf ()) hy hyp
  have hAddBound_17 := fun hyp : (p : ℝ) ^ (9 / 10 : ℝ) < τ.im => powLeLog_21 (hpf ()) hyp
  have he0 : 0 ≤ 100 * (1 + √(p / τ.im)) / √p := by positivity
  generalize (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) = S1
    at hDualNumberIdentity_4 algOfSizeAlgebraMap_3 hTr hKr
  generalize (∑ c, (dualNumber_7 κ c : ℝ) ^ 2 * (∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2) = D
    at hNNRealIdentity hDualNumberIdentity_4 algOfSizeAlgebraMap_3
  generalize 100 * (1 + √(p / τ.im)) / √p = e at hKr depInProof_135 hlowImpl hAddBound_17 he0
  set θ := expInProof_4 (p := p) κ τ with eNNRealOfReal_14
  set N := zMod_21 J with hN
  set X : SL(2, ZMod p) → ℂ := fun g => conjIdentity (zMod_13 ρ g θ) θ with hX
  have key : ∑ g ∈ N, X g = 0 := by
    rw [hX, ← conjIdentityEqZMod, hS]
    simp [conjIdentity]
  have hLogEqBy_13 : (1 : SL(2, ZMod p)) ∈ N := by simp [N, zMod_21]
  have hZModIdentity_20 : (-1 : SL(2, ZMod p)) ∈ N := by simp [N, zMod_21]
  have hNeInProof : (1 : SL(2, ZMod p)) ≠ -1 := zModDistinct_5 (by omega)
  have hX1 : X 1 = ((corollariesInProof_162 θ ^ 2 : ℝ) : ℂ) := by simp only [X, zModIdentity_28, matrixEqPow]
  have hXDistinct_2 : X (-1) = ((corollariesInProof_162 θ ^ 2 : ℝ) : ℂ) := by simp only [X]; rw [hθ, matrixEqPow]
  set R := (N.erase 1).erase (-1) with hR
  have hsum : ∑ g ∈ N, X g = X 1 + X (-1) + ∑ g ∈ R, X g := by
    rw [← Finset.add_sum_erase N X hLogEqBy_13,
      ← Finset.add_sum_erase (N.erase 1) X (Finset.mem_erase.2 ⟨hNeInProof.symm, hZModIdentity_20⟩)]
    ring
  have hFinrankEqMemRange : ∀ g ∈ R, g ∈ N ∧ g ≠ 1 ∧ g ≠ -1 := by
    intro g hg
    simp only [R, Finset.mem_erase] at hg
    exact ⟨hg.2.2, hg.2.1, hg.1⟩
  have hl2Impl : 0 ≤ corollariesInProof_162 θ := Real.sqrt_nonneg _
  have h2 : 2 * corollariesInProof_162 θ ^ 2 ≤ ∑ g ∈ R, ‖X g‖ := by
    have hc : (((2 * corollariesInProof_162 θ ^ 2 : ℝ)) : ℂ) = -∑ g ∈ R, X g := by
      rw [hsum, hX1, hXDistinct_2] at key
      push_cast at key ⊢
      linear_combination key
    have h := congrArg norm hc
    rw [norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))] at h
    rw [h]
    exact norm_sum_le _ _
  rw [← Finset.sum_filter_add_sum_filter_not R (fun g => g 1 0 = 0)] at h2
  have hPowEqSqNonneg_3 : 0 ≤ S1 ^ 2 := sq_nonneg _
  have isIntegralInProof_182 : 0 ≤ (log p)⁻¹ := inv_nonneg.2 hAbsPosIdentity.le
  have hT : ∑ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
    have hcard : (R.filter fun g => g 1 0 = 0).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (zModBound_26 hPBound hc haJ hbJImpl ha0 hb0Impl)
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      obtain ⟨hCoeffLeN, h1, h2⟩ := hFinrankEqMemRange g hg.1
      exact ⟨hCoeffLeN, hg.2, h1, h2⟩
    have hbound : ∀ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ (log p)⁻¹ * S1 ^ 2 := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨hCoeffLeN, hg1, hHbound_14⟩ := hFinrankEqMemRange g hg.1
      exact hTr g hCoeffLeN hg.2 hg1 hHbound_14
    calc _ ≤ (R.filter fun g => g 1 0 = 0).card • ((log p)⁻¹ * S1 ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg isIntegralInProof_182 hPowEqSqNonneg_3)
  have hK : ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ 1 / log p * S1 ^ 2 := by
    by_cases hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤
          e * (((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have hA : 0 ≤ ((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p := by positivity
        have h := hKr g hg.2 _ (Real.sqrt_nonneg (((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p))
          fun c c' => by
          have hll :
              0 ≤ corollariesInProof_162 (zModExp_2 (p := p) c τ) * corollariesInProof_162 (zModExp_2 (p := p) c' τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc _ ≤ √(((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
                (corollariesInProof_162 (zModExp_2 (p := p) c τ) *
                  corollariesInProof_162 (zModExp_2 (p := p) c' τ)) ^ 2) :=
                Real.le_sqrt_of_sq_le (by
                  rw [mul_pow (corollariesInProof_162 _)]
                  exact conjIdentity_14 hW hU hρ (hpf ()) hτ hyp g c c')
            _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hll]
        rw [Real.sq_sqrt hA] at h
        exact h
      calc _ ≤ ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0),
            e * (((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := Finset.sum_le_sum hbound
        _ ≤ ∑ g ∈ N, e * (((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => by positivity
          intro g hg
          exact (hFinrankEqMemRange g (Finset.mem_filter.1 hg).1).1
        _ = e * ((∑ g ∈ N, (univFilter_34 τ.im g : ℝ) + N.card * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ e * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          gcongr
          · exact zModLeLog_2 shiftInProof_6 (hpf ()) hc haJ hbJImpl ha0 hb0Impl hy hyp
          · exact_mod_cast zModLeMul_2 hPBound hc haJ hbJImpl ha0 hb0Impl
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (hlowImpl hyp) hPowEqSqNonneg_3
    · push Not at hyp
      have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ e ^ 3 * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have h := hKr g hg.2 e he0 (depInProof_135 g hg.2)
        calc _ ≤ _ := h
          _ = _ := by ring
      have hcard : ((R.filter fun g => ¬ g 1 0 = 0).card : ℝ) ≤ 2 * p := by
        have := (Finset.card_le_card (s := R.filter fun g => ¬ g 1 0 = 0) (t := N)
          (fun g hg => (hFinrankEqMemRange g (Finset.mem_filter.1 hg).1).1)).trans
          (zModLeMul_2 hPBound hc haJ hbJImpl ha0 hb0Impl)
        exact_mod_cast this
      calc _ ≤ (R.filter fun g => ¬ g 1 0 = 0).card • (e ^ 3 * S1 ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
        _ ≤ 2 * p * (e ^ 3 * S1 ^ 2) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg he0 3) hPowEqSqNonneg_3)
        _ = 2 * p * e ^ 3 * S1 ^ 2 := by ring
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (hAddBound_17 hyp) hPowEqSqNonneg_3
  have hfin : 2 * D ≤ 5 / log p * S1 ^ 2 := by
    have h3 : 2 * (p : ℝ)⁻¹ * S1 ^ 2 ≤ 1 / log p * S1 ^ 2 := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2p hPowEqSqNonneg_3
    have h4 : 2 * ((log p)⁻¹ * S1 ^ 2) = 2 * (1 / log p * S1 ^ 2) := by rw [one_div]
    have h5 : 5 / log p * S1 ^ 2 = 5 * (1 / log p * S1 ^ 2) := by ring
    nlinarith
  have h6Impl : 5 / log p * S1 ^ 2 ≤ 5 / log p * (48 ^ 3 * D) :=
    mul_le_mul_of_nonneg_left hDualNumberIdentity_4 (div_nonneg (by norm_num) hAbsPosIdentity.le)
  have h7 : 5 / log p * (48 ^ 3 * D) < 2 * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hAbsPosIdentity]
    have : (5 : ℝ) * 48 ^ 3 < 2 * 2 ^ 150 := by norm_num
    nlinarith
  linarith


theorem corollariesInProof_297 : CorollariesCondition_326 :=
  mBoundLog powBoundLeTrans_2 powBoundClear

end Corollaries
