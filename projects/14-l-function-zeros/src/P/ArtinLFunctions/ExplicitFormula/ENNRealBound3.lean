module

public import P.ArtinLFunctions.ExplicitFormula.CexpUIcc
public import P.ArtinLFunctions.ExplicitFormula.ENNRealBound

@[expose] public section

namespace ArtinLSeries.AnalyticOrderNatAtDivTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem cexpBound_6 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ}
    (hu0 : 0 < u0) (hT : 0 ≤ T) (τ : G) (t : ℝ) :
    ‖cexpInProof_4 T (target γ ψ u0 T τ) t‖ ≤
      ‖cexpInProof_9 u0 T t‖ + ‖cexpInProof_9 u0 T (t + γ)‖ + ‖cexpInProof_9 u0 T (t - γ)‖ := by
  rw [cexpIdentity_5 γ ψ hu0 hT]
  have h1 : ‖ψ τ / 2 * cexpInProof_9 u0 T (t + γ)‖ ≤ ‖cexpInProof_9 u0 T (t + γ)‖ := by
    have e : ‖ψ τ / 2 * cexpInProof_9 u0 T (t + γ)‖ = ‖ψ τ‖ / 2 * ‖cexpInProof_9 u0 T (t + γ)‖ := by
      simp [norm_mul, norm_div]
    rw [e]
    nlinarith [hψ τ, norm_nonneg (cexpInProof_9 u0 T (t + γ)), norm_nonneg (ψ τ)]
  have h2 : ‖starRingEnd ℂ (ψ τ) / 2 * cexpInProof_9 u0 T (t - γ)‖ ≤ ‖cexpInProof_9 u0 T (t - γ)‖ := by
    have e : ‖starRingEnd ℂ (ψ τ) / 2 * cexpInProof_9 u0 T (t - γ)‖ =
        ‖ψ τ‖ / 2 * ‖cexpInProof_9 u0 T (t - γ)‖ := by
      simp [norm_mul, norm_div]
    rw [e]
    nlinarith [hψ τ, norm_nonneg (cexpInProof_9 u0 T (t - γ)), norm_nonneg (ψ τ)]
  have h3 := norm_add_le (cexpInProof_9 u0 T t + ψ τ / 2 * cexpInProof_9 u0 T (t + γ))
    (starRingEnd ℂ (ψ τ) / 2 * cexpInProof_9 u0 T (t - γ))
  have h4 := norm_add_le (cexpInProof_9 u0 T t) (ψ τ / 2 * cexpInProof_9 u0 T (t + γ))
  linarith

theorem cexpLeCard {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ}
    (hu0 : 0 < u0) (hT : 0 ≤ T) (t : ℝ) :
    ∑ τ : G, ‖cexpInProof_4 T (target γ ψ u0 T τ) t‖ ^ 2 ≤ 3 * Fintype.card G *
      (‖cexpInProof_9 u0 T t‖ ^ 2 + ‖cexpInProof_9 u0 T (t + γ)‖ ^ 2 + ‖cexpInProof_9 u0 T (t - γ)‖ ^ 2) := by
  have hτ : ∀ τ : G, ‖cexpInProof_4 T (target γ ψ u0 T τ) t‖ ^ 2 ≤ 3 *
      (‖cexpInProof_9 u0 T t‖ ^ 2 + ‖cexpInProof_9 u0 T (t + γ)‖ ^ 2 + ‖cexpInProof_9 u0 T (t - γ)‖ ^ 2) := by
    intro τ
    have h := cexpBound_6 (γ := γ) hψ hu0 hT τ t
    have h0 := norm_nonneg (cexpInProof_4 T (target γ ψ u0 T τ) t)
    have hm := mul_self_le_mul_self h0 h
    nlinarith [sq_nonneg (‖cexpInProof_9 u0 T t‖ - ‖cexpInProof_9 u0 T (t + γ)‖),
      sq_nonneg (‖cexpInProof_9 u0 T t‖ - ‖cexpInProof_9 u0 T (t - γ)‖),
      sq_nonneg (‖cexpInProof_9 u0 T (t + γ)‖ - ‖cexpInProof_9 u0 T (t - γ)‖)]
  calc _ ≤ ∑ τ : G, 3 *
        (‖cexpInProof_9 u0 T t‖ ^ 2 + ‖cexpInProof_9 u0 T (t + γ)‖ ^ 2 + ‖cexpInProof_9 u0 T (t - γ)‖ ^ 2) :=
        Finset.sum_le_sum fun τ _ => hτ τ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem cexpLeLog_2 {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (ξ : ℝ) :
    ‖cexpInProof_9 u0 T ξ‖ ^ 2 ≤ 2 * (logInProof_27 u0 T ^ 2 + 4) / (1 + ξ ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (cexpInProof_9 u0 T ξ)
  rcases le_or_gt |ξ| 1 with h | h
  · have h1 := cexpLeLog hu0 hT ξ
    have coreInProof_98 : ξ ^ 2 ≤ 1 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
    have hm := mul_self_le_mul_self hn h1
    nlinarith [mul_nonneg (sq_nonneg ‖cexpInProof_9 u0 T ξ‖) (sub_nonneg.2 coreInProof_98)]
  · have hpos : 0 < |ξ| := by linarith
    have hξ : ξ ≠ 0 := abs_pos.1 hpos
    have h1 := cexpBound_2         hu0 hT hξ
    have h2 : ‖cexpInProof_9 u0 T ξ‖ * |ξ| ≤ 2 := by rwa [le_div_iff₀ hpos] at h1
    have h3 : ‖cexpInProof_9 u0 T ξ‖ ^ 2 * ξ ^ 2 ≤ 4 := by
      rw [← sq_abs ξ]
      nlinarith [mul_self_le_mul_self (mul_nonneg hn hpos.le) h2]
    have hValueEqZero_25 : 1 ≤ ξ ^ 2 := by nlinarith [sq_abs ξ]
    nlinarith [mul_nonneg (sq_nonneg ‖cexpInProof_9 u0 T ξ‖) (sub_nonneg.2 hValueEqZero_25),
      sq_nonneg (logInProof_27 u0    T)]

theorem cexpLePow {u0 T r ξ : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (hr : 0 < r) (hr1 : r ≤ 1)
    (hξ : r ≤ |ξ|) : ‖cexpInProof_9 u0 T ξ‖ ^ 2 ≤ 8 / r ^ 2 / (1 + ξ ^ 2) := by
  rw [div_div, le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (cexpInProof_9 u0 T ξ)
  have hpos : 0 < |ξ| := lt_of_lt_of_le hr hξ
  have h1 := cexpBound_2 hu0 hT (abs_pos.1 hpos)
  have h2 : ‖cexpInProof_9 u0 T ξ‖ * |ξ| ≤ 2 := by rwa [le_div_iff₀ hpos] at h1
  have h3 : ‖cexpInProof_9 u0 T ξ‖ ^ 2 * ξ ^ 2 ≤ 4 := by
    rw [← sq_abs ξ]
    nlinarith [mul_self_le_mul_self (mul_nonneg hn hpos.le) h2]
  have hr2Impl : r ^ 2 ≤ ξ ^ 2 := by rw [← sq_abs ξ]; exact pow_le_pow_left₀ hr.le hξ 2
  have hr3Impl : r ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hr2Impl (sq_nonneg ‖cexpInProof_9 u0 T ξ‖),
    mul_le_mul_of_nonneg_left hr3Impl (mul_nonneg (sq_nonneg ‖cexpInProof_9 u0 T ξ‖) (sq_nonneg ξ))]

theorem conjIdentityLeCoef (D : MatrixInProof_3 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ‖D.conjIdentity T k F F t‖ ≤ (∑ σ : G, ‖D.coef σ k‖) * ∑ τ : G, ‖cexpInProof_4 T (F τ) t‖ ^ 2 := by
  unfold MatrixInProof_3.conjIdentity
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  obtain ⟨x, hx⟩ : ∃ x : G → ℝ, ∀ τ, x τ = ‖cexpInProof_4 T (F τ) t‖ := ⟨_, fun _ => rfl⟩
  have hreImpl : ∑ τ : G, x (σ * τ) ^ 2 = ∑ τ : G, x τ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  calc ∑ τ : G, ‖cexpInProof_4 T (F (σ * τ)) t * starRingEnd ℂ (cexpInProof_4 T (F τ) t)‖ =
        ∑ τ : G, x (σ * τ) * x τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [norm_mul, Complex.norm_conj, hx, hx]
    _ ≤ ∑ τ : G, (x (σ * τ) ^ 2 + x τ ^ 2) / 2 :=
        Finset.sum_le_sum fun τ _ => by nlinarith [sq_nonneg (x (σ * τ) - x τ)]
    _ = ∑ τ : G, ‖cexpInProof_4 T (F τ) t‖ ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hreImpl]
        simp only [hx]
        ring

theorem continuousCexp_2 (γ : ℝ) (ψ : G → ℂ) {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T)
    (τ : G) : Continuous (cexpInProof_4 T (target γ ψ u0 T τ)) := by
  have h := continuousCexp hu0 hT
  have e : cexpInProof_4 T (target γ ψ u0 T τ) = fun t => cexpInProof_9 u0 T t +
      ψ τ / 2 * cexpInProof_9 u0 T (t + γ) + starRingEnd ℂ (ψ τ) / 2 * cexpInProof_9 u0 T (t - γ) :=
    funext (cexpIdentity_5 γ ψ hu0 hT τ)
  rw [e]
  exact (h.add (continuous_const.mul (h.comp (continuous_id.add continuous_const)))).add
    (continuous_const.mul (h.comp (continuous_id.sub continuous_const)))

theorem continuousConjIdentity (D : MatrixInProof_3 sh) (T : ℝ) (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, Continuous (cexpInProof_4 T (F τ))) : Continuous (fun t => D.conjIdentity T k F F t) := by
  unfold MatrixInProof_3.conjIdentity
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ => (hF (σ * τ)).mul (Complex.continuous_conj.comp (hF τ)))

theorem eNNRealBound_33 (D : MatrixInProof_3 sh) (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : D.idx) (δ : ℝ),
    0 < δ → δ ≤ 1 → ∫⁻ t : ℝ, ENNReal.ofReal (|D.expBound k δ t| *
      (1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2))) ≤ ENNReal.ofReal C := by
  obtain ⟨C0, h0⟩ := eNNRealBound_20 D 0
  obtain ⟨C1, h1⟩ := eNNRealBound_20 D (-γ)
  obtain ⟨C2Impl, h2⟩ := eNNRealBound_20 D γ
  refine ⟨max C0 0 + max C1 0 + max C2Impl 0, by positivity, fun k δ hδ hδ1 => ?_⟩
  have hw := continuousExpBound D k hδ
  have hm : ∀ c : ℝ, Measurable fun t : ℝ => ENNReal.ofReal (|D.expBound k δ t| / (1 + (t - c) ^ 2)) :=
    fun c => (hw.abs.div (by fun_prop) (fun t => by positivity)).measurable.ennreal_ofReal
  have e : (fun t : ℝ => ENNReal.ofReal (|D.expBound k δ t| *
      (1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)))) =
      fun t => ENNReal.ofReal (|D.expBound k δ t| / (1 + (t - 0) ^ 2)) +
        ENNReal.ofReal (|D.expBound k δ t| / (1 + (t - -γ) ^ 2)) +
        ENNReal.ofReal (|D.expBound k δ t| / (1 + (t - γ) ^ 2)) := by
    funext t
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [sub_zero, sub_neg_eq_add]
    ring
  rw [e, lintegral_add_left (f := fun t => ENNReal.ofReal (|D.expBound k δ t| / (1 + (t - 0) ^ 2)) +
      ENNReal.ofReal (|D.expBound k δ t| / (1 + (t - -γ) ^ 2))) ((hm 0).add (hm (-γ))),
    lintegral_add_left (hm 0)]
  calc _ ≤ ENNReal.ofReal (max C0 0) + ENNReal.ofReal (max C1 0) + ENNReal.ofReal (max C2Impl 0) := by
        gcongr
        · exact (h0 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        · exact (h1 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        · exact (h2 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

end ArtinLSeries.AnalyticOrderNatAtDivTheory
