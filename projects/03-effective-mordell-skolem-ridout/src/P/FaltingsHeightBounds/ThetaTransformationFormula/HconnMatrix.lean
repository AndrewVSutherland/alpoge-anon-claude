module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition4

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem twoMulPosDefMem {τ : Matrix (Fin g) (Fin g) ℂ} (h : SiegelImpl τ) :
    τ ∈ matrixInProof_141 g := by
  obtain ⟨hs, hpd⟩ := h
  have heq : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hs.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [heq]
  exact hpd.add hpd

private theorem normLeMax_2 {c : Polynomial ℂ} (hc : c.Monic) {z : ℂ} (hz : c.IsRoot z) :
    ‖z‖ ≤ max 1 (∑ i ∈ Finset.range c.natDegree, ‖c.coeff i‖) := by
  have hsum : z ^ c.natDegree = -∑ i ∈ Finset.range c.natDegree, c.coeff i * z ^ i := by
    have h : c.eval z = 0 := hz
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hc.coeff_natDegree, one_mul] at h
    linear_combination h
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · exact le_max_of_le_left h1
  refine le_max_of_le_right ?_
  obtain ⟨m, hm⟩ : ∃ m, c.natDegree = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hsum
    simp at hsum
  rw [hm] at hsum ⊢
  have hle : ‖z‖ ^ m * ‖z‖ ≤ (∑ i ∈ Finset.range (m + 1), ‖c.coeff i‖) * ‖z‖ ^ m := by
    calc ‖z‖ ^ m * ‖z‖ = ‖z ^ (m + 1)‖ := by rw [norm_pow, pow_succ]
      _ = ‖∑ i ∈ Finset.range (m + 1), c.coeff i * z ^ i‖ := by rw [hsum, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (m + 1), ‖c.coeff i‖ * ‖z‖ ^ i := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_pow]
      _ ≤ ∑ i ∈ Finset.range (m + 1), ‖c.coeff i‖ * ‖z‖ ^ m := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hpos : 0 < ‖z‖ ^ m := pow_pos (zero_lt_one.trans h1) m
  rw [mul_comm _ (‖z‖ ^ m)] at hle
  exact le_of_mul_le_mul_left hle hpos

private theorem evalEqRange_9 {b c : Polynomial ℂ} (hb : b.Monic) (hc : c.Monic)
    (hdegImpl : c.natDegree = b.natDegree) (z : ℂ) :
    b.eval z - c.eval z = ∑ i ∈ Finset.range b.natDegree, (b.coeff i - c.coeff i) * z ^ i := by
  have hcnImpl : c.coeff b.natDegree = 1 := hdegImpl ▸ hc.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdegImpl, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ, hb.coeff_natDegree, hcnImpl]
  simp [sub_mul]

private theorem multisetLeProd_2 {z : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (s : Multiset ℂ)
    (hs : ∀ ρ ∈ s, ε ≤ ‖z - ρ‖) : ε ^ Multiset.card s ≤ ‖(s.map fun ρ => z - ρ).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ)) (pow_nonneg hε _) (norm_nonneg _)

private theorem normStrictBound_4 {b : Polynomial ℂ} (hb : b.Monic) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c : Polynomial ℂ, c.Monic → c.natDegree = b.natDegree →
      (∀ i < b.natDegree, ‖c.coeff i - b.coeff i‖ < δ) →
      ∀ z, c.IsRoot z → ∃ ρ ∈ b.roots, ‖z - ρ‖ < ε := by
  set n := b.natDegree
  set K : ℝ := max 1 (∑ i ∈ Finset.range n, (‖b.coeff i‖ + 1)) 
  set M : ℝ := ∑ i ∈ Finset.range n, K ^ i with hM
  have hK1 : 1 ≤ K := le_max_left _ _
  have hM0Impl : 0 ≤ M := Finset.sum_nonneg fun i _ => pow_nonneg (zero_le_one.trans hK1) _
  have isNilpotentInProof_21 : 0 < ε ^ n := pow_pos hε n
  refine ⟨min 1 (ε ^ n / (M + 1)), lt_min one_pos (div_pos isNilpotentInProof_21 (by linarith)), ?_⟩
  intro c hc hdegImpl hcoefImpl z hz
  by_contra hcon
  push Not at hcon
  have hAdjoinMembership_2 : ‖z‖ ≤ K := by
    refine (normLeMax_2 hc hz).trans ?_
    rw [hdegImpl]
    refine max_le_max le_rfl (Finset.sum_le_sum fun i hi => ?_)
    have h1 := hcoefImpl i (Finset.mem_range.mp hi)
    have h2 := norm_sub_norm_le (c.coeff i) (b.coeff i)
    have h3 : min 1 (ε ^ n / (M + 1)) ≤ 1 := min_le_left _ _
    linarith
  have hlowImpl : ε ^ n ≤ ‖b.eval z‖ := by
    rw [(IsAlgClosed.splits b).eval_eq_prod_roots_of_monic hb z]
    have := multisetLeProd_2 hε.le b.roots hcon
    rwa [IsAlgClosed.card_roots_eq_natDegree] at this
  have hzeroImpl : c.eval z = 0 := hz
  have hupImpl : ‖b.eval z‖ ≤ min 1 (ε ^ n / (M + 1)) * M := by
    rw [← sub_zero (b.eval z), ← hzeroImpl, evalEqRange_9 hb hc hdegImpl, hM, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow, norm_sub_rev]
    exact mul_le_mul (hcoefImpl i (Finset.mem_range.mp hi)).le (pow_le_pow_left₀ (norm_nonneg _) hAdjoinMembership_2 i)
      (by positivity) (le_min zero_le_one (by positivity))
  have hlt : ε ^ n / (M + 1) * M < ε ^ n := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hminImpl : min 1 (ε ^ n / (M + 1)) * M ≤ ε ^ n / (M + 1) * M :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hM0Impl
  linarith

private theorem mulLeDist_4 (s : Finset ℂ) :
    ∃ ε > 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * ε ≤ dist x y := by
  classical
  set D := ((s ×ˢ s).filter fun p : ℂ × ℂ => p.1 ≠ p.2).image fun p => dist p.1 p.2
  have hmem : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y ∈ D := fun x hx y hy hxy =>
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
  rcases D.eq_empty_or_nonempty with hDe | hDn
  · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
    have := hmem x hx y hy hxy
    rw [hDe] at this
    simp at this
  · refine ⟨D.min' hDn / 2, ?_, fun x hx y hy hxy => ?_⟩
    · have hpos : 0 < D.min' hDn := by
        obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp (D.min'_mem hDn)
        rw [← hpd]
        exact dist_pos.mpr (Finset.mem_filter.mp hp).2
      linarith
    · have := D.min'_le _ (hmem x hx y hy hxy)
      linarith

private theorem continuousOnIdentity_5 {E : Type} [TopologicalSpace E] {X : Set E}
    {p q : E → ℂ} (hp : ContinuousOn p X) (hq : ContinuousOn q X) (c : E → Polynomial ℂ) (n : ℕ)
    (hcmImpl : ∀ τ, (c τ).Monic) (hcd : ∀ τ, (c τ).natDegree = n)
    (hcc : ∀ i, ContinuousOn (fun τ => (c τ).coeff i) X)
    (oneLeExpExp : ∀ τ ∈ X, q τ ≠ 0 → (c τ).IsRoot (p τ / q τ))
    (hclImpl : X ⊆ closure {τ | τ ∈ X ∧ q τ ≠ 0})
    (hconn : ∀ τ ∈ X, ∀ U ∈ 𝓝 τ, ∃ V ∈ 𝓝 τ, V ⊆ U ∧ IsPreconnected (V ∩ {τ | τ ∈ X ∧ q τ ≠ 0})) :
    ∃ v : E → ℂ, ContinuousOn v X ∧ ∀ τ ∈ X, q τ * v τ = p τ := by
  set A := {τ | τ ∈ X ∧ q τ ≠ 0}
  have modInProof : A ⊆ X := fun τ hτ => hτ.1
  set f : E → ℂ := fun τ => p τ / q τ with hf
  have hfc : ContinuousOn f A := (hp.mono modInProof).div (hq.mono modInProof) fun τ hτ => hτ.2
  have hlim : ∀ x ∈ X, ∃ y, Tendsto f (𝓝[A] x) (𝓝 y) := by
    intro x hx
    set b := c x
    have hbmImpl : b.Monic := hcmImpl x
    have hAddBound_28 : ∀ ε > 0, ∀ᶠ τ in 𝓝[A] x, ∃ ρ ∈ b.roots, dist (f τ) ρ < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hroots⟩ := normStrictBound_4 hbmImpl hε
      have hcoImpl : ∀ᶠ τ in 𝓝[A] x, ∀ i ∈ Finset.range n, dist ((c τ).coeff i) (b.coeff i) < δ := by
        rw [Filter.eventually_all_finset]
        intro i _
        exact Metric.tendsto_nhds.mp (((hcc i) x hx).mono modInProof) δ hδ
      filter_upwards [hcoImpl, self_mem_nhdsWithin] with τ hτ hMulEqMapMul
      obtain ⟨ρ, hρ, hd⟩ := hroots (c τ) (hcmImpl τ) ((hcd τ).trans (hcd x).symm)
        (fun i hi => by
          rw [← dist_eq_norm]
          exact hτ i (Finset.mem_range.mpr (by rw [← hcd x]; exact hi)))
        (f τ) (oneLeExpExp τ hMulEqMapMul.1 hMulEqMapMul.2)
      exact ⟨ρ, hρ, by rw [dist_eq_norm]; exact hd⟩
    obtain ⟨ε₀, hε₀, hsep⟩ := mulLeDist_4 b.roots.toFinset
    have hsepImpl : ∀ ρ ∈ b.roots, ∀ ρ' ∈ b.roots, ρ ≠ ρ' → 2 * ε₀ ≤ dist ρ ρ' :=
      fun ρ hρ ρ' hLamBound_4 => hsep ρ (Multiset.mem_toFinset.mpr hρ) ρ' (Multiset.mem_toFinset.mpr hLamBound_4)
    obtain ⟨U, hU, hSuppLogBound⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hAddBound_28 ε₀ hε₀)
    obtain ⟨V, hV, hVU, hVpre⟩ := hconn x hx U hU
    obtain ⟨τ₀, isSymmInProof_32⟩ : (V ∩ A).Nonempty := mem_closure_iff_nhds.mp (hclImpl hx) V hV
    obtain ⟨ρ₀, hOneBound_25, hd₀⟩ := hSuppLogBound ⟨hVU isSymmInProof_32.1, isSymmInProof_32.2⟩
    have valuationAlgebraMap_5 : ∀ τ ∈ V ∩ A, dist (f τ) ρ₀ < ε₀ := by
      set W := ⋃ ρ ∈ {ρ | ρ ∈ b.roots ∧ ρ ≠ ρ₀}, Metric.ball ρ ε₀
      have isOpenInProof_31 : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hsub : f '' (V ∩ A) ⊆ Metric.ball ρ₀ ε₀ := by
        refine (hVpre.image f (hfc.mono Set.inter_subset_right)).subset_left_of_subset_union
          (v := W) Metric.isOpen_ball isOpenInProof_31 ?_ ?_
          ⟨f τ₀, Set.mem_image_of_mem f isSymmInProof_32, hd₀⟩
        · refine Set.disjoint_left.mpr fun z hz₀ hzWImpl => ?_
          obtain ⟨ρ, ⟨hρ, hNeInProof⟩, hz⟩ := Set.mem_iUnion₂.mp hzWImpl
          have h2 := hsepImpl ρ₀ hOneBound_25 ρ hρ (Ne.symm hNeInProof)
          have h3 := dist_triangle_left ρ₀ ρ z
          rw [Metric.mem_ball] at hz₀ hz
          linarith
        · rintro _ ⟨τ, hτ, rfl⟩
          obtain ⟨ρ, hρ, hd⟩ := hSuppLogBound ⟨hVU hτ.1, hτ.2⟩
          by_cases hErrEqMulLeMulOfNonnegRight : ρ = ρ₀
          · exact Or.inl (by rw [← hErrEqMulLeMulOfNonnegRight]; exact hd)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨ρ, ⟨hρ, hErrEqMulLeMulOfNonnegRight⟩, hd⟩)
      exact fun τ hτ => hsub (Set.mem_image_of_mem f hτ)
    refine ⟨ρ₀, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [hAddBound_28 (min ε ε₀) (lt_min hε hε₀), mem_nhdsWithin_of_mem_nhds hV,
      self_mem_nhdsWithin] with τ ⟨ρ, hρ, hd⟩ hCls_4 hMulEqMapMul
    have hAddEqAddSubCancel := valuationAlgebraMap_5 τ ⟨hCls_4, hMulEqMapMul⟩
    by_cases hErrEqMulLeMulOfNonnegRight : ρ = ρ₀
    · rw [← hErrEqMulLeMulOfNonnegRight]; exact hd.trans_le (min_le_left _ _)
    · have h2 := hsepImpl ρ hρ ρ₀ hOneBound_25 hErrEqMulLeMulOfNonnegRight
      have h3 := dist_triangle_left ρ ρ₀ (f τ)
      have h4 : dist (f τ) ρ < ε₀ := hd.trans_le (min_le_right _ _)
      linarith
  refine ⟨extendFrom A f, continuousOn_extendFrom hclImpl hlim, fun τ hτ => ?_⟩
  obtain ⟨y, hy⟩ := hlim τ hτ
  rw [extendFrom_eq (hclImpl hτ) hy]
  have : (𝓝[A] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclImpl hτ)
  have h1 : Tendsto (fun σ => q σ * f σ) (𝓝[A] τ) (𝓝 (q τ * y)) :=
    (((hq τ hτ).mono modInProof).tendsto).mul hy
  have h2 : Tendsto (fun σ => q σ * f σ) (𝓝[A] τ) (𝓝 (p τ)) := by
    refine ((hp τ hτ).mono modInProof).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [hf]
    rw [mul_div_cancel₀ _ hσ.2]
  exact tendsto_nhds_unique h1 h2

private theorem convexMembership_2 {τ : Matrix (Fin g) (Fin g) ℂ}
    {U : Set (Matrix (Fin g) (Fin g) ℂ)} (hU : U ∈ 𝓝 τ) :
    ∃ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V ∧ IsOpen V ∧ τ ∈ V ∧ V ⊆ U := by
  let τ' : Fin g → Fin g → ℂ := τ
  let U' : Set (Fin g → Fin g → ℂ) := U
  have hU' : U' ∈ 𝓝 τ' := hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU'
  have key : ∃ V : Set (Fin g → Fin g → ℂ), Convex ℝ V ∧ IsOpen V ∧ τ' ∈ V ∧ V ⊆ U' :=
    ⟨Metric.ball τ' r, convex_ball τ' r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball⟩
  exact key

theorem hconnMatrix : ArithmeticAbelianHeightsCondition_283 := by
  intro aevalEqEvalEval hidImpl hconn g σ _ F hF P Q a ha hQ oneLeExpExp
  have hdom : {τ : Matrix (Fin g) (Fin g) ℂ | SiegelImpl τ} ⊆ matrixInProof_141 g :=
    fun τ hτ => twoMulPosDefMem hτ
  have hHconn_2 := (aevalEqEvalEval g σ F hF Q).1
  refine continuousOnIdentity_5 ((aevalEqEvalEval g σ F hF P).2.mono hdom)
    ((aevalEqEvalEval g σ F hF Q).2.mono hdom)
    (fun τ => a.map (aeval fun s => F s τ).toRingHom) a.natDegree (fun τ => ha.map _)
    (fun τ => ha.natDegree_map _) (fun i => ?_) (fun τ hτ hq => oneLeExpExp τ hτ hq) ?_ ?_
  · have heq : (fun τ => (a.map (aeval fun s => F s τ).toRingHom).coeff i) =
        fun τ => aeval (fun s => F s τ) (a.coeff i) := by
      funext τ
      simp [Polynomial.coeff_map]
    rw [heq]
    exact (aevalEqEvalEval g σ F hF (a.coeff i)).2.mono hdom
  · intro τ hτ
    rw [mem_closure_iff_nhds]
    intro t ht
    by_contra hNeInProof
    have hzeroImpl : ∀ᶠ σ' in 𝓝[{τ | SiegelImpl τ}] τ, aeval (fun s => F s σ') Q = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with σ' h1 h2
      by_contra h3
      exact hNeInProof ⟨σ', h1, h2, h3⟩
    obtain ⟨τ', h1, h2⟩ := hQ
    exact h2 (hidImpl g _ hHconn_2 τ hτ hzeroImpl τ' h1)
  · intro τ _ U hU
    obtain ⟨V, hVc, hVo, hCls_4, hVU⟩ := convexMembership_2 hU
    exact ⟨V, hVo.mem_nhds hCls_4, hVU, hconn g _ hHconn_2 V hVc hVo⟩

end Arithmetic.AbelianHeights
