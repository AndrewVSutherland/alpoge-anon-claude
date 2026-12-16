module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ValuationLeMul
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Reduce
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.EvalIdentity

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.RationalValues
open Polynomial

namespace ArithmeticDeductionCondition_2

theorem aevalAevalIdentity_18 (R : BinaryPolynomialImpl) (x y : ℚ) :
    aevalAeval (R := ℚ) (x : ℂ) (y : ℂ) R = ((R.evalEval x y : ℚ) : ℂ) := by
  have h : (aevalAeval (R := ℚ) (x : ℂ) (y : ℂ)) = (Algebra.ofId ℚ ℂ).comp (aevalAeval x y) := by
    apply (aevalAevalEquiv ℚ ℂ).symm.injective
    simp
  rw [h, AlgHom.comp_apply, coe_aevalAeval_eq_evalEval]
  rfl

theorem shift (G : BinaryPolynomialImpl) (hm : G.Monic) (hq : ∀ q : ℚ[X], G.eval q ≠ 0) (a : ℚ)
    (hs : (G.map (evalRingHom a)).Separable) : ∃ G₁ : BinaryPolynomialImpl, G₁.Monic ∧
    (G₁.map (evalRingHom 0)).Separable ∧ (∀ q : ℚ[X], G₁.eval q ≠ 0) ∧
    ∀ s θ : ℚ, G₁.evalEval s θ = G.evalEval (s + a) θ := by
  set φ := compRingHom (X + C a : ℚ[X])
  have hφ : ∀ P : ℚ[X], (G.map φ).eval (φ P) = φ (G.eval P) := fun P => by
    rw [eval_map, eval₂_hom]
  refine ⟨G.map φ, hm.map _, ?_, ?_, ?_⟩
  · have : (evalRingHom (0 : ℚ)).comp φ = evalRingHom a := by
      ext <;> simp [φ]
    rwa [Polynomial.map_map, this]
  · intro q hq0Impl
    apply hq (q.comp (X - C a))
    have h1 : φ (q.comp (X - C a)) = q := by simp [φ, comp_assoc]
    have h2 : ∀ P : ℚ[X], (φ P).comp (X - C a) = P := fun P => by simp [φ, comp_assoc]
    rw [← h2 (G.eval _), ← hφ, h1, hq0Impl, zero_comp]
  · intro s θ
    have h1 : φ (C θ) = C θ := by simp [φ]
    rw [evalEval, ← h1, hφ, evalEval]
    simp [φ, eval_comp]

theorem supportBound_4 (δ B : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ (1 / n : ℝ) ≤ δ ∧ B * (1 / n : ℝ) ^ M ≤ δ := by
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => B * (1 / (n : ℝ)) ^ M) Filter.atTop (nhds 0) := by
    simpa [zero_pow (by omega : M ≠ 0)] using (h1.pow M).const_mul B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.eventually_gt_atTop 0).and
    ((h1.eventually (eventually_le_nhds hδ)).and (h2.eventually (eventually_le_nhds hδ))))
  exact ⟨N, hN⟩

theorem powerSeriesIdentity_4 (η : PowerSeries ℂ) (e M : ℕ) (hM : e + 1 ≤ M)
    (h : ¬ ∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) :
    PowerSeries.trunc M η = PowerSeries.trunc (e + 1) η ∧
      ((PowerSeries.trunc (e + 1) η : ℂ[X]) : PowerSeries ℂ) = η := by
  push Not at h
  constructor
  · ext j
    simp only [PowerSeries.coeff_trunc]
    split_ifs with h1 h2 h2
    · rfl
    · exact h j (by omega)
    · omega
    · rfl
  · ext j
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hj
    · rfl
    · exact (h j (by omega)).symm

theorem sMemEval (hE : PrimeWittVectorCondition_3) (hW : SubReadSurjReadData) (R : BinaryPolynomialImpl) (hm : R.Monic)
    (hs : (R.map (evalRingHom 0)).Separable) (hq : ∀ q : ℚ[X], R.eval q ≠ 0) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ θ : ℚ, R.evalEval (1 / (n : ℚ)) θ ≠ 0 := by
  classical
  obtain ⟨e, D, hD, hint⟩ := valuationLeMul R hm
  obtain ⟨η, hValueNonneg_21, hPowerSeries_19⟩ := hE R hm hs
  set W := R.natDegree * (e + 1)
  have h1 : ∀ i, ∃ M₀ : ℕ, (∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0) → ∀ M, M₀ ≤ M →
      ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
        ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M (η i)).eval (1 / l : ℂ)‖ ≤
          B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1 := by
    intro i
    by_cases hb : ∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0
    · obtain ⟨M₀, h⟩ := hW (η i) e D W hD hb
      exact ⟨M₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose M₀ hOneBound_23 using h1
  set M := e + 1 + ∑ i, M₀ i
  obtain ⟨B, δ, hδ, hLeMaxLeftIdentity_4⟩ := hPowerSeries_19 M
  have h2 : ∀ i, ∃ n₀ : ℕ, (∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0) → ∀ n, n₀ ≤ n →
      ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
        ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M (η i)).eval (1 / l : ℂ)‖ ≤
          B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1 := by
    intro i
    by_cases hb : ∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0
    · have hle : M₀ i ≤ M := by
        have := Finset.single_le_sum (f := M₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      obtain ⟨n₀, h⟩ := hOneBound_23 i hb M hle B
      exact ⟨n₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose n₀ hn₀ using h2
  have h3 : ∀ i, ∃ K : ℕ, ¬ (∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0) → ∀ n : ℕ,
      (∃ r : ℚ, (PowerSeries.trunc (e + 1) (η i)).eval (1 / (n : ℂ)) = r) → n ≤ K := by
    intro i
    by_cases hb : ∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0
    · exact ⟨0, fun h => absurd hb h⟩
    · have hp := (powerSeriesIdentity_4 (η i) e (e + 1) le_rfl hb).2
      obtain ⟨K, hK⟩ := (evalIdentity_228 R hq _ (aevalAevalEqZero_3 R (η i) (hValueNonneg_21 i) _ hp)).bddAbove
      exact ⟨K, fun _ n hn => hK hn⟩
  choose K hK using h3
  obtain ⟨N₁, hN₁⟩ := supportBound_4 δ B hδ M (by omega)
  set n₁ := N + N₁ + ∑ i, n₀ i + ∑ i, K i + 1
  by_contra hcon
  push Not at hcon
  choose! θ hθ using hcon
  have h4 : ∀ n ∈ Finset.Icc n₁ (n₁ + W), ∃ i, ‖(θ n : ℂ) - (PowerSeries.trunc M (η i)).eval
      (1 / (n : ℂ))‖ ≤ B * (1 / n : ℝ) ^ M ∧ ∀ θ' : ℂ, aevalAeval (1 / (n : ℂ)) θ' R = 0 →
        ‖θ' - θ n‖ ≤ δ → θ' = θ n := by
    intro n hn
    have hn1 : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨hpos, finsuppSingle_53, -⟩ := hN₁ n (by omega)
    have oneLeExpExp : aevalAeval (1 / (n : ℂ)) (θ n : ℂ) R = 0 := by
      have := aevalAevalIdentity_18 R (1 / n) (θ n)
      rw [hθ n (by omega)] at this
      push_cast at this
      exact this
    have hnorm : ‖(1 / (n : ℂ))‖ = (1 / n : ℝ) := by simp
    obtain ⟨i, hi1, hi2Impl⟩ := hLeMaxLeftIdentity_4 (1 / (n : ℂ)) (θ n) (by rw [hnorm]; exact finsuppSingle_53) oneLeExpExp
    exact ⟨i, by rw [hnorm] at hi1; exact hi1, hi2Impl⟩
  have : Nonempty (Fin R.natDegree) := ⟨(h4 n₁ (by simp)).choose⟩
  choose! ι hι using h4
  have h5 : ∀ n ∈ Finset.Icc n₁ (n₁ + W), ∃ j, e < j ∧ PowerSeries.coeff j (η (ι n)) ≠ 0 := by
    intro n hn
    by_contra hb
    obtain ⟨hi1, hi2Impl⟩ := hι n hn
    have hn1 : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨-, -, hPowerSeries_21⟩ := hN₁ n (by omega)
    obtain ⟨htrImpl, hp⟩ := powerSeriesIdentity_4 (η (ι n)) e M (by omega) hb
    have hex := aevalAevalEqZero_3 R _ (hValueNonneg_21 _) _ hp (1 / (n : ℂ))
    have heq := hi2Impl _ hex (by rw [norm_sub_rev, ← htrImpl]; linarith)
    have hle := hK (ι n) hb n ⟨θ n, heq⟩
    have := Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (ι n))
    omega
  have h6Impl : ∀ i : Fin R.natDegree,
      ((Finset.Icc n₁ (n₁ + W)).filter (fun n => ι n = i)).card ≤ e + 1 := by
    intro i
    rcases ((Finset.Icc n₁ (n₁ + W)).filter (fun n => ι n = i)).eq_empty_or_nonempty with
      hT | ⟨n, hn⟩
    · simp [hT]
    · have hLogBound_39 := Finset.mem_filter.mp hn
      have hb := h5 n hLogBound_39.1
      rw [hLogBound_39.2] at hb
      have hle : n₀ i ≤ n₁ := by
        have := Finset.single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine hn₀ i hb n₁ hle _ (Finset.filter_subset _ _) ?_
      intro l hl
      obtain ⟨hl1Impl, hl2Impl⟩ := Finset.mem_filter.mp hl
      have realInProof_36 : n₁ ≤ l := (Finset.mem_Icc.mp hl1Impl).1
      obtain ⟨m, hm'⟩ := hint l (by omega) (θ l) (hθ l (by omega))
      refine ⟨m, ?_⟩
      have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      have hDrestrict : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      have hq' : (m : ℂ) / (D * l ^ e) = (θ l : ℂ) := by
        rw [div_eq_iff (mul_ne_zero hDrestrict (pow_ne_zero _ hlc))]
        have : ((m : ℚ) : ℂ) = ((D * l ^ e * θ l : ℚ) : ℂ) := by rw [hm']
        push_cast at this
        rw [this]; ring
      rw [hq', ← hl2Impl]
      exact (hι l hl1Impl).1
  have h7 : Finset.Icc n₁ (n₁ + W) ⊆ Finset.univ.biUnion
      (fun i : Fin R.natDegree => (Finset.Icc n₁ (n₁ + W)).filter (fun n => ι n = i)) := by
    intro n hn
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨ι n, hn, rfl⟩
  have h8Impl := (Finset.card_le_card h7).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun i _ => h6Impl i)))
  simp only [Nat.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h8Impl
  omega

end ArithmeticDeductionCondition_2

theorem reduceShiftInProof : ArithmeticDeductionCondition_2 := by
  intro hE hW R hm hq
  obtain ⟨G, monicInProof_33, hGLeMul_2, ⟨a, hMvPolynomialEqZero⟩, emptyInProof_10⟩ := ArithmeticDeductionCondition_2.reduce R hm hq
  obtain ⟨G₁, hMeasurableConstIdentity, h1s, hChartEqIdeal, lamInProof_79⟩ := ArithmeticDeductionCondition_2.shift G monicInProof_33 hGLeMul_2 a hMvPolynomialEqZero
  have hS : {n : ℕ | ∀ θ : ℚ, G₁.evalEval (1 / (n : ℚ)) θ ≠ 0}.Infinite :=
    Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨n, hn, h⟩ := ArithmeticDeductionCondition_2.sMemEval hE hW G₁ hMeasurableConstIdentity h1s hChartEqIdeal N
      exact ⟨n, h, hn⟩
  refine ((hS.image (f := fun n : ℕ => 1 / (n : ℚ) + a) ?_).mono ?_)
  · intro x _ y _ hxy
    simpa using hxy
  · rintro s ⟨n, hn, rfl⟩ θ h0
    exact hn θ (by rw [lamInProof_79]; exact emptyInProof_10 _ _ h0)

end Arithmetic.Deduction.RationalValues
