module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.PosIffNeZeroHQTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

set_option maxHeartbeats 800000 in
theorem neZeroBound {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)]
    (ha : e.SignIdentityWittVectorCondition a q) (ha2Impl : a ≤ 2) {Hn lo U : ℝ} (hHn : 1 ≤ Hn) (hT : 2 ≤ sc.T)
    (hq : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U)
    (Q' : σ → ℕ) [∀ α, NeZero (Q' α)] (hQ' : ∀ α, (e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10 ≤ Q' α)
    (hLoLeLog_4 : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - Real.log Hn - 20 * Real.log sc.T) :
    ∃ (Q₀ : σ → ℕ) (_ : ∀ α, NeZero (Q₀ α)) (_ : ∀ α, NeZero (e.matrixInProof_10 a Q₀ α)),
      e.SignIdentityWittVectorCondition a Q₀ ∧ (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U) ∧
      (∀ α, (Q' α : ℝ) * sc.T ^ 4 ≤ e.matrixInProof_10 a Q₀ α) ∧
      (∀ α, lo ≤ Real.log (e.matrixInProof_10 a Q₀ α) ∧ Real.log (e.matrixInProof_10 a Q₀ α) ≤ U) ∧
      ∀ π, Hn * sc.T ^ 4 * Q₀ (e.lo π) ≤ Q₀ (e.up π) := by
  classical
  have hT0Impl : (0:ℝ) < sc.T := by linarith
  have ha0 : 0 < a := ha.1
  have hHbound : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have hHbound_6 : (a:ℝ) ≤ 2 := by exact_mod_cast ha2Impl
  have hHnNonneg : (0:ℝ) < Hn := by linarith
  have hs : (0:ℝ) < sc.T ^ 10 := by positivity
  set u : ℝ := sc.T ^ 4 with hu
  have hPowEqPowLePowLeft_20 : (16:ℝ) ≤ u := by
    have h : (2:ℝ) ^ 4 ≤ sc.T ^ 4 := by gcongr
    rw [hu]; norm_num at h; linarith
  have hQ1Impl : ∀ β, (1:ℝ) ≤ Q' β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q' β))
  have hq1Impl : ∀ β, (1:ℝ) ≤ q β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q β))
  have hbound : ∀ β, (Q' β : ℝ) * Hn * u ^ 5 ≤ Real.exp U := by
    intro β
    have h := (hLoLeLog_4 β).2
    have hQp : (0:ℝ) < Q' β := by linarith [hQ1Impl β]
    have hpos : (0:ℝ) < (Q' β : ℝ) * Hn * u ^ 5 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hu, Real.log_pow]
    push_cast
    linarith
  have key : ∀ X : ℝ, 0 ≤ X → X * Hn * u ^ 5 ≤ Real.exp U →
      8 * (X * u) ≤ Real.exp U ∧ 40 * (Hn * u ^ 2 * X) ≤ Real.exp U := by
    intro X hX h
    have h4 : (16:ℝ) ^ 4 ≤ u ^ 4 := by gcongr
    have h3 : (16:ℝ) ^ 3 ≤ u ^ 3 := by gcongr
    have hPowIdentity_10 : 8 ≤ Hn * u ^ 4 := by nlinarith
    have hu3 : 40 ≤ u ^ 3 := by nlinarith
    have hXLeExp : 0 ≤ X * u := mul_nonneg hX (by linarith)
    have hMvPolynomialNeMulNeZero_2 : 0 ≤ Hn * u ^ 2 * X := mul_nonneg (by positivity) hX
    constructor
    · calc 8 * (X * u) = (X * u) * 8 := by ring
        _ ≤ (X * u) * (Hn * u ^ 4) := mul_le_mul_of_nonneg_left hPowIdentity_10 hXLeExp
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
    · calc 40 * (Hn * u ^ 2 * X) = (Hn * u ^ 2 * X) * 40 := by ring
        _ ≤ (Hn * u ^ 2 * X) * u ^ 3 := mul_le_mul_of_nonneg_left hu3 hMvPolynomialNeMulNeZero_2
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
  have hExpBound_21 : ∀ (x : ℕ) (β : σ), (Q' β : ℝ) ≤ x → (x : ℝ) ≤ Real.exp U →
      lo ≤ Real.log x ∧ Real.log x ≤ U := by
    intro x β h1 h2
    have hx : (0:ℝ) < x := lt_of_lt_of_le (by linarith [hQ1Impl β]) h1
    refine ⟨le_trans (hLoLeLog_4 β).1 (Real.log_le_log (by linarith [hQ1Impl β]) h1), ?_⟩
    have := Real.log_le_log hx h2
    rwa [Real.log_exp] at this
  have matrixEqMul_19 : ∀ (r : σ → ℕ) (π : Pl), e.matrixInProof_10 a r (e.up π) = a * r (e.up π) := by
    intro r π; simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.up]
  have matrixIdentity_190 : ∀ (r : σ → ℕ) (π : Pl), e.matrixInProof_10 a r (e.lo π) = r (e.lo π) / a := by
    intro r π; simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.lo]
  have hMatrixEqInr : ∀ (r : σ → ℕ) (j : rInProof_4), e.matrixInProof_10 a r (e (Sum.inr j)) = r (e (Sum.inr j)) := by
    intro r j; simp [InjectiveElimCondition.matrixInProof_10]
  obtain ⟨c, hc⟩ : ∃ c : σ → ℕ, ∀ β, c β = ⌈(Q' β : ℝ) * u⌉₊ := ⟨_, fun _ => rfl⟩
  have hclImpl : ∀ β, (Q' β : ℝ) * u ≤ c β := fun β => by rw [hc]; exact Nat.le_ceil _
  have hcu : ∀ β, (c β : ℝ) ≤ 2 * ((Q' β : ℝ) * u) := fun β => by
    have h1 : (1:ℝ) ≤ Q' β * u := by nlinarith [hQ1Impl β]
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Q' β * u by linarith)
    rw [hc]; linarith
  obtain ⟨d, hd⟩ : ∃ d : Pl → ℕ, ∀ π, d π = ⌈Hn * u * ((a * c (e.lo π) : ℕ) : ℝ)⌉₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q₀, inrInProof_38⟩ : ∃ Q₀ : σ → ℕ, ∀ α, Q₀ α = Sum.elim
      (fun p : Pl × Fin 2 => if p.2 = 0 then c α + d p.1 else a * c α) (fun _ => c α) (e.symm α) :=
    ⟨_, fun _ => rfl⟩
  have hExpEqCeilLtAddOne_2 : ∀ π, Q₀ (e.up π) = c (e.up π) + d π := by
    intro π; rw [inrInProof_38]; simp [InjectiveElimCondition.up]
  have hPosOfNeZeroIdentity : ∀ π, Q₀ (e.lo π) = a * c (e.lo π) := by
    intro π; rw [inrInProof_38]; simp [InjectiveElimCondition.lo]
  have hInrIdentity_40 : ∀ j, Q₀ (e (Sum.inr j)) = c (e (Sum.inr j)) := by
    intro j; rw [inrInProof_38]; simp
  have hallImpl : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ (Q' α : ℝ) ≤ Q₀ α ∧ (Q₀ α : ℝ) ≤ Real.exp U ∧
      (Q' α : ℝ) * u ≤ e.matrixInProof_10 a Q₀ α ∧ (e.matrixInProof_10 a Q₀ α : ℝ) ≤ Real.exp U := by
    have hupImpl : ∀ π, (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.up π) ∧ (Q' (e.up π) : ℝ) ≤ Q₀ (e.up π) ∧
        (Q₀ (e.up π) : ℝ) ≤ Real.exp U ∧ (Q' (e.up π) : ℝ) * u ≤ e.matrixInProof_10 a Q₀ (e.up π) ∧
        (e.matrixInProof_10 a Q₀ (e.up π) : ℝ) ≤ Real.exp U := by
      intro π
      have h := hQ' (e.up π)
      rw [matrixEqMul_19] at h
      push_cast at h
      rw [matrixEqMul_19, hExpEqCeilLtAddOne_2]
      push_cast
      have hAevalEqZero_3 := hQ1Impl (e.up π)
      have hQl := hQ1Impl (e.lo π)
      have hcl1 := hclImpl (e.up π)
      have hInrIdentity_43 := hcu (e.up π)
      have hHbound_5 := hcu (e.lo π)
      have hd0Impl : (0:ℝ) ≤ d π := Nat.cast_nonneg _
      have hLogLePow_13 : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q' (e.up π) := by
        have : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ a * q (e.up π) * sc.T ^ 10 := by
          have : (0:ℝ) ≤ q (e.up π) * sc.T ^ 10 := by positivity
          nlinarith
        linarith
      have hInrIdentity_61 : (Q' (e.up π) : ℝ) ≤ Q' (e.up π) * u := by nlinarith
      have hac : (a : ℝ) * c (e.lo π) ≤ 4 * ((Q' (e.lo π) : ℝ) * u) := by
        have : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
        nlinarith
      have hdle : (d π : ℝ) ≤ 5 * (Hn * u ^ 2 * Q' (e.lo π)) := by
        have h2 := Nat.ceil_lt_add_one
          (show (0:ℝ) ≤ Hn * u * ((a * c (e.lo π) : ℕ) : ℝ) by positivity)
        rw [← hd] at h2
        push_cast at h2
        have h3 : Hn * u * ((a : ℝ) * c (e.lo π)) ≤ Hn * u * (4 * ((Q' (e.lo π) : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hac (by positivity)
        have h4 : (1:ℝ) ≤ Hn * u ^ 2 * Q' (e.lo π) := by
          have : (1:ℝ) ≤ u ^ 2 := by nlinarith
          have : (1:ℝ) ≤ Hn * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have k1Impl := (key _ (by linarith) (hbound (e.up π))).1
      have k2Impl := (key _ (by linarith) (hbound (e.lo π))).2
      have hsum : (c (e.up π) : ℝ) + d π ≤ Real.exp U / 2 := by nlinarith
      have hRangeEqSumNonneg : (0:ℝ) ≤ (c (e.up π) : ℝ) + d π := by positivity
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    have hlo : ∀ π, (q (e.lo π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.lo π) ∧ (Q' (e.lo π) : ℝ) ≤ Q₀ (e.lo π) ∧
        (Q₀ (e.lo π) : ℝ) ≤ Real.exp U ∧ (Q' (e.lo π) : ℝ) * u ≤ e.matrixInProof_10 a Q₀ (e.lo π) ∧
        (e.matrixInProof_10 a Q₀ (e.lo π) : ℝ) ≤ Real.exp U := by
      intro π
      obtain ⟨m, hm⟩ := ha.2 π
      have h := hQ' (e.lo π)
      rw [matrixIdentity_190, hm, Nat.mul_div_cancel_left m ha0] at h
      rw [matrixIdentity_190, hPosOfNeZeroIdentity, Nat.mul_div_cancel_left _ ha0, hm]
      push_cast
      have hQl := hQ1Impl (e.lo π)
      have hcl1 := hclImpl (e.lo π)
      have hInrIdentity_43 := hcu (e.lo π)
      have hc0 : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
      have hInrIdentity_61 : (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      have k1Impl := (key _ (by linarith) (hbound (e.lo π))).1
      have hm0 : (0:ℝ) ≤ m * sc.T ^ 10 := by positivity
      have hac : (c (e.lo π) : ℝ) ≤ a * c (e.lo π) := by nlinarith
      refine ⟨?_, by linarith, by nlinarith, hcl1, by linarith⟩
      have : (a : ℝ) * m * sc.T ^ 10 ≤ 2 * (m * sc.T ^ 10) := by nlinarith
      have : 2 * (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      nlinarith
    have hidImpl : ∀ j, (q (e (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ (e (Sum.inr j)) ∧
        (Q' (e (Sum.inr j)) : ℝ) ≤ Q₀ (e (Sum.inr j)) ∧ (Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U ∧
        (Q' (e (Sum.inr j)) : ℝ) * u ≤ e.matrixInProof_10 a Q₀ (e (Sum.inr j)) ∧
        (e.matrixInProof_10 a Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U := by
      intro j
      have h := hQ' (e (Sum.inr j))
      rw [hMatrixEqInr] at h
      rw [hMatrixEqInr, hInrIdentity_40]
      have hQl := hQ1Impl (e (Sum.inr j))
      have hcl1 := hclImpl (e (Sum.inr j))
      have hInrIdentity_43 := hcu (e (Sum.inr j))
      have hInrIdentity_61 : (Q' (e (Sum.inr j)) : ℝ) ≤ Q' (e (Sum.inr j)) * u := by nlinarith
      have k1Impl := (key _ (by linarith) (hbound (e (Sum.inr j)))).1
      refine ⟨by linarith, by linarith, by linarith, hcl1, by linarith⟩
    intro α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact hupImpl π
      · exact hlo π
    · exact hidImpl j
  refine ⟨Q₀, fun α => ⟨?_⟩, fun α => ⟨?_⟩, ⟨ha.1, fun π => ?_⟩, fun α => (hallImpl α).1,
    fun α => hExpBound_21 _ α (hallImpl α).2.1 (hallImpl α).2.2.1, fun α => (hallImpl α).2.2.2.1,
    fun α => hExpBound_21 _ α (by nlinarith [(hallImpl α).2.2.2.1, hQ1Impl α]) (hallImpl α).2.2.2.2, fun π => ?_⟩
  · have h1 : (0:ℝ) < Q₀ α := lt_of_lt_of_le (mul_pos (by linarith [hq1Impl α]) hs) (hallImpl α).1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · have h1 : (0:ℝ) < e.matrixInProof_10 a Q₀ α :=
      lt_of_lt_of_le (mul_pos (by linarith [hQ1Impl α]) (by linarith)) (hallImpl α).2.2.2.1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · rw [hPosOfNeZeroIdentity]; exact dvd_mul_right a _
  · rw [hPosOfNeZeroIdentity, hExpEqCeilLtAddOne_2, hd]
    have h1 := Nat.le_ceil (Hn * u * ((a * c (e.lo π) : ℕ) : ℝ))
    have h0 : (0:ℝ) ≤ c (e.up π) := Nat.cast_nonneg _
    push_cast at h1 ⊢
    linarith

end ArtinLSeries.BoxShearEstimates.PosIffNeZeroHQTheory
