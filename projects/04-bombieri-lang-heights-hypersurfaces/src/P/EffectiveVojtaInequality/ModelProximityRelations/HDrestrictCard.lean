module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.UnivCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement Height
open Arithmetic.WittVectorMethod.Core (ModelInProof)

theorem hDrestrictCard : UnivCondition_7 := by
  intro hRootInProof_4 argumentInProof_44 argumentInProof_86 hGG γ Φ B _ _ _ s 𝓜 I hs logHeightInProof_19 logHeightInProof_23 δ hδ C
  obtain ⟨D, c₀, hDrestrict⟩ := hRootInProof_4 γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, hHDrestrict⟩ := hDrestrict l
  obtain ⟨e, he⟩ := argumentInProof_44 γ Φ B s 𝓜 I logHeightInProof_19 logHeightInProof_23 n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', hLamBound_4, hMaxInProof_4⟩ := he {κ | κ.NatAbsMinCondition l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (argumentInProof_86 Φ B s l c₀ W (W * d + 1)) (hHDrestrict (W * d + 1) I logHeightInProof_19) r hr
  have hToRealEqENNReal : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min hLamBound_4 (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v hquotInProof logHeightInProof_20 hc hValuePos_4 hvImpl hDl hW hNormLeMul a b hclosedInProof
  have reflInProof_14 : IsUnit (derivationInProof_2 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDl
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (logHeightInProof_19 F c t ϑ v logHeightInProof_20 reflInProof_14 hW hNormLeMul).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', hOrdNonneg⟩ :=
    hGG γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at hOrdNonneg
  have hd1Impl : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min hLamBound_4 (by positivity)
  have hmAImpl : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hToRealEqENNReal]; exact_mod_cast Nat.succ_pos _
  have hIsLocalRingEqIdeal : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have hJImpl : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have expInProof_149 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := hvImpl f
    simp only [AbcStatement.ht, hd] at h
    have hd0Impl : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ hd0Impl] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hd0Impl.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => expInProof_149 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hClosedBallMembership : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have hq0Impl : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hq1Impl : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hToRealEqENNReal]; push_cast; linarith
  have coefficientNormInProof : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH hq0Impl]
  have hT2Impl : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have hWEqPolynomial : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left hquotInProof hWEqPolynomial
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right hmAImpl (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hWEqPolynomial, mul_le_mul_of_nonneg_right hq1Impl (by linarith : (0 : ℝ) ≤ J)]
  have hDMemJ : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hclosedInProof (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl hDMemJ
  have frameInProof_2 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine hMaxInProof_4 F hd J c t ϑ v u a' b' (hquotInProof.trans ?_) logHeightInProof_20 (fun g => (hc g).trans ?_) hValuePos_4 hvImpl ?_ hDl hW hNormLeMul
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at hOrdNonneg
    have hMulEqLeMulOfOneLeLeft_17 : J ≤ d * J := by nlinarith
    linarith

end Arithmetic.V.FinitePlaceCoreTheory
