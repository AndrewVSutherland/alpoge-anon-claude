module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates

@[expose] public section

namespace Arithmetic.V.CharZeroCondition
open NumberField Height Module AbcStatement MvPolynomial

private theorem emptyIdeal {σ : Type} [Fintype σ] :
    CharZeroAlgebraicIndependent_2 (γ := Empty) (⊥ : Ideal (MvPolynomial (Empty ⊕ σ) ℤ)) 1 (Fintype.card σ + 1) := by
  intro L _ _ c v _ T hT
  have h := Fintype.card_le_of_injective T hT.injective.of_comp
  rw [Fintype.card_fin] at h
  omega

private theorem idealMvPolynomial_70 {γ σ L : Type} [Field L] (c : γ → L) (v : σ → L) :
    AevalElimCondition_2 (⊥ : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) 1 c v := by
  refine ⟨fun f hf => ?_, by simp⟩
  rw [Ideal.mem_bot.mp hf, map_zero]

private theorem valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  simp only [PointImpl.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem unfoldCoordinate : FramesCondition_6 := by
  classical
  unfold FramesCondition_6 PairNumberFieldCondition_2
  intro mvPolynomialDistinct coordinate le 𝒟 all P B _ u hu hj ε hε
  let 𝒰 : FramesImpl P := { B := B, u := u, ne_zero := hu, valueNeZero_18 := hj }
  obtain ⟨G, hG⟩ := all P 𝒰 ε hε (Fintype.card 𝒰.CardCarrier + 1) Empty ⊥ 1 emptyIdeal
  obtain ⟨G₁, C₁, hC₁, hR⟩ := mvPolynomialDistinct P.K (Fin (P.M + 1)) P.x
    (Finset.univ.image fun β => P.matrixDet (u β)) (fun f _ => by rw [P.hIntermediateFieldEqTop]; exact IntermediateField.mem_top)
  refine ⟨G ∪ G₁, fun d hd => ?_⟩
  obtain ⟨ρ, hρ, hex⟩ := hG d hd
  refine ⟨(Fintype.card B : ℝ) * d * C₁ * (1 + (P.M + 1) / ρ), ?_⟩
  intro F _ _ hF z hz _ a b
  subst hF
  show infinitePlaceMult _ _ a b ≤ ε * _ + _ * (1 + Real.log |(discr F : ℝ)|)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hx0 : z.val (P.x 0) = 1 := by rw [P.x_zero, valuationEqOne]
  have hcoord : ∀ i, logHeight₁ (z.val (P.x i)) ≤ logHeight fun i => z.val (P.x i) :=
    coordinate F P.M (fun i => z.val (P.x i)) hx0
  have hH : 0 ≤ logHeight fun i => z.val (P.x i) := by
    have h := hcoord 0
    rwa [hx0, logHeight₁_one] at h
  have hC : 0 ≤ (Fintype.card B : ℝ) * (finrank ℚ F : ℕ) * C₁ * (1 + (P.M + 1) / ρ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC₁) (by positivity)
  have hValuationLeOne := hex F rfl z Empty.elim (fun g hg => hz g (Finset.mem_union_left _ hg)) (fun j => j.elim)
    (idealMvPolynomial_70 _ _)
  simp only [FramesImpl.LogDiscrCondition, not_and, not_exists, not_lt] at hValuationLeOne
  by_cases hcaseImpl : 1 + Real.log |(discr F : ℝ)| ≤ ρ * evalIff P z
  · have h := hValuationLeOne hcaseImpl a b
    nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]
  · have hlt := not_le.mp hcaseImpl
    have hS : evalIff P z ≤ (1 + Real.log |(discr F : ℝ)|) / ρ :=
      (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact hlt.le)
    have hsum : ∑ i, ht (z.val (P.x i)) ≤ (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by
      calc ∑ i, ht (z.val (P.x i)) ≤ ∑ _i : Fin (P.M + 1), (1 + Real.log |(discr F : ℝ)|) / ρ := by
            refine Finset.sum_le_sum fun i _ => le_trans ?_ hS
            show logHeight₁ (z.val (P.x i)) / finrank ℚ F ≤ logHeight (fun i => z.val (P.x i)) / finrank ℚ F
            gcongr
            exact hcoord i
        _ = (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by simp
    have key : 1 + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) ≤
        (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by
      have e : (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) =
          (1 + Real.log |(discr F : ℝ)|) + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by ring
      rw [e]
      linarith
    have htermImpl : ∀ β, logHeight₁ (z.val (P.matrixDet (u β))) ≤
        (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by
      intro β
      have h1 := hR F z (fun g hg => hz g (Finset.mem_union_right _ hg)) (P.matrixDet (u β))
        (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      have h2 : logHeight₁ (z.val (P.matrixDet (u β))) =
          (finrank ℚ F : ℝ) * ht (z.val (P.matrixDet (u β))) := by
        rw [AbcStatement.ht]
        field_simp
      calc logHeight₁ (z.val (P.matrixDet (u β)))
          = (finrank ℚ F : ℝ) * ht (z.val (P.matrixDet (u β))) := h2
        _ ≤ (finrank ℚ F : ℝ) * (C₁ * (1 + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁)) hd0Impl.le
        _ ≤ (finrank ℚ F : ℝ) * (C₁ * ((1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hC₁) hd0Impl.le
        _ = (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by ring
    have hle := le F B (Fin P.n) (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b
    have hRangeEqInfinitePlace : ∑ β, logHeight₁ (z.val (P.matrixDet (u β))) ≤
        ∑ _β : B, (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) :=
      Finset.sum_le_sum fun β _ => htermImpl β
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hRangeEqInfinitePlace
    have hLogHeightEqMulNonneg : 0 ≤ ε * logHeight (fun i => z.val (P.x i)) := mul_nonneg hε.le hH
    have e : (Fintype.card B : ℝ) * (finrank ℚ F : ℕ) * C₁ * (1 + (P.M + 1) / ρ) *
        (1 + Real.log |(discr F : ℝ)|) = (Fintype.card B : ℝ) * ((finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) *
        (1 + Real.log |(discr F : ℝ)|)) := by ring
    rw [e]
    linarith

end Arithmetic.V.CharZeroCondition
