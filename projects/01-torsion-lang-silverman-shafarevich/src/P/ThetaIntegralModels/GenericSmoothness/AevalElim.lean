module
public import P.ThetaIntegralModels.GenericSmoothness.CharZeroDerivationRankGermDataErase
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

abbrev MvPolynomialCarrier_5 (g M : ℕ) : Type := MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℚ

def elimInProof_79 (g M : ℕ) : Option (CharZeroDerivationRankGermData g M) → ℕ := fun o => o.elim 0 fun _ => 1

def aevalElim_7 (g M : ℕ) : MvPolynomialCarrier_5 g M →ₐ[ℚ] subalgebraOpens g :=
  aeval fun o => o.elim (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) (expInProof_5 M)

def aevalElim_5 {M : ℕ} (v : CharZeroDerivationRankGermData g M → ℂ) : MvPolynomialCarrier_5 g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (expInProof_7 M) v

def aevalElim_6 {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : MvPolynomialCarrier_5 (g' + 1) M →ₐ[ℚ] subalgebraOpens g' :=
  aeval fun o => o.elim (algebraMap ℂ (subalgebraOpens g') (expInProof_7 M))
    fun a => if (a.1 j : ℕ) = 0 then expInProof_5 M (a.erase j) else 0

abbrev EquivPermCarrier_3 (g M : ℕ) : Type := Equiv.Perm (CharZeroDerivationRankGermData g M) × (CharZeroDerivationRankGermData g M → Fin (8 * M ^ 2))

def aevalElim_8 {M : ℕ} (s : EquivPermCarrier_3 g M) : MvPolynomialCarrier_5 g M →ₐ[ℚ] MvPolynomialCarrier_5 g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem aevalElimMembership (M : ℕ) (r : MvPolynomialCarrier_5 g M) : aevalElim_7 g M r ∈ subalgebraSubalgebraOpens g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (subalgebraSubalgebraOpens g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [aevalElim_7] using algebraMapMembership_5 (g := g) M
    · simpa [aevalElim_7] using expMembership_3 M a

private theorem aevalBound_12 {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
    (p : MvPolynomial (Option σ) ℚ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ v w : σ → ℂ, (∀ a, ‖v a‖ ≤ B) → (∀ a, ‖w a‖ ≤ B) →
      ‖aeval (fun o => o.elim ζ v) p‖ ≤ K ∧
        ‖aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p‖ ≤ L * ∑ a, ‖v a - w a‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨‖(algebraMap ℚ ℂ q)‖, 0, norm_nonneg _, le_rfl, fun v w _ _ => ⟨?_, ?_⟩⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | add p q hp hq =>
    obtain ⟨K₁, L₁, hK₁, hL₁, h₁⟩ := hp
    obtain ⟨K₂, L₂, hK₂, hL₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w hvImpl hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w hvImpl hw).1 (h₂ v w hvImpl hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w hvImpl hw).2 (h₂ v w hvImpl hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w hvImpl hw => ?_⟩
    have hx : ∀ u : σ → ℂ, (∀ a, ‖u a‖ ≤ B) → ‖(o.elim ζ u : ℂ)‖ ≤ R := by
      intro u hu
      rcases o with _ | a
      · exact le_max_left _ _
      · exact (hu a).trans (le_max_right _ _)
    have hS : 0 ≤ ∑ a, ‖v a - w a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : ‖(o.elim ζ v : ℂ) - o.elim ζ w‖ ≤ ∑ a, ‖v a - w a‖ := by
      rcases o with _ | a
      · simpa using hS
      · exact Finset.single_le_sum (f := fun a => ‖v a - w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    obtain ⟨hPv, hNatDegreeLeN⟩ := h v w hvImpl hw
    have hMvPolynomialEqZero_2 := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul hPv (hx v hvImpl) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul hPv hd (norm_nonneg _) hK)
              (mul_le_mul hNatDegreeLeN (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem aevalElimEqZero {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : MvPolynomialCarrier_5 (g' + 1) M) (hr : aevalElim_6 M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : SiegelCondition c τ) : aevalElim_5 (matrixErase M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := matrixIdentity_48 (hτ.matrixInProof_595 j).1 1
  have hc : ((Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x).restrictScalars ℚ).comp (aevalElim_6 M j) =
      aevalElim_5 (matrixErase M j τ) := by
    unfold aevalElim_6 aevalElim_5
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, matrixErase]
      split_ifs
      · show (expInProof_5 M (a.erase j)).1 x = _
        rw [expEqMatrix, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem aevalElimIdentity_3 (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : MvPolynomialCarrier_5 (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (elimInProof_79 (g' + 1) M) d → aevalElim_6 M j r = 0 →
        ∃ C : ℝ, ∀ τ, SiegelCondition c τ →
          ‖aevalElim_5 (expInProof M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', hdegImpl⟩ := matrixEraseLeExp g' hc
  obtain ⟨B₁, hB₁⟩ := normLeC_2 (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := normLeC_2 g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hdegImpl M hM
  obtain ⟨K, L, -, hL, hKL⟩ := aevalBound_12 (max B₁ B₀) (expInProof_7 M) r
  refine ⟨L * (Fintype.card (CharZeroDerivationRankGermData (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have hvImpl : ∀ a, ‖expInProof M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖matrixErase M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold matrixErase
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.matrixInProof_595 j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hzeroImpl := aevalElimEqZero j r hr hτ
  have hsum : ∑ a, ‖expInProof M τ a - matrixErase M j τ a‖ ≤
      Fintype.card (CharZeroDerivationRankGermData (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : CharZeroDerivationRankGermData (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ hvImpl hw).2
  change ‖aevalElim_5 (expInProof M τ) r - aevalElim_5 (matrixErase M j τ) r‖ ≤ _ at h
  rw [hzeroImpl, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (CharZeroDerivationRankGermData (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end Arithmetic.AbelianHeights
