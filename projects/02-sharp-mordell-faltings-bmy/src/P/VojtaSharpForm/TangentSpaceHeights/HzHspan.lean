import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V.GrowthSteps
open AbcStatement (ht)
open Fintype (card)

namespace ArithmeticCondition_399

theorem mulGt_92 {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.ValuationIdentityElimCondition c t ϑ z) : 𝒮.ValuationIdentityElimCondition c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', hvImpl⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact hvImpl i

theorem isIntegralZeroExpPos {E : Type} [Field E] (b : ℝ) : IsIntegralExpCondition b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩

theorem expLeExp_2 {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : ElimFinitePlaceCondition 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    ElimFinitePlaceCondition 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI hvImpl l => ⟨(h.2 I v hI hvImpl l).1,
    fun w hw => ((h.2 I v hI hvImpl l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩

theorem powBoundInProof_342 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem powBoundInProof_1165 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem oneLeMax (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh

end ArithmeticCondition_399

open ArithmeticCondition_399 in
theorem hzHspan : ArithmeticCondition_399 := by
  intro existsMemOfMeasureNeZeroOfAe argumentInProof_38 naturalInProof_50 γ σ _ _ _ s r N 𝒮 ρ c h hh sizeDim_6
  obtain ⟨E, _, _, n, y, z, q, t₀, germInProof_16, hW, hE, hy, hn, hyh, hzy, hq⟩ := sizeDim_6
  obtain ⟨D, hD, hLogEqLogNonneg_3, hDy⟩ := existsMemOfMeasureNeZeroOfAe E N h y hE hy hh hyh
  have hb := oneLeMax N hh
  have listHeightLog : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', hspanImpl⟩ := argumentInProof_38 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ germInProof_16
    _ hb hE (fun i k => hDy _ (hzy i k)) (mulGt_92 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (powBoundInProof_342 N listHeightLog), ⟨E, inferInstance, inferInstance, t₀, germInProof_16,
    hW.2.1, hspanImpl⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, IsIntegralExpCondition (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact isIntegralZeroExpPos _
    · exact hDy _ hmem
  exact expLeExp_2 (naturalInProof_50 F γ σ E s r n N D 𝒮 ρ c z q t₀ germInProof_16 _ (ω p) (i p) (z' p) t ϑ hW hE hn hb hD hLogEqLogNonneg_3
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (powBoundInProof_1165 N listHeightLog)

end Arithmetic.V.SharpForm
