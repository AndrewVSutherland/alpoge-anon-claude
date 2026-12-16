module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private lemma bNeAlgebraMap_2 {L E W : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup W] [Module E W] {ω ω' dimInProof_29 : W} {a a' : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ω = algebraMap L E a • dimInProof_29) (h' : ω' = algebraMap L E a' • dimInProof_29) :
    ∃ b : L, b ≠ 0 ∧ ω = algebraMap L E b • ω' := by
  refine ⟨a / a', div_ne_zero ha ha', ?_⟩
  rw [h, h', smul_smul, ← map_mul, div_mul_cancel₀ a ha']

private lemma infinitePlaceNeZero {g M : ℕ} {L : Type} [Field L] {i : L →+* ℂ}
    {y : CharZeroDerivationRankGermData g M → L} {τ : Matrix (Fin g) (Fin g) ℂ} {infinitePlaceInProof : ℂ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hInfinitePlaceNonneg : expInProof M τ = infinitePlaceInProof • (i ∘ y))
    (hlowImpl : b₀ ≤ (⨆ c, ‖expInProof M τ c‖) ^ 4 * (τ.map Complex.im).det) : infinitePlaceInProof ≠ 0 := by
  rintro rfl
  rw [hInfinitePlaceNonneg] at hlowImpl
  simp only [zero_smul, Pi.zero_apply, norm_zero, Real.iSup_const_zero] at hlowImpl
  norm_num at hlowImpl
  linarith

theorem mulPosHprop : ArithmeticAbelianHeightsCondition_278 := by
  intro hclosedInProof_8 hNF adicAbvInProof hTS hTR g
  obtain ⟨M₁, hM₁, hHconst_4⟩ := hNF g
  obtain ⟨M₂, hM₂, hHconst_5⟩ := adicAbvInProof g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdivImpl τ hτ L _ _ i y hprop hζ hdefImpl F _ _ ρ hcone m m' hm hm'
  obtain ⟨N₁, δ, b₀, -, hb₀, -, hlowImpl, hconst, -, hsep⟩ :=
    hHconst_5 M hM (dvd_trans (dvd_mul_left M₂ M₁) hdivImpl)
  obtain ⟨m₀, hm₀⟩ := hHconst_4 M hM (dvd_trans (dvd_mul_right M₁ M₂) hdivImpl) τ hτ L i y hprop hζ F ρ
    hcone
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hprop
  have hε : expInProof_14 (g := g) M 1 = fun _ => 1 := funext ((hTS g M hM 1).2.2)
  have hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [hTR]; exact hcone
  have helimInProof := hm₀ i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
    (fun c => ((hTS g M hM 1).2.1 c).symm) τ infinitePlaceInProof hτ (by rw [hε]; exact hkerImpl)
    (by funext c; simp only [hε, Equiv.refl_apply, one_mul]; exact congrFun hInfinitePlaceNonneg c)
  rw [hε] at helimInProof
  have hInfinitePlaceDistinct : infinitePlaceInProof ≠ 0 := infinitePlaceNeZero hb₀ hInfinitePlaceNonneg (hlowImpl τ hτ)
  have hc₀ : infinitePlaceInProof ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hInfinitePlaceDistinct) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm : ∀ c : CharZeroDerivationRankGermData g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => norm_one
  have hsepImpl := hsep τ hτ L i y ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ F ρ hcone i τ (Equiv.refl _) (fun _ => 1) hτ hnorm hkerImpl
  have hconst' := hconst τ hτ L i y ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ hζ hdefImpl F ρ hcone i τ (Equiv.refl _) (fun _ => 1)
    hτ hnorm hkerImpl
  obtain ⟨a, ha, charZeroSubEqZero⟩ :=
    hclosedInProof_8 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m m₀ _ hτ hnorm hkerImpl hsepImpl hconst' hc₀
      helimInProof hm
  obtain ⟨a', ha', hDistEqBy_6⟩ :=
    hclosedInProof_8 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m' m₀ _ hτ hnorm hkerImpl hsepImpl hconst' hc₀
      helimInProof hm'
  exact bNeAlgebraMap_2 ha ha' charZeroSubEqZero hDistEqBy_6

end Arithmetic.AbelianHeights
