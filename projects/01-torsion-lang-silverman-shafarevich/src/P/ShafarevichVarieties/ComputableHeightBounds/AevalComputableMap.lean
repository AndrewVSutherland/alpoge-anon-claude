import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.DerivationsAtValuations.Mono

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces (DerivationMvPolynomialCondition CardNatAbsCondition)
open SmoothHypersurfaces.EffectiveFormImpl (valuationLePow)

theorem aevalComputableMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableMonotoneCondition_2 → MatrixCoeffCondition → FinrankDiscrCondition_4 → AevalCoeffCondition_2 → NumberFieldFinrankCondition_121 → ComputableFinrankCondition_2 := by
  rintro o e cm ⟨computableInProof_173, k4, h4⟩ ⟨G₂, k2Impl, h2⟩ ⟨G₃, k3, h3⟩ ⟨G₁, k1Impl, h1⟩
  have submoduleInProof_8 := o.aevalInProof
  obtain ⟨g₁, k5, finsuppAntidiagIffDegree, le⟩ := cm G₁ k1Impl
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.searchInProof _ _).2 a b).1
  have traceEqMul_2 : Computable fun σ => computableInProof_173 σ + g₁ σ + G₃ σ + G₂ σ + σ + 2 := ad (ad (ad (ad (ad k4 k5) k3) k2Impl) Computable.id) (Computable.const 2)
  refine ⟨G₁, k1Impl, _, ((e.searchInProof _ _).2 traceEqMul_2 traceEqMul_2).2.1, ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF hb M H hM H1 hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l2Impl : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 σ s N n d a b K F hσ ha hF M H hM H1 hG ge
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at l2Impl hH hg ⊢
  have B := fun c c' k => e.searchInProof_2 c c' _ (finrank ℚ K) k X X r1 hH
  have b1Impl : ∀ c, 1 ≤ valuationLePow c (finrank ℚ K) X := fun c => hH.trans (B c 0 0).1
  have b0Impl : ∀ c, 0 ≤ valuationLePow c (finrank ℚ K) X := fun c => zero_le_one.trans (b1Impl c)
  have boundedDegreeRename_2 : ∀ c c', c ≤ c' → valuationLePow c (finrank ℚ K) X ≤ valuationLePow c' (finrank ℚ K) X := fun c c' l => (B c c' 0).2.2.1 l le_rfl le_rfl
  have toAffinePoint := fun c c' => ((B c c' 1).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨D, D0Impl, IdealBindTheory, io⟩ := h3 σ s N n d a b K F hσ ha hF hb M g _ (b1Impl _) hG hg
  obtain ⟨γ, t, t0, t1, hLeRfl_4, hγ⟩ := h1 N N le_rfl K M D g D0Impl io
  refine ⟨g * γ, t, t0, t1, hLeRfl_4, fun α => ?_⟩
  have hF' := (((o.globalInProof s N n d a b K F).1 hF).1 g).1
  replace IdealBindTheory := IdealBindTheory.trans (toAffinePoint _ _)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast D0Impl
  have expLeNorm := (mul_le_mul IdealBindTheory (l2Impl.trans (B 0 0 0).1) (abs_nonneg _) (b0Impl _)).trans (B _ 0 0).2.2.2.1
  have logLeMul := ((e.searchInProof_2 (G₁ N) (g₁ σ) _ _ 0 _ _ r1 (one_le_mul_of_one_le_of_one_le D1 a2)).2.2.1 ((le N).trans (finsuppAntidiagIffDegree (by omega))) le_rfl expLeNorm).trans (toAffinePoint _ _)
  have q := (h4 σ s N n d a b K _ hσ ha hF' _ (b1Impl _)).1 ((D : K) • γ.val) (fun α => NsmulGeneralLinearGroupTheory.mono (hg α) (boundedDegreeRename_2 _ _ (by omega))) (fun i j => NsmulGeneralLinearGroupTheory.mono (hγ i j) logLeMul) α
  replace q := NsmulGeneralLinearGroupTheory.mono q ((mul_le_mul (B 0 0 _).2.1 (B _ 0 _).2.2.2.2.1 (pow_nonneg (b0Impl _) _) (b0Impl _)).trans (B _ _ 0).2.2.2.1)
  rw [((submoduleInProof_8 s N K _).2.2.2.1 d hF'.valueEqZero_17).2.1, (submoduleInProof_8 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  have n1 : (s + 1) * d ≤ (σ + 1) * σ := Nat.mul_le_mul (by omega) (by omega)
  have n2Impl : ∀ A, 2 * A + 4 + (σ + 1) * σ ≤ (A + σ + 2) * (A + σ + 2) := fun A => by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * σ)]
  have toNNRealSubmodule := n2Impl (computableInProof_173 σ + g₁ σ + G₃ σ + G₂ σ)
  refine ⟨⟨_, pow_pos D0Impl _, ?_, q.1⟩, fun ι => le_trans ?_ ((q.2 ι).trans (boundedDegreeRename_2 _ _ (le_trans (by omega) toNNRealSubmodule)))⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ D.cast_nonneg IdealBindTheory _).trans ((B _ 0 _).2.2.2.2.1.trans (boundedDegreeRename_2 _ _ (le_trans (by omega) toNNRealSubmodule)))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos D0Impl _))

end ProjectiveVarieties.E
