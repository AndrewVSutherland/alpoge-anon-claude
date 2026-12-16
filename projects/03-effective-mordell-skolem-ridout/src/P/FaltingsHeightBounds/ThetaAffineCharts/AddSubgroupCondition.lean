module
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
public import P.FaltingsHeightBounds.ThetaAffineCharts.FactorialRange2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open NumberField IsDedekindDomain Module AlgebraicGeometry Height

def logFactorial_5 (D : ℕ) : ℝ :=
  2 * Real.log D.factorial

def IntermediateFieldAlgebraicClosure_34 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → AlgebraicClosureAbelianVariety w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ logIdeal_6 K S + C D d

def IntermediateFieldAlgebraicClosure_25 (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.AlgebraicClosureIsInertiaAtCondition w) →
        AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CharZeroDerivationRankGermData (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ SiegelImpl τ ∧ ArithmeticAbelianHeightsCondition i (expInProof M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          FromColsCondition u τ N R ∧
          ∀ w ∉ S, (((D g M d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → AlgebraicClosureAbelianVariety w L

def IntermediateFieldAlgebraicClosure_22 (M₀ : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ 8 ∣ M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.AlgebraicClosureIsInertiaAtCondition w) →
        AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CharZeroDerivationRankGermData (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        SiegelImpl τ ∧ ArithmeticAbelianHeightsCondition i (expInProof M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          FromColsCondition u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + 1 / (n + 1 : ℝ)) * logIdeal_6 K S + C g n M d

def addSubgroupRange (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (addSubgroupInProof_2 : ℕ → ℕ → ℝ)
    (g n M d : ℕ) : ℝ :=
  (8 * g + 1 / (n + 1 : ℝ)) * addSubgroupInProof_2 (D g M d) d +
    ∑ k ∈ Finset.range (D g M d + 1), (C₁ (8 * g) n M k : ℝ)

def LogFactorialCondition_4 : Prop :=
  IntermediateFieldAlgebraicClosure_34 fun D _ => logFactorial_5 D

def AddSubgroupCondition_10 : Prop :=
  ∀ (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (addSubgroupInProof_2 : ℕ → ℕ → ℝ),
    MatrixSiegelCondition_21 M₁ C₁ → IntermediateFieldAlgebraicClosure_25 D → IntermediateFieldAlgebraicClosure_34 addSubgroupInProof_2 →
      IntermediateFieldAlgebraicClosure_22 (fun g n => 8 * M₁ (8 * g) n) D (addSubgroupRange C₁ D addSubgroupInProof_2)

theorem existsNatOneDivLtHgood {M₀ : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : IntermediateFieldAlgebraicClosure_22 M₀ D C) : IntermediateFieldAlgebraicClosure_12 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h8Impl, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, h8Impl, fun M hM hdvd d => ⟨D g M d, C g n M d, ?_⟩⟩
  intro K _ X S σ U t u hK hX hgood hexpImpl
  obtain ⟨L, _, _, i, τ, y, N, R, hτ, hy, hderivLift, hfac, hb⟩ :=
    h' M hM hdvd d K X S σ U t u hK hX hgood hexpImpl
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, hderivLift, hfac, hb.trans ?_⟩
  have hw : 0 ≤ logIdeal_6 K S := by
    unfold logIdeal_6
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) ?_)
      (Nat.cast_nonneg _)
    exact logNonneg K
  have : (8 * g + 1 / (n + 1 : ℝ)) ≤ 8 * g + ε := by linarith
  nlinarith

theorem arithmeticAbelianHeights_240 {C : ℕ → ℕ → ℝ} (h : IntermediateFieldAlgebraicClosure_34 C) :
    IntermediateFieldAlgebraicClosure_19 :=
  fun D d => ⟨C D d, fun K L _ _ hKL hK hL S hS => h D d K L hKL hK hL S hS⟩

theorem hgood_3 {D : ℕ → ℕ → ℕ → ℕ} (h : IntermediateFieldAlgebraicClosure_25 D) :
    IntermediateFieldAlgebraicClosure_15 :=
  fun g M hM h8Impl d => ⟨D g M d, fun K _ X S σ U t u hK hX hgood hexpImpl =>
    h g M hM h8Impl d K X S σ U t u hK hX hgood hexpImpl⟩

theorem logFactorialGt_3 (hS : AddSubgroupCondition_10)
    (hR : LogFactorialCondition_4) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : MatrixSiegelCondition_21 M₁ C₁) (hA : IntermediateFieldAlgebraicClosure_25 D) :
    IntermediateFieldAlgebraicClosure_22 (fun g n => 8 * M₁ (8 * g) n) D
      (addSubgroupRange C₁ D fun D _ => logFactorial_5 D) :=
  hS M₁ C₁ D _ hθ hA hR

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
