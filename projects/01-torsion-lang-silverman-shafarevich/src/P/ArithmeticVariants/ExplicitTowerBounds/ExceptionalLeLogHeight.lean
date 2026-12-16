import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2
import P.EffectiveVojtaInequality.HeightBounds.AddBoundInr

noncomputable section
namespace Arithmetic.PointsImpl.IterateZeroApplyLogHeightZeroTheory
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm
open Arithmetic.V.PairForm (NumberFieldFinitePlaceCondition_3 PairNumberFieldCondition UniformlyEncardCondition)

private theorem sqrtBound_3 {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (flatAlgebraMap : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have hd0Impl : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
  have differentiableOnEqExp : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT hd0Impl.le
  rw [div_le_iff₀ hd0Impl]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem exceptionalLeLogHeight_4 (hsum : NumberFieldFinitePlaceCondition_3) (hcountImpl : PairNumberFieldCondition) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (logHeightInProof_11 : PairSpecialisesCondition_2 a G) (hBC : PairQuotOfSizeCondition_3 G) (logHeightInProof_9 : AbcStatementPairCondition_3 E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : UniformlyEncardCondition P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (hSpanGtWithLp : ArithmeticEffectiveFormCondition P T) (logHeightInProof_8 : AlgebraicIndependentAlgOfSize g P T)
    (h𝒞 : DenBoundedDegreeCondition g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : Specialises P.x y) (ha : P.M + 1 ≤ a) (hDerivativeIdentity_2 : g ≤ G g) (liftInProof_38 : G (G g) ≤ C)
    (hECImpl : E g ≤ C) (hC0Impl : 0 ≤ sizeMvPolynomial C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * sizeMvPolynomial (E g) F + (m + 2) * R ≤ sizeMvPolynomial C F) :
    Exceptional C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + sizeMvPolynomial C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have isPreconnectedInProof_12 := hcountImpl P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have hzeroImpl : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [hzeroImpl, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) isPreconnectedInProof_12.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases logHeightInProof_11 (G g) P T ha (Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2.boundedDegree_9 hDerivativeIdentity_2 logHeightInProof_8) F y hy with hex | ⟨z, hzQ, hzx⟩
  · exact .inl (Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2.exceptionalInProof liftInProof_38 hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, hR2Impl, hfQImpl, hR, hu, hJImpl, hb⟩ := hBC g P T m k N f 𝒞 hf logHeightInProof_8 hSpanGtWithLp h𝒞
  rcases logHeightInProof_9 g P T (Fin n) u logHeightInProof_8 hSpanGtWithLp (by simpa using hn) hu hJImpl F z hzQ with hex | hfr
  · refine .inl (Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2.exceptionalInProof hECImpl ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, hJz, hDistLeO, hg, valuationSubringInProof_10, finitePlace_19, hloc⟩ := hb F z hzQ
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => hzQ _ (hfQImpl i)
  have hCoeffMemComap : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2.mvPolynomialIdentity_16 z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have hPowIdentity_9 : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2.algebraMapInProof_2 z (hCoeffMemComap i).1 (hfA j),
      Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2.algebraMapInProof_2 z (hCoeffMemComap j).1 (hfA i), (hCoeffMemComap i).2, (hCoeffMemComap j).2] at this
  have hpf := Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2.logHeightBound_4 hy0 hPowIdentity_9
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hclosedInProof := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.matrixDet (u a))) (fun a i => z.val (u a i)) (PairForm.AevalDegCondition P y) valuationSubringInProof_10 finitePlace_19
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) hJz hDistLeO (isPreconnectedInProof_12.2.2 hg) hloc
  have hfsImpl : ∑ l : Fin m, infinitePlaceMult (fun β => z.val (P.matrixDet (u β)))
      (fun β i => z.val (u β i)) (valuationSubringInProof_10 l) (finitePlace_19 l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * sizeMvPolynomial (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * sizeMvPolynomial (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (valuationSubringInProof_10 l) (finitePlace_19 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [isPreconnectedInProof_12.1]
  exact sqrtBound_3 hd hh hR hm (hpf.trans hclosedInProof) hfsImpl (hC R hR2Impl)

end Arithmetic.PointsImpl.IterateZeroApplyLogHeightZeroTheory
