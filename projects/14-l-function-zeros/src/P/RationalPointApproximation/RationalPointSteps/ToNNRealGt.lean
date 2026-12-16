module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatGtDist
public import P.RationalPointApproximation.RationalPointSteps.ResLeDist2
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.OneDivLeOneDivOfLeSqrtLog
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.PowLeLam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

open Classical in
private lemma valuationConditionLeAdd {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : TotalDegreeRegularCondition) (ValuationCondition : Θ → Nat.Primes → Prop)
    (ddImpl : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ => ¬ ValuationCondition θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if ValuationCondition θ P then ddImpl θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if ValuationCondition θ P then ddImpl θ P else K) ≤ (1 + K) * o := by
  have hNpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hc : ∀ P ∈ ω.S, ∑ θ, (if ValuationCondition θ P then ddImpl θ P else K) ≤ (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
    intro P hP
    have e1 : ∀ θ, (if ValuationCondition θ P then ddImpl θ P else K) =
        (if ValuationCondition θ P then ddImpl θ P else 0) + (if ¬ ValuationCondition θ P then K else 0) := by
      intro θ
      by_cases h : ValuationCondition θ P <;> simp [h]
    have e2 : ∑ θ, (if ¬ ValuationCondition θ P then K else 0) =
        ((Finset.univ.filter fun θ => ¬ ValuationCondition θ P).card : ℝ) * K := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun θ _ => e1 θ), Finset.sum_add_distrib, e2]
    have a1 := h1 P hP
    have a2 := h2 P hP
    rw [div_le_iff₀ hNpos] at a1 a2
    have a3 := mul_le_mul_of_nonneg_right a1 hK
    nlinarith
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if ValuationCondition θ P then ddImpl θ P else K) ≤ ∑ matrixInProof_961 : Θ, (1 + K) * o := by
    have e3Impl : ∑ matrixInProof_961 : Θ, (1 + K) * o = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [e3Impl, Finset.sum_comm]
    calc ∑ P ∈ ω.S, ∑ θ, ω.w P * (if ValuationCondition θ P then ddImpl θ P else K)
        = ∑ P ∈ ω.S, ω.w P * ∑ θ, (if ValuationCondition θ P then ddImpl θ P else K) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o)) :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hc P hP) (ω.nonneg P)
      _ = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by rw [← Finset.sum_mul, ω.expLeAdd, one_mul]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩


private lemma resIdentity_47 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (c : ℝ≥0) (y : A.M.F) : A.reduceFiltration P (c • y) = c • A.reduceFiltration P y := by
  unfold ArithmeticGaussianGeometry.reduceFiltration
  exact L2Filtration.lipschitzWithMkOneEq _ _ _ c y

private lemma resIdentity_52 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (y : A.M.F) : radius (A.reduceFiltration P y) = radius y := by
  unfold ArithmeticGaussianGeometry.reduceFiltration
  exact (L2Filtration.matrixIdentity_18 _ _ _ y y).2

private lemma resIdentity_51 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment := by
  rw [L2Filtration.measureIdentity_7 (A.reduceFiltration P y) (A.reduceFiltration P y), L2Filtration.measureIdentity_7 y y]
  unfold ArithmeticGaussianGeometry.reduceFiltration
  rw [L2Filtration.distEq]
  rw [matrixEqPow, matrixEqPow, (L2Filtration.matrixIdentity_18 _ _ _ y y).2]

theorem PairMemDomUpperData.toNNRealGt (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ}
    {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (hstepImpl : MatrixMatrixCarrierCarrier w ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (hLamBound_8 : t₀ ≤ lam)
    (hlam : lam ≤ G)
    (hσ : 1 ≤ σ) (ballInProof_13 : σ ≤ S) (hHn : Real.log Hn ≤ S) (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : MeasurableCondition i₀ om) (realInProof_97 : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (hMatrixBound : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : lamInProof ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (heImpl : e' ≤ 3 / 2) (h : w.FamilyCondition ω S n (fun _ => ![om, om]) V B e') :
    w.FamilyCondition ω S n (fun _ => ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om]) V
      (B + S ^ 30 + 240 * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn)) (e' + 2 / S) := by
  classical
  obtain ⟨hSBound_3, hSLeSubmoduleCompletion, hLogLeS_2, hPowEqPowLePowRight⟩ := hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hG1Impl : 1 ≤ G := by
    have : (1 : ℝ) ≤ S ^ 50 := one_le_pow₀ hS1
    linarith
  have hG0Impl : 0 < G := by linarith
  obtain ⟨y, f, hy, rEqZero, hSupportIdentity, hf⟩ := h
  set ρ₀ : ℝ := 40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 with lenInProof_14
  have hLogEqLogNonneg_68 : 0 ≤ Real.log (σ * G ^ 2) := Real.log_nonneg (by nlinarith)
  have hLe_95 : 4 ≤ ρ₀ := by nlinarith
  have hPowIdentity_172 : ρ₀ ≤ 200 * S ^ 2 := RealToNNRealCoeNnrealRealTheory.valuationLeOne_9 hSBound_3 hG1Impl hLogLeS_2 hσ ballInProof_13
  have ht' : lamInProof ω S n (fun _ => ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om]) V := RealToNNRealCoeNnrealRealTheory.lamGtToNNReal measurableInProof_42 hγ he₀ hi₀ hom realInProof_97 ht
  obtain ⟨Θ, _, _, D, hD⟩ := hstepImpl om hom (fun i μ => by linarith [realInProof_97 i μ]) hMatrixBound hlip
  have hEx : ∀ P ∈ ω.S, ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V ∧
      (∑ θ, if (D θ).ValuationCondition P then
          dist ((D θ).logSqrt P (w.A.res P) (w.lNeCard P n ![om, om] E)) (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] E)
        else 0) / Fintype.card Θ ≤ o := fun P hP => (hD P hP).2
  choose! IsAlgebraicSubringCondition_2 numInProof_6 using hEx
  set K : ℝ := S ^ 3 + ρ₀ + 5 + S ^ 2 with hLogIdentity_4
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨θ, hθ⟩ := valuationConditionLeAdd ω (fun θ P => (D θ).ValuationCondition P)
    (fun θ P => dist ((D θ).logSqrt P (w.A.res P) (w.lNeCard P n ![om, om] (IsAlgebraicSubringCondition_2 P)))
      (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] (IsAlgebraicSubringCondition_2 P))) hK0 (fun P hP => (hD P hP).1) (fun P hP => (numInProof_6 P hP).2)
  set resInProof_30 := D θ with resInProof_27
  have hByIdentity_147 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    linarith
  have hCastNonnegIdentity_2 : 0 < t₀ := by linarith
  have hLamNonneg_2 : 0 < lam := by linarith
  have zeroLeCardDistinct : (resInProof_30.k : ℝ) * t₀ = lam := resInProof_30.hMulEqLam
  have hk0Impl : 0 < (resInProof_30.k : ℝ) := by
    by_contra hc
    have : (resInProof_30.k : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, zero_mul] at zeroLeCardDistinct
    linarith
  have hk1Impl : 1 ≤ resInProof_30.k := by exact_mod_cast hk0Impl
  have hKMembership_2 : (resInProof_30.k : ℝ) ≤ G := by
    have : (resInProof_30.k : ℝ) ≤ lam := by
      calc (resInProof_30.k : ℝ) = resInProof_30.k * 1 := by ring
        _ ≤ resInProof_30.k * t₀ := by gcongr
        _ = lam := zeroLeCardDistinct
    linarith
  have hOneLeHn : 1 ≤ Hn := by
    have h01Impl := resInProof_30.read ⟨0, hk1Impl⟩
    have hle : (resInProof_30.existsIsUnitFactorial ⟨0, hk1Impl⟩ 0 1).natAbs ≤ maxEntryNatAbs (resInProof_30.existsIsUnitFactorial ⟨0, hk1Impl⟩) := by
      unfold maxEntryNatAbs
      exact Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (resInProof_30.existsIsUnitFactorial ⟨0, hk1Impl⟩ p.1 p.2).natAbs) (Finset.mem_univ (0, 1))
    have := resInProof_30.sup_le ⟨0, hk1Impl⟩
    have : 1 ≤ (resInProof_30.existsIsUnitFactorial ⟨0, hk1Impl⟩ 0 1).natAbs := Int.natAbs_pos.mpr h01Impl
    omega
  obtain ⟨y', hy', hHyFilterLocal⟩ := w.isRatGtDist_3 ⟨hSBound_3, hSLeSubmoduleCompletion, hLogLeS_2, hPowEqPowLePowRight⟩ hKMembership_2 hσ ballInProof_13 resInProof_30.filterLocal resInProof_30.finiteIndexInProof_2 resInProof_30.plus
    resInProof_30.filterLeB hy le_rfl hB
  set B' : ℝ := B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G with hLogHeight_13
  have hToNNRealEqCoeToNNReal_6 : ((t₀.toNNReal : ℝ≥0) : ℝ) = t₀ := Real.coe_toNNReal _ hCastNonnegIdentity_2.le
  have hToNNRealDistinct : t₀.toNNReal ≠ 0 := by
    intro h0
    rw [h0] at hToNNRealEqCoeToNNReal_6
    simp at hToNNRealEqCoeToNNReal_6
    linarith
  set ℓ : Fin resInProof_30.k → w.A.M.F := fun v => t₀.toNNReal • y' v with contDiffAtInProof_19
  have hℓ : ∀ v, IsRat w.d (ℓ v) (t₀ * (S ^ 3 + ρ₀)) (t₀ * B') := by
    intro v
    have := ZeroFreeHalfPlane.IsRat.isRatInProof (hy' v).1 t₀.toNNReal
    rw [hToNNRealEqCoeToNNReal_6] at this
    exact this
  have stepInProof_21 : ∀ v a, y.step (a / t₀ + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) ≤ (ℓ v).step a ∧
      (ℓ v).step a ≤ y.step (a / t₀ - (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) := by
    intro v a
    have := (hy' v).2.stepBoundInProof hToNNRealDistinct a
    rw [hToNNRealEqCoeToNNReal_6] at this
    exact this
  obtain ⟨hG3, hPowEqInvMulCancel, hδ1, hLogEqLogPow, hAlgebraMapMembership_2, hLamIdentity_27⟩ := RealToNNRealCoeNnrealRealTheory.logBound_42 hSBound_3 hSLeSubmoduleCompletion hLogLeS_2 hσ ballInProof_13 hHn hk0Impl.le hKMembership_2 hByIdentity_147 zeroLeCardDistinct hlam
    hLe_95 hPowIdentity_172 hB₀ hB
  have algebraMapInProof_148 : (1 : ℝ) ≤ 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 := by linarith
  have topInProof_63 : ∑ _v : Fin resInProof_30.k, t₀ * B' ≤ G ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, zeroLeCardDistinct]
    exact hLamIdentity_27
  have hΛ : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hPowEqPowLePowRight
  obtain ⟨w₁, hw₁, hDetEq⟩ := resLeDist w.bGt ω hG3 hPowEqInvMulCancel hδ1 hk1Impl resInProof_30.existsIsUnitFactorial resInProof_30.det_eq
    (fun v v' hvv' => sub_ne_zero.mpr (resInProof_30.matrixInProof_15 hvv')) hOneLeHn resInProof_30.sup_le hLogEqLogPow resInProof_30.read hy.fin hy.range hByIdentity_147 algebraMapInProof_148
    hℓ stepInProof_21 hAlgebraMapMembership_2 topInProof_63 hΛ
  have hLamIdentity_10 : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, Real.coe_toNNReal _ hLamNonneg_2.le]
  have hLogIdentity_114 : 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 + 1 = ρ₀ := by rw [lenInProof_14]; ring
  have hk' : (resInProof_30.k : ℝ) = lam / t₀ := by rw [eq_div_iff hCastNonnegIdentity_2.ne']; exact zeroLeCardDistinct
  set w₂ : w.A.M.F := lam.toNNReal⁻¹ • w₁ with spaceInProof_41
  have hw₂ : IsRat w.d w₂ (S ^ 3 + ρ₀ + 5) (B + S ^ 30 + 240 * lam * ρ₀ ^ 2 * Real.log (2 * Hn)) := by
    have h2 := ZeroFreeHalfPlane.IsRat.isRatInProof hw₁ lam.toNNReal⁻¹
    rw [hLamIdentity_10, hLogIdentity_114] at h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine ⟨h2.fin, h2.mean, ArithmeticProofFramework.ResidueGeometry.StepCondition.negLeNegTransLt h2.range ?_, h2.ht.trans ?_⟩
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * (S ^ 3 + ρ₀) + 3) + 2 * (lam / t₀)) = S ^ 3 + ρ₀ + 5 / t₀ := by
        field_simp; ring
      rw [heq]
      have : 5 / t₀ ≤ 5 := div_le_self (by norm_num) hByIdentity_147
      linarith
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * B') + 240 * (lam / t₀ * t₀ * ρ₀) ^ 2 * Real.log (2 * Hn) +
          80 * (lam / t₀ * t₀) * (S ^ 3 + 8 * ρ₀) * Real.log (48 * (lam / t₀ * t₀) * ρ₀)) =
          B' + 240 * lam * ρ₀ ^ 2 * Real.log (2 * Hn) + 80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
        have : lam / t₀ * t₀ = lam := by field_simp
        rw [this]; field_simp
      rw [heq]
      have := RealToNNRealCoeNnrealRealTheory.logLePow_10 hSBound_3 hG1Impl hLogLeS_2 hσ ballInProof_13 (by linarith) hlam hLe_95 hPowIdentity_172
      rw [hLogHeight_13]
      linarith
  have inlInProof_57 : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
  have hMap_7 : ∀ P ∈ ω.S, SubmoduleCondition_2 (4 * rankLeMinpoly S) (IsAlgebraicSubringCondition_2 P) V := fun P hP =>
    ⟨(numInProof_6 P hP).1.1, fun α => ((numInProof_6 P hP).1.2 α).trans (by linarith)⟩
  set c : Nat.Primes → ℝ := fun P => if resInProof_30.ValuationCondition P then
      dist (resInProof_30.logSqrt P (w.A.res P) (w.lNeCard P n ![om, om] (IsAlgebraicSubringCondition_2 P))) (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] (IsAlgebraicSubringCondition_2 P))
    else K with hCEqAdd
  have hc0 : ∀ P, 0 ≤ c P := by
    intro P; simp only [hCEqAdd]; split_ifs
    · exact dist_nonneg
    · exact hK0
  obtain ⟨hValueNonneg_98, hSmoothHypersurfacesEqIdx, finsuppSingle_53, nonnegativeInProof_9⟩ := RealToNNRealCoeNnrealRealTheory.powLeLam_4 (k := (resInProof_30.k : ℝ)) hSBound_3 hSLeSubmoduleCompletion ho ht₀ hLamBound_8 hk0Impl.le hKMembership_2 hLe_95 hPowIdentity_172
  have depInProof_136 : (1 + K) * o ≤ 1 / S := by rw [hLogIdentity_4]; exact hValueNonneg_98
  have hENNRealGt : ArithmeticProofFramework.totalRank (w.A.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.A.mass
  have hPolynomialIdentityIdentity_4 : ∀ P, radius (w.A.reduceFiltration P w₂) ≤ S ^ 3 + ρ₀ + 5 := fun P => by
    rw [resIdentity_52]
    exact ExpectSumCommExpectConstTheory.rBound_6 hENNRealGt (by positivity) hw₂.range
  have aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P =>
      dist (w.A.reduceFiltration P w₂) (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] (IsAlgebraicSubringCondition_2 P)) ≤ (f P + c P) + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hHyFilterLocal hDetEq) hSmoothHypersurfacesEqIdx ?_
    rintro P hP ⟨h1, h2⟩
    by_cases hgood : resInProof_30.ValuationCondition P
    · set nd := resInProof_30.existsIdealMvPolynomial P with onePointOnePoint_2
      have hinj : Function.Injective nd := hgood.1
      have mulLeAdd : ∀ v, mvPolynomialInProof_32 (resInProof_30.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
        intro v
        simp only [onePointOnePoint_2, LamMatrixDetEqToNNRealData.existsIdealMvPolynomial]
        split_ifs with h00Impl
        · simp [mvPolynomialInProof_32, BinaryForms.homogeneousCoords, h00Impl]
        · simp [mvPolynomialInProof_32, BinaryForms.homogeneousCoords]
          field_simp
          ring
      have hs : ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) ∉ Set.range nd := by
        rintro ⟨v, hvImpl⟩
        exact hgood.2 v hvImpl
      have hptImpl : (BinaryForms.homogeneousCoords ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))).1 = 0 := by simp [BinaryForms.homogeneousCoords]
      have hzvImpl : ∀ (L : Fin resInProof_30.k → (w.A.res P).M.F) v,
          (fun x => if h : ∃ v, nd v = x then L h.choose else 0) (nd v) = L v := by
        intro L v
        have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
        simp only [dif_pos hex]
        exact congrArg L (hinj hex.choose_spec)
      set mm := w.lNeCard P n ![om, om] (IsAlgebraicSubringCondition_2 P) with relsInProof_2
      set L₁ : Fin resInProof_30.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((w.A.reduceFiltration P y ⊞₂ (w.A.res P).F (resInProof_30.filterLocal v)) ⊞₂ (w.A.res P).F (resInProof_30.finiteIndexInProof_2 v)) with addSubgroupClosure_2
      set L₂ : Fin resInProof_30.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((mm ⊞₂ (w.A.res P).F (resInProof_30.filterLocal v)) ⊞₂ (w.A.res P).F (resInProof_30.finiteIndexInProof_2 v)) with addSubgroupClosure
      set z₁ : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun x => if h : ∃ v, nd v = x then L₁ h.choose else 0 with resInProof_29
      set z₂ : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun x => if h : ∃ v, nd v = x then L₂ h.choose else 0 with resInProof_26
      have hRes_2 : ∀ v, z₁ (nd v) = L₁ v := hzvImpl L₁
      have hRes_3 : ∀ v, z₂ (nd v) = L₂ v := hzvImpl L₂
      have hLogSqrtIdentity : resInProof_30.logSqrt P (w.A.res P) mm =
          lam.toNNReal⁻¹ • frobeniusLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := rfl
      have hSLeUniv := h2 nd hinj mulLeAdd _ hs hptImpl z₁
      have hA : ∑ v, dist (w.A.reduceFiltration P (ℓ v)) (z₁ (nd v)) ≤ ∑ _v : Fin resInProof_30.k, t₀ * (4 * G⁻¹ ^ 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hRes_2 v]
        simp only [contDiffAtInProof_19, addSubgroupClosure_2, resIdentity_47, RadialMetricAction.distIdentity, hToNNRealEqCoeToNNReal_6]
        exact mul_le_mul_of_nonneg_left (h1 v) hCastNonnegIdentity_2.le
      have hB0 : ∑ v, (z₁ (nd v)).firstMoment = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [hRes_2 v]
        simp only [addSubgroupClosure_2, L2Filtration.mulIdentity_2, L2Filtration.addIdentity, resIdentity_51, hy.mean,
          (GaussianGeometry.normIdentity (w.A.res P) (resInProof_30.plus v).1).1, (GaussianGeometry.normIdentity (w.A.res P) (resInProof_30.plus v).2).1]
        simp
      have hC : dist (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z₁ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
          (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ≤
          ∑ _v : Fin resInProof_30.k, t₀ * f P := by
        refine (distBound_8 _ _ z₁ z₂ _).trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hRes_2 v, hRes_3 v]
        simp only [addSubgroupClosure_2, addSubgroupClosure, RadialMetricAction.distIdentity, hToNNRealEqCoeToNNReal_6]
        refine mul_le_mul_of_nonneg_left ?_ hCastNonnegIdentity_2.le
        refine (distBound _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (distBound _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        exact hf P hP (IsAlgebraicSubringCondition_2 P) (numInProof_6 P hP).1
      have hInrMembership : ∑ _v : Fin resInProof_30.k, t₀ * (4 * G⁻¹ ^ 2) = lam * (4 * G⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, zeroLeCardDistinct]
      have hsum2 : ∑ _v : Fin resInProof_30.k, t₀ * f P = lam * f P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, zeroLeCardDistinct]
      rw [hB0, abs_zero] at hSLeUniv
      have hd1Impl : dist (w.A.reduceFiltration P w₁) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ≤
          lam * (4 * G⁻¹ ^ 2) + 2 * resInProof_30.k + S⁻¹ ^ 10 + lam * f P := by
        have := dist_triangle (w.A.reduceFiltration P w₁)
          (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z₁ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
          (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
        linarith
      have hd2Impl : dist (w.A.reduceFiltration P w₂) (resInProof_30.logSqrt P (w.A.res P) mm) =
          lam⁻¹ * dist (w.A.reduceFiltration P w₁) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z₂ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) := by
        rw [spaceInProof_41, resIdentity_47, hLogSqrtIdentity, RadialMetricAction.distIdentity, hLamIdentity_10]
      have hD3EqAdd : lam⁻¹ * (lam * (4 * G⁻¹ ^ 2) + 2 * resInProof_30.k + S⁻¹ ^ 10 + lam * f P) =
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hk']
        field_simp
      have distInProof_14 : dist (w.A.reduceFiltration P w₂) (resInProof_30.logSqrt P (w.A.res P) mm) ≤ 4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hd2Impl, ← hD3EqAdd]
        exact mul_le_mul_of_nonneg_left hd1Impl (inv_nonneg.mpr hLamNonneg_2.le)
      have hcP : c P = dist (resInProof_30.logSqrt P (w.A.res P) mm) (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] (IsAlgebraicSubringCondition_2 P)) := by
        simp only [hCEqAdd]
        exact if_pos hgood
      have := dist_triangle (w.A.reduceFiltration P w₂) (resInProof_30.logSqrt P (w.A.res P) mm) (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] (IsAlgebraicSubringCondition_2 P))
      rw [hcP]
      linarith
    · have hm := w.powBoundInProof_78 ht' hP (numInProof_6 P hP).1.1
      have hd : dist (w.A.reduceFiltration P w₂) (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] (IsAlgebraicSubringCondition_2 P)) ≤
          radius (w.A.reduceFiltration P w₂) + radius (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] (IsAlgebraicSubringCondition_2 P)) := by
        unfold radius
        exact (dist_triangle _ 0 _).trans (by rw [dist_comm (0 : (w.A.res P).M.F)])
      have hcP : c P = K := by simp only [hCEqAdd, hgood, if_false]
      have := hPolynomialIdentityIdentity_4 P
      have := rEqZero P
      have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
      rw [hcP, hLogIdentity_4]
      linarith
  have hgeImpl : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    have hsplit : ∑ P ∈ ω.S, ω.w P * (f P + c P) = ∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * c P := by
      rw [← Finset.sum_add_distrib]; congr 1; ext P; ring
    rw [hsplit]
    have : ∑ P ∈ ω.S, ω.w P * c P ≤ (1 + K) * o := hθ
    linarith
  have hAddEqBy_21 : e' + 1 / S ≤ S + 1 := by
    have : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
    linarith
  have hfin := w.oneDivLeOneDivOfLeSqrtLog ⟨hSBound_3, hSLeSubmoduleCompletion, hLogLeS_2, hPowEqPowLePowRight⟩ ht' hw₂ nonnegativeInProof_9 IsAlgebraicSubringCondition_2 hMap_7
    (fun P => add_nonneg (rEqZero P) (hc0 P)) hAddEqBy_21 hgeImpl aevalInProof_80
  convert hfin using 1
  ring

end ZeroFreeHalfPlane
