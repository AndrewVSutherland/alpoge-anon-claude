module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

private theorem coeffCondition_58 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) {R B o ρ : ℝ}
    (h : ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (y.Y X) R B o) (hρ : R ≤ ρ) : FamilyOperations.CoeffCondition_3 y ρ o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, ArithmeticProofFramework.ResidueGeometry.StepCondition.negLeNegTransLt hu.range hρ, hd⟩

private theorem logBound_240 {G e N S : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * G) (hS : S = N * (G + 2)) :
    8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3 ≤ (G / e) ^ 20 := by
  set K := e⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨he, he1⟩
  have hG0Impl : 0 ≤ G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have mvPolynomialInProof_11 : S ≤ 4 * G ^ 2 := by
    rw [hS]; nlinarith
  have hSe : 1 ≤ 2 * S / e := by
    rw [le_div_iff₀ he, hS]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg hSe
  have differentiableOnEqExp : Real.log (2 * S / e) ≤ 8 * G ^ 2 * K := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [div_eq_mul_inv, ← hK]
    nlinarith
  have inlInr : 0 ≤ N := by linarith
  have mvPolynomialInProof_45 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqLeTrans_13 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have hKInclusion : K ≤ K ^ 20 := le_self_pow₀ hK1 (by norm_num)
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3
      = 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) := by ring
    _ ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * ((2 * G) * G + 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 2 * K)) := by
        gcongr
    _ = 256 * G ^ 5 * (2 * G ^ 2 + 128000 * G ^ 5 * K) := by ring
    _ ≤ 256 * G ^ 5 * (130000 * G ^ 5 * K) := by
        gcongr
        nlinarith [mul_le_mul mvPolynomialInProof_45 hK1 zero_le_one (by positivity : (0 : ℝ) ≤ G ^ 5)]
    _ = 33280000 * G ^ 10 * K := by ring
    _ ≤ G ^ 10 * G ^ 10 * K ^ 20 := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 33280000 * G ^ 10 * K ≤ G ^ 10 * G ^ 10 * K := by
          have : (33280000 : ℝ) ≤ G ^ 10 := by linarith
          have inlInProof_58 : 0 ≤ G ^ 10 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg inlInProof_58 hK0)]
        exact h1.trans (mul_le_mul_of_nonneg_left hKInclusion (by positivity))
    _ = (G / e) ^ 20 := by rw [div_eq_mul_inv, mul_pow, ← hK]; ring

theorem powLeCoeffCondition (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      FamilyOperations.CoeffCondition_3 (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u) ρ (sc.T ^ c₁)⁻¹ ∧
      FamilyOperations.CoeffCondition_3 (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) ρ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨tagInProof_10, hMulNeZeroDistinct_2⟩ := boxGt_2 hS c₁
  refine ⟨max tagInProof_10 (c₁ + 2), fun c hc w sc g hR hβ Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u hu ρ hρ => ?_⟩
  have hframesInProof := hMulNeZeroDistinct_2 c (le_of_max_le_left hc) w sc g hR hβ e st m l L q₀ N Q H hsetImpl J u hu
  refine ⟨?_, coeffCondition_58 _ hframesInProof.2.2.2.1 hρ⟩
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hsetImpl.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  set submoduleInProof_35 := Fintype.card σ + 1 with hNBound_4
  have hSubmoduleIdentity_101 : (submoduleInProof_35 : ℝ) ≤ sc.T + 1 := by rw [hNBound_4]; push_cast; linarith
  have hSubmoduleEqOneLeIffNeZero : (1 : ℝ) ≤ submoduleInProof_35 := by rw [hNBound_4]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one (by linarith)]; linarith)
  intro X hX
  have hXs : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (X o) := FamilyOperations.comapGt (e.submoduleCondition_3 u) X hX
  have hHyx_2 : ∀ α, IsUniformLocal fun o => e.mvPolynomialDvdAeval u (X o) α := fun α =>
    volumeIco (X := fun α o => e.mvPolynomialDvdAeval u (X o) α) hXs α
  obtain ⟨hLamMembership, -⟩ := w.spanGtDist Finset.univ (N := submoduleInProof_35) (by rw [hNBound_4, Finset.card_univ]; omega)
    (by rw [hNBound_4]; omega) (fun α => (J α).Y fun o => e.mvPolynomialDvdAeval u (X o) α) (fun _ => 1) sc.ω
    (fun α _ => (J α).mean _ (hHyx_2 α)) (fun α _ => (J α).approx _ (hHyx_2 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) he he1 one_pos rfl
    ((logBound_240 (by linarith) he he1 hSubmoduleEqOneLeIffNeZero (by linarith) rfl).trans sc.hPowBound)
  simp only [one_smul] at hLamMembership
  obtain ⟨y, hy, hd⟩ := hLamMembership
  refine ⟨y, ArithmeticProofFramework.ResidueGeometry.StepCondition.negLeNegTransLt hy.range ?_, hd.trans ?_⟩
  · have hG0Impl : 0 ≤ sc.G := by linarith
    have h3 : (12 : ℝ) ≤ sc.G ^    3 := by
      calc (12 : ℝ) ≤ 100 ^ 3 :=   by norm_num
        _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5 : sc.G ^ 5 = sc.G ^    2 * sc.G ^ 3 := by ring
    have hMulBound_25 : (submoduleInProof_35 : ℝ) ≤ 2 * sc.G := by linarith
    have : 2 * ((submoduleInProof_35 : ℝ) * (sc.G + 2)) ≤ 12 * sc.G ^ 2 := by nlinarith
    refine le_trans ?_ hρ
    rw [h5]
    nlinarith [sq_nonneg sc.G]
  · have hPowEqPolynomial : 0 < sc.T := by linarith
    have qIdentity : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
      refine hR.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof ?_))
      exact le_trans (le_max_right _ _) hc
    have memComplSingletonIff : 20 * (submoduleInProof_35 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hsplit : (sc.T ^ (c₁ +    2))⁻¹ * sc.T ^ 2 = (sc.T ^ c₁)⁻¹ := by
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc 20 * (submoduleInProof_35 : ℝ) * sc.e ≤ sc.T ^ 2 * (sc.T ^ (c₁ + 2))⁻¹ :=
          mul_le_mul memComplSingletonIff qIdentity he.le (by positivity)
      _ = (sc.T ^ c₁)⁻¹ := by rw   [mul_comm, hsplit]

end ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory
