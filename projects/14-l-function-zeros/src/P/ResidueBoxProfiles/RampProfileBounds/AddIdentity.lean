module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ToNNRealOfApply
public import P.ResidueBoxProfiles.RampProfileBounds.ExpLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.IndicatorProfiles

theorem valueEqZero_1108 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hr : 1 ≤ r) {ω : MatrixInProof} {i : ℕ}
    (hle : ∀ j k, ω j k ≤ RampProfiles.logbPrimeSmul r η k₀ i j k) : (∀ j k, ω j k ≤ 1) ∧ ∀ j k, r ≤ j → ω j k = 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun j k hj => ?_⟩
  · refine (hle j k).trans ?_
    unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr0]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hJNeR : ¬ j < r := by omega
    unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
    split_ifs <;> simp_all

theorem ofApplyEqZero_7 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {T : MatrixInProof}
    (hT : ∀ j k, ¬ RampProfiles.ExpCondition_6 η k → T j k = 0) {μ : ℝ} (hμ : μ < 6 / 5 * h) (j : ℕ) :
    T.of_applyInProof h η j μ = 0 := by
  unfold MatrixInProof.of_applyInProof
  split_ifs with h0
  · apply hT
    intro hB
    have hk : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) < Real.log (μ / h) / η := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).mp hk
    have h2 : Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < μ / h := by
      calc Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < Real.exp (Real.log (μ / h)) :=
            Real.exp_lt_exp.mpr h1
        _ = μ / h := Real.exp_log (div_pos h0 hh)
    have h3 : μ / h < 6 / 5 := by
      rw [div_lt_iff₀ hh]
      linarith
    linarith [hB.1]
  · rfl

theorem addIdentity_580 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    (∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k)) →
    (∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k) → (∀ α j k, ¬ RampProfiles.ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0) →
    ∀ P ∈ sc.ω.S, ∀ α : Φ × Fin (r + 1), ∃ L : PolynomialAPosMeasurableCondition (P : ℕ) sc.n, (L.a : ℝ) = artinLSeriesCutOutInWeight_3 h ∧
      L.b = (finiteIndexInProof_18 α).of_applyInProof h η ∧ L.c = MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η ∧
      ∀ j μ, μ ∉ artinLSeries_5 (L.a : ℝ) → L.b j μ = 0 ∧ L.c j μ = 0 := by
  obtain ⟨c, hc⟩ := expLeLog
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc finiteIndexInProof_18 hN hR hst hle hb P hP α
  obtain ⟨hOneDistinct_2, hInrNonneg⟩ := valueEqZero_1108 hN.hOneLeR (hle α)
  obtain ⟨_, hp2, h2, hIooIdentity, -⟩ := hc hN hR P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have hk0Impl : (k₀ : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hN.hValueNonpos) hη.le
  have hexpImpl : h * Real.exp (k₀ * η) ≤ h := mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr hk0Impl)
  obtain ⟨L, ha, -, -, hbL, hAlgebraMapLeT⟩ := polynomialIdentity_99 hN (p := (P : ℕ)) (n := sc.n) (lo := 2) le_rfl hp2 hR.r_le
    (by linarith) (fun μ h1 h3 => hIooIdentity μ (by linarith) (by linarith)) (hst α) hOneDistinct_2 hInrNonneg (hb α)
  refine ⟨L, ha, hbL, hAlgebraMapLeT, fun j μ hμ => ?_⟩
  have hμ' : μ < 6 / 5 * h := by
    simp only [artinLSeries_5, Set.mem_setOf_eq, not_le] at hμ
    rw [ha] at hμ
    unfold artinLSeriesCutOutInWeight_3 at hμ
    norm_num at hμ
    linarith
  refine ⟨?_, ?_⟩
  · rw [hbL]
    exact ofApplyEqZero_7 hh hη (hb α) hμ' j
  · rw [hAlgebraMapLeT]
    exact ofApplyEqZero_7 hh hη (fun j k hk => by simp [hb α j k hk]) hμ' j

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
