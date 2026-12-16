module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CeilMeasurableOfCountableTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem logLe_2 (sc : UltrafilterTendstoAtTopRepData) : sc.lo ≤ sc.Y := by
  have hNeInProof : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := sc.ω.expLeAdd
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hNeInProof
  exact (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2

theorem logIdentity_216 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {i : ℕ}
    (hμ : μ ∈ Set.Ioc (h * Real.exp (i * η)) (h * Real.exp ((i + 1) * η))) :
    0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = (i : ℤ) := by
  obtain ⟨h1, h2⟩ := hμ
  have hMinpolyIdentity_3 : 0 < μ := lt_trans (by positivity) h1
  refine ⟨hMinpolyIdentity_3, ?_⟩
  have hq : 0 < μ / h := div_pos hMinpolyIdentity_3 hh
  have l1 : (i : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
    linarith [mul_comm h (Real.exp (i * η))]
  have l2Impl : Real.log (μ / h) ≤ ((i : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
    linarith [mul_comm h (Real.exp ((i + 1) * η))]
  have a1 : (i : ℝ) < Real.log (μ / h) / η := by rw [lt_div_iff₀ hη]; exact l1
  have a2 : Real.log (μ / h) / η ≤ (i : ℝ) + 1 := by rw [div_le_iff₀ hη]; exact l2Impl
  have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem iocMembership_5 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ)
    (hk : 0 ≤ ⌈Real.log (μ / h) / η⌉ - 1) :
    μ ∈ Set.Ioc (h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) * η))
      (h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) + 1) * η)) := by
  have hc : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℝ) = ((⌈Real.log (μ / h) / η⌉ : ℤ) : ℝ) - 1 := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℤ) = ⌈Real.log (μ / h) / η⌉ - 1 :=
      Int.toNat_of_nonneg hk
    exact_mod_cast h1
  rw [hc]
  have c1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have c2 := Int.le_ceil (Real.log (μ / h) / η)
  have hq : 0 < μ / h := div_pos hμ hh
  have l1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
    have h3 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) < Real.log (μ / h) / η := by linarith
    rwa [lt_div_iff₀ hη] at h3
  have l2Impl : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
    have h3 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) := by linarith
    rwa [div_le_iff₀ hη] at h3
  constructor
  · have h4 := (Real.lt_log_iff_exp_lt hq).1 l1
    rw [lt_div_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η))]
  · have h4 := (Real.log_le_iff_le_exp hq).1 l2Impl
    rw [div_le_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η))]

theorem existsIcoToNat {h η : ℝ} {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : TendstoFinsetSumCondition) (hHIdentity : g.β = h) (hEqInProof_45 : g.η = η) {j : ℕ} {μ : ℝ} (hNeInProof : P.of_applyInProof h η j μ ≠ 0) :
    ∃ i ∈ Finset.Ico 0 (0 + k₁.toNat), μ ∈ g.tendstoGtElimDistinct i := by
  have hh : 0 < h := hHIdentity ▸ g.hValuePos
  have hη : 0 < η := hEqInProof_45 ▸ g.hValuePos_2
  unfold MatrixInProof.of_applyInProof at hNeInProof
  split_ifs at hNeInProof with hμ
  · obtain ⟨h1, h2⟩ := hP.2.2.2 _ _ hNeInProof
    refine ⟨(⌈Real.log (μ / h) / η⌉ - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ico, zero_add]
      omega
    · unfold TendstoFinsetSumCondition.tendstoGtElimDistinct
      rw [hHIdentity, hEqInProof_45]
      exact iocMembership_5 hh hη hμ (by omega)
  · exact absurd rfl hNeInProof

theorem ofApply_5 {h η : ℝ} {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : TendstoFinsetSumCondition) (hHIdentity : g.β = h) (hEqInProof_45 : g.η = η) (hToNatIdentity : g.K = k₁.toNat) : g.LamCondition (P.of_applyInProof h η) := by
  have hh : 0 < h := hHIdentity ▸ g.hValuePos
  have hη : 0 < η := hEqInProof_45 ▸ g.hValuePos_2
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hoff => ?_⟩
  · unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at hμ hμ'
    rw [hHIdentity, hEqInProof_45] at hμ hμ'
    obtain ⟨p1, e1⟩ := logIdentity_216 hh hη hμ
    obtain ⟨p2, e2⟩ := logIdentity_216 hh hη hμ'
    unfold MatrixInProof.of_applyInProof
    simp only [p1, p2, ↓reduceIte, e1, e2]
  · by_contra hNeInProof
    obtain ⟨i, hi, hmem⟩ := existsIcoToNat hP hk₀ g hHIdentity hEqInProof_45 hNeInProof
    simp only [Finset.mem_Ico, zero_add] at hi
    exact hoff i (hToNatIdentity ▸ hi.2) hmem

theorem measurableConditionLeOne_5 {h η : ℝ} {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) :
    MeasurableCondition m (P.of_applyInProof h η) ∧ ∀ j μ, P.of_applyInProof h η j μ ≤ 1 := by
  have hle : ∀ j μ, P.of_applyInProof h η j μ ≤ 1 := by
    intro j μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, hle⟩
  · unfold MatrixInProof.of_applyInProof
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
      (((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil)
  · unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hP.2.2.1 _ _ hj
    · rfl

theorem ofApplyMatrix_4 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) {h η : ℝ}
    {A : ℝ≥0} {f : σ → ℤ → ℕ} (hA1 : 1 / 2 ≤ A) (hA2 : A ≤ 1)
    (hplImpl : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1) :
    BoxTileEstimates.ArtinLSeriesCondition_5 e (ofApply h η (matrixInProof_118 A f)) := by
  have hA1' : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hA1
  intro π j μ
  simp only [ofApply, matrixInProof_118, matrixInProof_119, MatrixInProof.of_applyInProof, MatrixInProof.matrixInProof_42]
  by_cases h0 : 0 < μ
  · simp only [h0, ↓reduceIte]
    obtain ⟨p1, p2⟩ := hplImpl π (⌈Real.log (μ / h) / η⌉ - 1)
    generalize f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) = a at p1 p2 ⊢
    generalize f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) = b at p1 p2 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | simp
    · split_ifs <;> simp [hA2]
    · split_ifs <;> first | omega | (simp; done) | (simp; right; linarith)
  · simp [h0]

end ArtinLSeries.CeilMeasurableOfCountableTheory
