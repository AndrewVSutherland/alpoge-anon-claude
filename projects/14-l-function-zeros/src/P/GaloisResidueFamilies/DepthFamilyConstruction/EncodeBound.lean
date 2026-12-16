module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.IoiLeLog

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.NatFloorMeasurableFromNatTheory
open ZeroFreeHalfPlane

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def addNotMemInsert (ε x : ℝ≥0) : ℝ≥0 := ε * (⌊x / ε⌋₊ : ℝ≥0)

theorem xBound_19 {ε : ℝ≥0} (x : ℝ≥0) : addNotMemInsert ε x ≤ x := by
  unfold addNotMemInsert
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · calc ε * (⌊x / ε⌋₊ : ℝ≥0) ≤ ε * (x / ε) := by gcongr; exact Nat.floor_le bot_le
      _ = x := by field_simp

theorem subBound_81 {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0) : (x : ℝ) - addNotMemInsert ε x ≤ ε := by
  have h1 : x / ε < ⌊x / ε⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : x < addNotMemInsert ε x + ε := by
    calc x = ε * (x / ε) := by field_simp
      _ < ε * (⌊x / ε⌋₊ + 1) := mul_lt_mul_of_pos_left h1 hε
      _ = addNotMemInsert ε x + ε := by unfold addNotMemInsert; ring
  have : (x : ℝ) < (addNotMemInsert ε x : ℝ) + ε := by exact_mod_cast h2
  linarith

theorem monotoneInProof_90 (ε : ℝ≥0) : Monotone (addNotMemInsert ε) := fun x y h => by
  unfold addNotMemInsert
  gcongr

theorem valueEqZero_1432 (ε : ℝ≥0) : addNotMemInsert ε 0 = 0 := by simp [addNotMemInsert]

theorem measurableGt_23 {f : ℝ → ℝ≥0} (hf : Measurable f) (ε : ℝ≥0) : Measurable fun μ => addNotMemInsert ε (f μ) := by
  unfold addNotMemInsert
  exact measurable_const.mul (measurable_from_nat.comp (hf.div_const ε).nat_floor)

def artinLSeries_54 (ε : ℝ≥0) (a : MeasurableBddAboveCarrier L) : MeasurableBddAboveCarrier L := fun τ k μ => addNotMemInsert ε (a τ k μ)

theorem subringInProof_307 {g : TendstoFinsetSumCondition} {m : ℕ} {a : MeasurableBddAboveCarrier L} (ε : ℝ≥0) (ha : MeasurableBddAboveCarrier.subringInProof_3 g m a) : MeasurableBddAboveCarrier.subringInProof_3 g m (artinLSeries_54 ε a) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, hanti, hz⟩, ⟨hc, h0⟩, h1⟩ := ha τ
  refine ⟨⟨fun k => measurableGt_23 (hm k) ε, ⟨B, fun k μ => (xBound_19 _).trans (hB k μ)⟩,
    fun k μ => monotoneInProof_90 ε (hanti k μ), fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    fun k μ => (xBound_19 _).trans (h1 k μ)⟩
  · funext μ
    simp [artinLSeries_54, hz k hk, valueEqZero_1432]
  · simp only [artinLSeries_54]
    rw [hc k i hi μ hμ μ' hμ']
  · simp only [artinLSeries_54]
    rw [h0 k μ hμ, valueEqZero_1432]

theorem iocMembership_8 {g : TendstoFinsetSumCondition} {i : ℕ} (hi : i < g.K) {μ : ℝ} (h : μ ∈ g.tendstoGtElimDistinct i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h1, h2⟩ := h
  have hη := g.hValuePos_2
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) g.hValuePos.le)⟩
  · have : g.β ≤ g.β * Real.exp (i * g.η) :=
      le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (by positivity))
    linarith
  · have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    nlinarith

def mvPolynomialEqAeval (g : TendstoFinsetSumCondition) (i : ℕ) : ℝ := g.β * Real.exp ((i + 1) * g.η)

theorem elimMemRange (g : TendstoFinsetSumCondition) (i : ℕ) : mvPolynomialEqAeval g i ∈ g.tendstoGtElimDistinct i := by
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.hValuePos, le_rfl⟩
  nlinarith [g.hValuePos_2]

def encodeBound_2 (g : TendstoFinsetSumCondition) (n N : ℕ) (ε : ℝ≥0) (a : MeasurableBddAboveCarrier L) : (L ≃ₐ[ℚ] L) → Fin n → Fin g.K → Fin (N + 1) :=
  fun τ k i => ⟨min N ⌊a τ k (mvPolynomialEqAeval g i) / ε⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem nBound_40 {ε : ℝ≥0} {N : ℕ} (hN : ⌊ε⁻¹⌋₊ ≤ N) {x : ℝ≥0} (hx : x ≤ 1) : ⌊x / ε⌋₊ ≤ N := by
  refine (Nat.floor_mono ?_).trans hN
  simpa [one_div] using div_le_div_of_nonneg_right hx (bot_le : (0 : ℝ≥0) ≤ ε)

theorem artinLSeriesIdentity_4 {g : TendstoFinsetSumCondition} {n N : ℕ} {ε : ℝ≥0} (hN : ⌊ε⁻¹⌋₊ ≤ N) {m m' : ℕ} {a b : MeasurableBddAboveCarrier L}
    (ha : MeasurableBddAboveCarrier.subringInProof_3 g m a) (hb : MeasurableBddAboveCarrier.subringInProof_3 g m' b) (hm : m ≤ n) (hm' : m' ≤ n)
    (h : encodeBound_2 g n N ε a = encodeBound_2 g n N ε b) : artinLSeries_54 ε a = artinLSeries_54 ε b := by
  funext τ k μ
  simp only [artinLSeries_54]
  by_cases hk : k < n
  · by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      have hp := elimMemRange g i
      rw [(ha τ).2.1.1 k i hi μ hValuePos_29 _ hp, (hb τ).2.1.1 k i hi μ hValuePos_29 _ hp]
      have hc := congrArg Fin.val (congrFun (congrFun (congrFun h τ) ⟨k, hk⟩) ⟨i, hi⟩)
      simp only [encodeBound_2] at hc
      rw [min_eq_right (nBound_40 hN ((ha τ).2.2 k _)),
        min_eq_right (nBound_40 hN ((hb τ).2.2 k _))] at hc
      simp only [addNotMemInsert, hc]
    · push_neg at hμ
      rw [(ha τ).2.1.2 k μ hμ, (hb τ).2.1.2 k μ hμ]
  · push_neg at hk
    rw [(ha τ).1.2.2.2 k (hm.trans hk), (hb τ).1.2.2.2 k (hm'.trans hk)]

theorem cardBound_198 {g : TendstoFinsetSumCondition} {m : ℕ} {a : MeasurableBddAboveCarrier L} (ha : MeasurableBddAboveCarrier.subringInProof_3 g m a) {ε : ℝ≥0} (hε : 0 < ε) :
    rangeIoi_12 m a (artinLSeries_54 ε a) ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
  have key : ∀ τ k, (∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * a τ k μ / μ) +
      (∫ μ in Set.Ioi (0 : ℝ), (artinLSeries_54 ε a τ k μ : ℝ) * artinLSeries_54 ε a τ k μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * artinLSeries_54 ε a τ k μ / μ ≤ (ε : ℝ) ^ 2 * (g.K * g.η) := by
    intro τ k
    have hsupp : ∀ μ, a τ k μ ≠ 0 → μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
      intro μ hμ
      by_contra hn
      refine hμ ((ha τ).2.1.2 k μ fun i hi hmem => hn (iocMembership_8 hi hmem))
    have differentiableOnEqExp : Real.log (g.β * Real.exp (g.K * g.η) / g.β) = g.K * g.η := by
      rw [mul_div_cancel_left₀ _ g.hValuePos.ne', Real.log_exp]
    rw [← differentiableOnEqExp]
    refine MemComplSingletonIffSetIntegralTheory.ioiLeLog_3 ((ha τ).1.1 k) (measurableGt_23 ((ha τ).1.1 k) ε) ((ha τ).2.2 k)
      (fun μ => (xBound_19 _).trans ((ha τ).2.2 k μ)) g.hValuePos ?_ hsupp ?_ ?_
    · exact le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (by have := g.hValuePos_2; positivity))
    · intro μ hμ
      refine hsupp μ fun h0 => hμ ?_
      simp [artinLSeries_54, h0, valueEqZero_1432]
    · intro μ
      have h1 : ((addNotMemInsert ε (a τ k μ) : ℝ≥0) : ℝ) ≤ a τ k μ := by exact_mod_cast xBound_19 _
      have h2 : 0 ≤ (a τ k μ : ℝ) - (addNotMemInsert ε (a τ k μ) : ℝ) := by linarith
      rw [abs_of_nonneg h2]
      exact subBound_81 hε _
  unfold rangeIoi_12 rangeIoi_5 rangeIoi
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, ∑ _k ∈ Finset.range m, (ε : ℝ) ^ 2 * (g.K * g.η) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => key τ k
    _ = Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.NatFloorMeasurableFromNatTheory
