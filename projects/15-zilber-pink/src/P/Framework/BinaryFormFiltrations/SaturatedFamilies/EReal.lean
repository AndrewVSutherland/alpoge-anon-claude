module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ToOrderHomToOrderEmbedding
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace MonotoneOnToRealTheory

def eReal_5 (x : submonoidEnd_2 Λ M) : EReal := -(x.ringHomEqSupport : EReal)

theorem submonoidEndEqZero_2 : submonoidEnd_2.ringHomEqSupport (⊤ : submonoidEnd_2 Λ M) = 0 := by
  simpa [submonoidEnd_2.subEqTop_4] using submonoidEnd_2.valueEqZero_43 (Λ := Λ) (⊤ : M.Sub Unit)
theorem botIdentity_7 : submonoidEnd_2.ringHomEqSupport (⊥ : submonoidEnd_2 Λ M) = 0 := by
  simpa [submonoidEnd_2.subEqBot_7] using submonoidEnd_2.valueEqZero_43 (Λ := Λ) (⊥ : M.Sub Unit)

theorem eRealSubmonoidEnd_2 : L2Filtration.DegERealBotData (eReal_5 : submonoidEnd_2 Λ M → EReal) := by
  refine ⟨by simp [eReal_5, botIdentity_7], by simp [eReal_5, submonoidEndEqZero_2], fun x => by simp [eReal_5],
    fun x y => ?_, ?_⟩
  · simp only [eReal_5]
    rcases eq_or_ne x.ringHomEqSupport ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.ringHomEqSupport ∞ with hy | hy
    · simp [hy]
    have smImpl := submonoidEnd_2.addBound_63 x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).ringHomEqSupport ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans smImpl)
    have hi : (x ⊓ y).ringHomEqSupport ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans smImpl)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 smImpl
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.ringHomEqSupport.toReal) + -(y.ringHomEqSupport.toReal) ≤ -((x ⊔ y).ringHomEqSupport.toReal) + -((x ⊓ y).ringHomEqSupport.toReal))
  · let _ := RealValuedLattice.metricSpaceInProof (L := submonoidEnd_2 Λ M)
    have rankBound_2 : LowerSemicontinuous (submonoidEnd_2.ringHomEqSupport : submonoidEnd_2 Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra hNeInProof
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 hNeInProof)
      exact (not_le.2 hc)
        (submonoidEnd_2.cBound_2 u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone rankBound_2
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem eRealSubmonoidEnd : L2Filtration.DegMatrixCondition (eReal_5 : submonoidEnd_2 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [eReal_5, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [L2Filtration.stepEqBot]
  split_ifs <;> simp [eReal_5, submonoidEndEqZero_2, botIdentity_7]

theorem integrableEqStep_3 (ξ : submonoidEnd Λ M) : L2Filtration.polynomialMvPolynomial_2 eReal_5 0 ξ = ξ.matrixInProof_16 := by
  simp [L2Filtration.polynomialMvPolynomial_2, submonoidEnd.matrixInProof_16, eReal_5]

theorem lowerSemicontinuousMatrix : LowerSemicontinuous (submonoidEnd.matrixInProof_16 : submonoidEnd Λ M → ℝ≥0∞) := by
  have e : L2Filtration.polynomialMvPolynomial_2 (eReal_5 (Λ := Λ) (M := M)) 0 = submonoidEnd.matrixInProof_16 := funext integrableEqStep_3
  exact e ▸ eRealSubmonoidEnd.lowerSemicontinuousDeg eRealSubmonoidEnd_2

theorem stepDistinct_3 {ξ : submonoidEnd Λ M} (fin : (range ξ.step).Finite) (h : ξ.MatrixSubmonoidEndCondition) (a : ℝ) : (ξ.step a).ringHomEqSupport ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := L2Filtration.stepIdentity_19 fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem matrixEqENNReal {ξ : submonoidEnd Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).ringHomEqSupport ≠ ∞) :
    ξ.matrixInProof_16 = ENNReal.ofReal (∫ a, (ξ.step a).ringHomEqSupport.toReal) := by
  have int : Integrable fun a => (ξ.step a).ringHomEqSupport.toReal :=
    L2Filtration.integrableGtStep_3 fin (fun S => S.ringHomEqSupport.toReal) (by simp [botIdentity_7]) (by simp [submonoidEndEqZero_2])
  rw [submonoidEnd.matrixInProof_16, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem rangeStrictBound_3 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) : ∃ y : submonoidEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε ∧ y.ringHomEqSupport ≤ ξ.ringHomEqSupport := by
  obtain ⟨y, fin, -, isOpenMemTarget, le⟩ := eRealSubmonoidEnd.rangeLtDeg eRealSubmonoidEnd_2 ξ hε
  rw [integrableEqStep_3, integrableEqStep_3] at le
  exact ⟨y, fin, stepDistinct_3 fin (ne_top_of_le_ne_top h le), isOpenMemTarget, ENNReal.toReal_mono h le⟩

theorem existsIsAlgebraicEval (ξ : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : submonoidEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : submonoidEnd_2 Λ M, a.ringHomEqSupport ≠ ∞ → b.ringHomEqSupport ≠ ∞ → (a ⊔ b).ringHomEqSupport ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (submonoidEnd_2.addBound_63 a b))
  have isOpenMemTarget : ∀ x : submonoidEnd_2 Λ M, ∀ δ > 0, ∃ b : submonoidEnd_2 Λ M, b.ringHomEqSupport ≠ ∞ ∧ RealValuedLattice.rankDistance x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, isOpenMemTarget⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨submonoidEnd_2.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (submonoidEnd_2.genLeENNReal f 𝔟 hb), ?_⟩
    exact ((submonoidEnd_2.iffSubBoundMonotone x (submonoidEnd_2.gen Λ f 𝔟 hb) (δ / 2)).2 isOpenMemTarget).trans_lt (half_lt_self hδ)
  have top : (⊤ : submonoidEnd_2 Λ M).ringHomEqSupport ≠ ∞ := by simp [submonoidEndEqZero_2]
  have bot : (⊥ : submonoidEnd_2 Λ M).ringHomEqSupport ≠ ∞ := by simp [botIdentity_7]
  have dense := L2Filtration.denseMembership (𝒟 := {x : submonoidEnd_2 Λ M | x.ringHomEqSupport ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => isOpenMemTarget x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end MonotoneOnToRealTheory
end BinaryForms
end ArithmeticProofFramework
