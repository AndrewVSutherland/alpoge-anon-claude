module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.MeasureSubgroupEquivCondition
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.Integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

def polynomialIdentity_2 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem polynomialIdentity_35 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : IntegralIdentityLogCondition n (polynomialIdentity_2 p t) :=
  IntegralIdentityLogCondition.memLpOfBound (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold polynomialIdentity_2; split_ifs <;> simp [(Fact.out : p.Prime).one_le])

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : PointHyperplaneModel a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, IntegralIdentityLogCondition n φ → Compatible (J.I φ) X
  placeInProof : (J.I fun _ => 1).IsStarExtremal
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (polynomialIdentity_2 p t))
  upper : ∀ t, lo ≤ t → Le (J.I (polynomialIdentity_2 p t)) ((p * t).toNNReal • X)

theorem MeasureSubgroupEquivCondition.polynomialEqEval_8 [IsAlgClosed K] (hM : M.mass = 1) {X P₀ : PointHyperplaneModel a} {lo : ℝ} {D : Set ℝ}
    (R₀ : MeasureSubgroupEquivCondition X P₀ lo D) (hD : Dense D) (hP : P₀.IsStarExtremal) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.wittVectorIdentity_32 hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => pairing (R.E t) (R.E t), fun s t h => R.monoCompatLe trivial trivial h, hR⟩
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = pairing P₀ P₀ := fun t h =>
    eqvEqvEq (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (pairing P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, hJImpl, hW⟩ := coeffEqMvPolynomial (n := G.measure) R.E
    (fun s t => R.compat s trivial t trivial)
    (fun s t h => R.mono s trivial t trivial h) fun s t h => by
      rw [R.supportIdentity s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero]
      exact (ENNReal.toReal_ofReal (valueNonneg_76 _)).symm
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx ⟨h.1, h.2⟩) (measure_union_null hlo hhi)
  have hA : IntegralIdentityLogCondition G.measure fun _ => (1 : ℝ) := IntegralIdentityLogCondition.const zero_le_one
  have hI : ∀ t, IntegralIdentityLogCondition G.measure ((Iic t).indicator 1) := fun t => hA.indicatorInProof measurableSet_Iic
  have h1P : Eqv (J.I fun _ => 1) P₀ := eqvE (J.comapAlgebraMap_2 (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (eqvE (hJImpl (p * lo)) (R.top _ trivial le_rfl))
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ : ∀ t, Eqv (J.I (polynomialIdentity_2 p t)) (R.Q t) := fun t => by
    have hs := J.boxCondition_4 hA ((hI t).smul ((p : ℝ≥0) - 1)) (polynomialIdentity_35 (p := p) t)
      (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [polynomialIdentity_2, hx, hc])
    exact eqvInProof_23 (boxCondition_2 hs h1P (eqvE (J.eqvSmul _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (eqvSmul (hJImpl t) _)) (eqvInProof_2 _)) (R.sum t trivial)
  have hEqv_4 : ∀ {A B C : PointHyperplaneModel a}, Le A B → Eqv B C → Le A C := fun ⟨D, h⟩ e =>
    ⟨D, boxCondition_2 h (eqvInProof_2 _) (eqvInProof_2 _) e⟩
  have hEqv_7 : ∀ {A B C : PointHyperplaneModel a}, Le B A → Eqv B C → Le C A := fun ⟨D, h⟩ e =>
    ⟨D, boxCondition_2 h e (eqvInProof_2 _) (eqvInProof_2 _)⟩
  exact ⟨{ n := G.measure, supp := hs, J := J
           base := fun hφ => hW X (fun t => R.base t trivial) _ hφ
           placeInProof := hP.congr hM (eqvInProof h1P)
           lower := fun t ht => hEqv_4 (by simpa only [min_eq_left ht] using R.lower t trivial)
             (eqvInProof (hQ t))
           upper := fun t ht => hEqv_7 (R.upper t trivial ht) (eqvInProof (hQ t)) }⟩

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
