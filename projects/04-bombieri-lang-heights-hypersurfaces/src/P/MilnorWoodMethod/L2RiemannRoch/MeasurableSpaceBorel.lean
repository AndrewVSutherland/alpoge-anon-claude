import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace measurableSpaceBorel

theorem sliceEqCons {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1))
    (z : Space n) :
    (U.slice a).detLogIff z = U.detLogIff (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) := by
  ext x
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, SpaceMvPolynomialIsCoveringMapOnData.slice, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simp only [Fin.tail]
    rw [← h0]
    exact (Fin.cons_self_tail (U.p x)).symm
  · rintro ⟨hx, hp⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact Fin.tail_cons _ _

theorem sliceEqCons_4 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1))
    (g : X → ℝ≥0∞) (z : Space n) :
    ∑' x : (U.slice a).detLogIff z, g x * ENNReal.ofReal (1 + detIdentity ((U.slice a).p x)) =
      (∑' x : U.detLogIff (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z), g x) *
        ENNReal.ofReal (1 + detIdentity z) := by
  have h1 : ∑' x : (U.slice a).detLogIff z, g x * ENNReal.ofReal (1 + detIdentity ((U.slice a).p x)) =
      ∑' x : (U.slice a).detLogIff z, g x * ENNReal.ofReal (1 + detIdentity z) := by
    refine tsum_congr fun x => ?_
    have hx : (U.slice a).p x = z := x.2.2
    rw [hx]
  rw [h1, sliceEqCons, ENNReal.tsum_mul_right]

end measurableSpaceBorel

theorem measurableSpaceBorel : ModelConditionCondition_65 := by
  intro hL hC n X _ U g hU hg hm
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hmeas⟩ := (hL.mass (n + 1) X U hU).1.2.2.2
  have hgm : Measurable (U.Ω.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).measurable
  have hG : Measurable fun ξ => ∑' x : U.detLogIff ξ, g x := (hmeas g hgm).1
  filter_upwards [hC n (fun ξ => ∑' x : U.detLogIff ξ, g x) hG hm] with a ha
  show ∫⁻ z, ∑' x : (U.slice a).detLogIff z,
    g x * ENNReal.ofReal (1 + detIdentity ((U.slice a).p x)) < ⊤
  exact lt_of_eq_of_lt (lintegral_congr fun z => measurableSpaceBorel.sliceEqCons_4 U a g z) ha

end Arithmetic.MilnorWood.CountImpl
