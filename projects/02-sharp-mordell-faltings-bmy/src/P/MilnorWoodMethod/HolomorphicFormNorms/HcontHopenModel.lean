import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

theorem hcontHopen {B : Type} [TopologicalSpace B] {U : SpaceMvPolynomialIsCoveringMapOnData B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.MvPolynomialEvalCondition_7 β e σ r)
    (i : Fin k) : U.PowerSeriesCoeffCondition (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (arithmeticInProof_5 (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have logHeightLeFinrank : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [logHeightLeFinrank] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have hMeromorphicAtGt : MeromorphicAt (fun s => elimInProof_11 (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [elimInProof_11, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [elimInProof_11, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine hMeromorphicAtGt.congr ?_
    filter_upwards [logHeightLeFinrank] with s hs
    exact ((hmem s hs).2).symm

theorem hcontHopenModel : ModelConditionCondition_21 := by
  intro _ hSubmoduleLeM logMax_19 hAB hDS hPos fibreInProof_3 g B _ U C G ψ k β e σ r hU hE hNF
  have lmulCharpoly_4 := hcontHopen hE
  choose N E C' hmodImpl hordImpl using fun i => hNF.model (σ i) (lmulCharpoly_4 i)
  choose v hv0Impl hcoefImpl c hc0 transvectionInProof_6 using fun i =>
    hAB g (N i) (E i) (C ∘ σ i) (C' i) hNF.pos (hmodImpl i) (fun s =>
      ⟨(hNF.fibre (σ i s)).1, (hNF.fibre (σ i s)).2.1, (hNF.fibre (σ i s)).2.2.1,
        ((hNF.fibre (σ i s)).2.2.2.1.trans (hNF.fibre (σ i 0)).2.2.2.1.symm),
        (hNF.fibre (σ i s)).2.2.2.2⟩)
  choose H hH using fun x => ((logMax_19 g (C x) (hNF.fibre x).1 (hNF.fibre x).2.2.2.2).1)
  have hwt : ∀ x, ((∑ a, aIdentity (C x) a : ℕ) : ℝ) = ((∑ i ∈ G, i : ℕ) : ℝ) := by
    intro x
    rw [(hSubmoduleLeM g (C x) (hNF.fibre x).1).2.2.1.1, (hNF.fibre x).2.2.2.1]
  obtain ⟨T, h, hT, intermediateFieldInProof_131, hbasis⟩ := fibreInProof_3 g B U C G hNF.pos hU
    (fun x => ⟨(hNF.fibre x).1, (hNF.fibre x).2.2.1, (hNF.fibre x).2.2.2.1,
      (hNF.fibre x).2.2.2.2⟩) hNF.detIdentityZeroLeOne
  have hsecImpl : ∀ (l : ℕ) t, ∃ ξ, U.OpensDifferentiableAtToMulData ξ ∧ (∀ x ∈ U.detLogIff t, ξ x = 1) ∧
      U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + detIdentity (U.p x)) ^ 2)) < ⊤ :=
    fun l => hDS g l B (B × ℂ × ℂ) U T Prod.fst h H hT intermediateFieldInProof_131 (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have hlowImpl : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [transvectionInProof_6 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hPos B U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i) hU hE hlowImpl hsecImpl
  refine ⟨b, v, ?_, fun i => ⟨hv0Impl i, ?_, fun j w => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    linarith
  · have := hordImpl i
    simpa [hb, neg_div] using this
  · simpa [hb] using hcoefImpl i j w

end Arithmetic.MilnorWood.FormsL2Norm
