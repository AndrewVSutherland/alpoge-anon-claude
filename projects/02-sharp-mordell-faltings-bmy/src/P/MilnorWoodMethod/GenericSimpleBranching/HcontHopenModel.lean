import P.MilnorWoodMethod.GenericSimpleBranching.ContainsSpecialLinear

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition

open Set Filter Topology Metric
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)

theorem hcontHopen_2 {B : Type} [TopologicalSpace B] {U : SpaceMvPolynomialIsCoveringMapOnData B 1} {k : ℕ}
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
  intro _ hEa hAB g n S₀ X _ U M ψ hg hU hmodImpl hform hBaseChangeIdentity_3 k β e σ r hE
  have lmulCharpoly_4 := hcontHopen_2 hE
  choose N E M' hM hordImpl using fun i => hBaseChangeIdentity_3 (σ i) (lmulCharpoly_4 i)
  have hOrderDistinct : ∀ x, (M x).cardLeDistBound = S₀ := fun x => (hform x).1.1.2.2.2
  choose v hv0Impl hNormLeX c hc0 transvectionInProof_6 using fun i =>
    hAB g n (N i) (E i) (M ∘ σ i) (M' i) hg (hM i) (fun s => by
      refine ⟨?_, (hform (σ i s)).2⟩
      have h := (hform (σ i s)).1
      simp only [Function.comp_apply, hOrderDistinct]
      exact h)
  choose H hH using fun x =>
    ((hEa.birationalInProof_5 g (M x).toMvPolynomialPolynomialConstBallData (hform x).1.1.1 (hform x).2).1)
  have hwt : ∀ x, ((∑ a, aIdentity (M x).toMvPolynomialPolynomialConstBallData a : ℕ) : ℝ) = ((∑ i ∈ S₀, i : ℕ) : ℝ) := by
    intro x
    rw [(hEa.birationalInProof_3 g (M x).toMvPolynomialPolynomialConstBallData (hform x).1.1.1).2.2.1.1]
    exact_mod_cast congrArg (fun G => ∑ i ∈ G, i) (hOrderDistinct x)
  obtain ⟨T, h, hT, intermediateFieldInProof_131, hbasis⟩ := hEa.algebraMapIdentity_61 g X U (fun x => (M x).toMvPolynomialPolynomialConstBallData) S₀ hg hU
    (fun x => ⟨(hform x).1.1.1, (hform x).1.1.2.2.1, hOrderDistinct x, (hform x).2⟩)
    (fun j w => hmodImpl (Sum.inl (j, w)))
  have hsecImpl : ∀ (l : ℕ) t, ∃ ξ, U.OpensDifferentiableAtToMulData ξ ∧ (∀ x ∈ U.detLogIff t, ξ x = 1) ∧
      U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l /
        (1 + Hyperbolic.detIdentity (U.p x)) ^ 2)) < ⊤ :=
    fun l => hEa.tensorInProof_2 g l X (X × ℂ × ℂ) U T Prod.fst h H hT intermediateFieldInProof_131
      (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have hlowImpl : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [transvectionInProof_6 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hEa.positive X U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i) hU hE hlowImpl hsecImpl
  refine ⟨b, v, ?_, fun i => ⟨hv0Impl i, ?_, fun p => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    push_cast at hP ⊢
    linarith
  · have := hordImpl i
    simpa [hb, neg_div] using this
  · simpa [hb] using hNormLeX i p

end Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition
