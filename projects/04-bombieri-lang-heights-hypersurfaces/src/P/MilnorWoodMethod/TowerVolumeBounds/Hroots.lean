import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Core
open Hyperbolic (Space detIdentity)

variable {X X' : Type} {n : ℕ}

private lemma sumLeSumOfSubsetOfNonnegLogNonnegLe (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.eNNRealLeMetric g ≤ U.eNNRealLeMetric g' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma logGt_6 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.LinearIndependentCondition fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : Arithmetic.MilnorWood.sNeMass (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [Arithmetic.MilnorWood.sNeMass, detIdentity]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma sumMembership_22 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.LinearIndependentCondition (B i)) : U.LinearIndependentCondition (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, haddImpl, -⟩ := l.detIdentityZeroLeOne n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact haddImpl _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sumMembershipRange (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {B : X → ℝ} (h : U.LinearIndependentCondition B)
    (k : ℕ) : U.LinearIndependentCondition ((k : ℝ) • B) := by
  have := sumMembership_22 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma subZero_2 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {B : X → ℝ} (h : U.LinearIndependentCondition B) :
    U.IsCoveringMapOnCondition B :=
  ⟨B, 0, h, (l.detIdentityZeroLeOne n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma hBHC (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ} (hφ : U.IsCoveringMapOnCondition φ)
    (hψ : U.IsCoveringMapOnCondition ψ) : U.IsCoveringMapOnCondition (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, haddImpl, -⟩ := l.detIdentityZeroLeOne n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', haddImpl _ _ hB hC, haddImpl _ _ hB' hC', by abel⟩

private lemma hBHC_2 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ} (hφ : U.IsCoveringMapOnCondition φ)
    (hψ : U.IsCoveringMapOnCondition ψ) : U.IsCoveringMapOnCondition (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, haddImpl, -⟩ := l.detIdentityZeroLeOne n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, haddImpl _ _ hB hC', haddImpl _ _ hB' hC, by abel⟩

private lemma hBSubmodule {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ} (h : U.IsCoveringMapOnCondition φ) : U.ContinuousOnClosedBallCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma hBInProof_2 {n' : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {U' : SpaceMvPolynomialIsCoveringMapOnData X n'} (transcendentalAlgebraMap_9 : ∀ B, U.LinearIndependentCondition B → U'.LinearIndependentCondition B) {φ : X → ℝ}
    (h : U.IsCoveringMapOnCondition φ) : U'.IsCoveringMapOnCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', transcendentalAlgebraMap_9 B hB, transcendentalAlgebraMap_9 B' hB', rfl⟩

private lemma arithmeticInProof_237 {U U' : SpaceMvPolynomialIsCoveringMapOnData X n} (mvPowerSeriesPderiv : U'.Ω ⊆ U.Ω) (hmodImpl : ∀ f, U.MvPolynomialEvalCondition_3 f → U'.MvPolynomialEvalCondition_3 f)
    {B : X → ℝ} (h : U.LinearIndependentCondition B) : U'.LinearIndependentCondition B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => hmodImpl _ (hW i), fun x hx => hpos x (mvPowerSeriesPderiv hx)⟩


private lemma pullLtTop (l : ModelCondition) {e : ℕ} {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} {π : X' → X}
    (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V J) (hπ : U.ChartMvPolynomialChartAtSourceData π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (hENNRealGt : U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (hIcoMembership : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).eNNRealLeMetric (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, hPull_18, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, hCover_9, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [hPull_18 _ hg]
  calc (U.pull π).eNNRealLeMetric (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).eNNRealLeMetric (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun z hz => ?_
        by_cases hJImpl : J (π z) = 0
        · simp [hJImpl]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 hJImpl) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [hIcoMembership z hz])
    _ = U.eNNRealLeMetric (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := hCover_9 _
    _ ≤ U.eNNRealLeMetric (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hENNRealGt


private lemma spaceIdentity {D : MvPolynomial (Fin 1) ℂ} (hD : D ≠ 0) :
    {t : ℂ | MvPolynomial.eval (fun _ => t) D = 0}.Finite := by
  set D' : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) D with hD'
  have hcomp : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Subsingleton.elim i 0]
  have hinv : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) D' = D := by
    rw [hD', ← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
  have hValueNonneg_52 : D' ≠ 0 := by
    intro h0
    apply hD
    rw [← hinv, h0, map_zero]
  refine (Polynomial.finite_setOfPred_isRoot hValueNonneg_52).subset fun t ht => ?_
  have heval : Polynomial.eval t D' = MvPolynomial.eval (fun _ => t) D := by
    rw [hD', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    simp
  show Polynomial.IsRoot D' t
  rw [Polynomial.IsRoot.def, heval]
  exact ht

private lemma mvPolynomialEqZero_80 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.IsConnectedCondition) {h : X → ℂ}
    (hh : U.MvPolynomialEvalCondition_3 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ x ∈ U.Ω, h x = 0 → MvPolynomial.eval (U.p x) Q = 0 := by
  obtain ⟨-, -, -, hnorm, -⟩ := l.detIdentityZeroLeOne n X U hU.1
  obtain ⟨a, P, hP⟩ := hnorm h hh
  have hQ : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → MvPolynomial.eval ξ (P.coeff 0) =
      ∏ i ∈ (hU.1.2.2.2 ξ).toFinset, (0 - MvPolynomial.eval ξ U.Δ ^ a * h i) := by
    intro ξ hξ
    rw [← Polynomial.eval₂_at_zero, hP ξ hξ 0, finprod_mem_eq_finite_toFinset_prod _ (hU.1.2.2.2 ξ)]
  refine ⟨P.coeff 0, fun hAevalGtElim => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, hidImpl, -⟩ := l.fderivIdentity_2 n X U hU.1
    have mvPolynomialInProof_1019 := (hidImpl hU.2.isPreconnected h hh.1 h0).2
    obtain ⟨x₀, hx₀, -⟩ := h0
    have hopen : IsOpen {ξ : Space n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
    have hpos := hopen.measure_pos volume ⟨U.p x₀, hU.1.2.1 x₀ hx₀⟩
    obtain ⟨ξ, hξ, hSupportMembership_3⟩ : ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ξ ∉ U.p '' {x ∈ U.Ω | h x = 0} := by
      by_contra hc
      refine hpos.ne' (measure_mono_null (fun ξ hξ => ?_) mvPolynomialInProof_1019)
      by_contra hSupportMembership_3
      exact hc ⟨ξ, hξ, hSupportMembership_3⟩
    have h1 := hQ ξ hξ
    rw [hAevalGtElim, map_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    rw [Set.Finite.mem_toFinset] at hx
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hx0
    rcases hx0 with hx0 | hx0
    · exact pow_ne_zero a hξ hx0
    · exact hSupportMembership_3 ⟨x, ⟨hx.1, hx0⟩, hx.2⟩
  · have hξ := hU.1.2.1 x hx
    rw [hQ _ hξ]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hx, rfl⟩) ?_
    rw [hx0, mul_zero, sub_zero]

private lemma valueNeZero_193 (l : ModelCondition) {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hU : U.IsConnectedCondition)
    (hUV : U.CoeffCondition_4 V J) {h : X → ℂ} (hh : U.MvPolynomialEvalCondition_3 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ V.Ω, h x ≠ 0 := by
  obtain ⟨-, ⟨v, hvImpl⟩, ⟨g, hg, hBaseChangeDistinct, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, hidImpl, -⟩ := l.fderivIdentity_2 n X U hU.1
  have hclImpl := (hidImpl hU.2.isPreconnected h hh.1 h0).1
  rw [hBaseChangeDistinct] at hvImpl ⊢
  obtain ⟨W, isOpenInProof_31, hWeq⟩ := continuousOn_iff'.1 (hcont g hg.1) {0}ᶜ isOpen_compl_singleton
  have hvW : v ∈ W ∩ U.Ω := by
    rw [← hWeq]
    exact ⟨hvImpl.2, hvImpl.1⟩
  obtain ⟨x, hxW, hxU, hx⟩ := mem_closure_iff.1 (hclImpl hvImpl.1) W isOpenInProof_31 hvW.1
  have hxg : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := by
    rw [hWeq]
    exact ⟨hxW, hxU⟩
  exact ⟨x, ⟨hxU, hxg.1⟩, hx⟩

private lemma mvPolynomialIdentity_503 (l : ModelCondition) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ L in evalIdentity_9 n, {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}.Finite := by
  let E : SpaceMvPolynomialIsCoveringMapOnData (Space (n + 1)) (n + 1) := ⟨∅, id, Q⟩
  have hE : E.MvPolynomialEvalCondition := ⟨hQ, fun x hx => hx.elim, IsCoveringMapOn.of_isEmpty _ _,
    fun ξ => Set.finite_empty.subset inter_subset_left⟩
  filter_upwards [(l.line n).2.2.2.2.2 _ E hE] with L hL
  refine (spaceIdentity hL.1.1).subset fun t ht => ?_
  show MvPolynomial.eval (fun _ => t) (MvPolynomial.aeval
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q) = 0
  have key := MvPolynomial.aeval_bind₁ (fun _ : Fin 1 => t)
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q
  rw [← MvPolynomial.aeval_eq_bind₁] at key
  erw [key]
  show MvPolynomial.eval (fun i => (MvPolynomial.aeval (fun _ : Fin 1 => t))
    (MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0)) Q = 0
  have ht' : MvPolynomial.eval (L.1 + t • L.2) Q = 0 := ht
  convert ht' using 3
  funext i
  simp [mul_comm]

theorem hrootsInProof : GeneratorsConditionCondition_3 := by
  intro l c E instNoIndexOfNat al uniformPointsSucc n X _ A U V J κ θ hU hκ hθ isDedekindDomainHeightOneSpectrum_8 hENNRealGt hUV η hη
  have hUs : U.MvPolynomialEvalCondition := hU.1
  have hVs : V.MvPolynomialEvalCondition := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := hUV.2.2.1
    rw [mvPowerSeriesPderiv]
    exact fun x hx => hx.1
  have hPull_5 : V.MvPolynomialEvalCondition_3 J := hUV.2.2.2.2.1
  have hJ0Impl : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨hV, -, hSubmoduleIdentity_12, hcov⟩ := l.change (n + 1) X U V J hU hUV
  have hUp : ∀ i, U.MvPolynomialEvalCondition_3 fun x => U.p x i := fun i => by
    simpa using (l.detIdentityZeroLeOne (n + 1) X U hUs).1 (MvPolynomial.X i)
  obtain ⟨m, hm, hLogEqBy_22⟩ : ∃ m : ℝ, 0 < m ∧ 2 * V.sSupEvalIdentity θ / m ≤ η := by
    refine ⟨2 * |V.sSupEvalIdentity θ| / η + 1, add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos, ?_⟩
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos)]
    have h1 : 2 * |V.sSupEvalIdentity θ| / η * η = 2 * |V.sSupEvalIdentity θ| := div_mul_cancel₀ _ hη.ne'
    nlinarith [le_abs_self (V.sSupEvalIdentity θ)]
  obtain ⟨h, hInrIdentity_8, listHeightLog, logHeightLeFinrank⟩ := isDedekindDomainHeightOneSpectrum_8
  obtain ⟨Q, hAevalGtElim, hQ⟩ := mvPolynomialEqZero_80 l hV (hUV.2.2.2.1 h hInrIdentity_8)
    (valueNeZero_193 l hU hUV hInrIdentity_8 listHeightLog)
  filter_upwards [logHeightLeFinrank m] with j hj
  obtain ⟨-, hConnectedComponentIn_2, -⟩ := instNoIndexOfNat X A j
  set π := A.proj j
  set e := (A.N j).index
  have hπ : U.ChartMvPolynomialChartAtSourceData π e := hConnectedComponentIn_2 (n + 1) U
  obtain ⟨hLinearMapEqBy, -, hPull_15, -, -⟩ := hcov (A.GenElimCondition j) π e hπ
  obtain ⟨hCover_13, -, -, hCover_23, hCover_11, -, -, -, -, -⟩ := l.cover (n + 1) X (A.GenElimCondition j) U π e hUs hπ
  obtain ⟨hWs, -, -, hCover_10, -, -, -, -, -, -⟩ := l.cover (n + 1) X (A.GenElimCondition j) V π e hVs hLinearMapEqBy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  have hPolynomialMvPolynomial_2 : ∀ φ, U.IsCoveringMapOnCondition φ → (V.pull π).IsCoveringMapOnCondition (φ ∘ π) := by
    intro φ hφ
    obtain ⟨B, B', hB, hB', hHB_3⟩ := hφ
    refine ⟨B ∘ π, B' ∘ π, arithmeticInProof_237 hWU hPull_15 (hCover_11 B hB),
      arithmeticInProof_237 hWU hPull_15 (hCover_11 B' hB'), ?_⟩
    rw [hHB_3]
    rfl
  have hPullEqBy_3 : (V.pull π).IsCoveringMapOnCondition (κ ∘ π) := hPolynomialMvPolynomial_2 κ hκ
  have hAlgebraMapEqIntermediateField_2 : (V.pull π).IsCoveringMapOnCondition (θ ∘ π) := hPolynomialMvPolynomial_2 θ hθ
  have hPullIdentity_3 : (V.pull π).LinearIndependentCondition fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    logGt_6 (hCover_10 J hPull_5) fun z hz => hJ0Impl _ hz
  have hPullEqBy_6 : (V.pull π).ContinuousOnClosedBallCondition fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m := by
    have h1 := hBSubmodule (hBHC_2 l hWs hPullEqBy_3 (subZero_2 l hWs hPullIdentity_3))
    have h2 := Submodule.smul_mem _ (1 / m) (hBSubmodule hAlgebraMapEqIntermediateField_2)
    have heq : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) =
        (κ ∘ π - fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) - (1 / m) • (θ ∘ π) := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have continuousInProof_102 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) (V.pull π).Ω :=
    ((l.detIdentityZeroLeOne (n + 1) _ (V.pull π) hWs).2.2.2.2.2.2.2.2 _ hPullEqBy_6).1
  have hOneDivPosIdentity_4 := pullLtTop l hU hUV hπ (hENNRealGt (1 / m) (one_div_pos.2 hm))
    (θ' := fun z => θ (π z) / m) (fun z _ => (one_div_mul_eq_div m (θ (π z))).le) continuousInProof_102
  have hHBSubmoduleIdentity : V.ContinuousOnClosedBallCondition κ := hSubmoduleIdentity_12 κ (hBSubmodule hκ)
  have hAlgebraMapMemV : V.ContinuousOnClosedBallCondition θ := hSubmoduleIdentity_12 θ (hBSubmodule hθ)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 _ (V.pull π) hWs,
    ((E.hMap_25 n X V hVs).1 κ hHBSubmoduleIdentity).1, ((E.hMap_25 n X V hVs).1 θ hAlgebraMapMemV).1,
    c.saturationInProof_3 n _ (V.pull π) _ hWs continuousInProof_102 hOneDivPosIdentity_4, mvPolynomialIdentity_503 l hAevalGtElim]
    with L hBoundaryEqCanonicalHeights subringMembership_2 hAlgebraMapEqBy_4 hFinrankIdentity_4 hlocMon toConeInProof
  obtain ⟨hPull_24, hHUV_10, -, -, -, hPull_20, -, -⟩ := hBoundaryEqCanonicalHeights
  obtain ⟨hCs, -, -, hSubringMembership_3, hSubringMembership_5, -, -, -⟩ := subringMembership_2
  have hC : (V.pull π).aevalNeIdeal L = (V.aevalNeIdeal L).pull π := rfl
  have hPull_3 : (V.aevalNeIdeal L).ChartMvPolynomialChartAtSourceData π e := ⟨fun x hx => hLinearMapEqBy.1 x hx.1, fun x hx => hLinearMapEqBy.2 x hx.1⟩
  obtain ⟨-, connectedComponentInInProof_2, -, -, -, hCover_8, -, -, -, -⟩ := l.cover 1 X _ (V.aevalNeIdeal L) π e hPull_24 hPull_3
  obtain ⟨-, -, -, -, hDegree_5⟩ := l.degree X (V.aevalNeIdeal L) hPull_24
  obtain ⟨-, hPosIdentity_7, hIsUnitEqBy_6, -, hDegreePull⟩ := l.degree _ ((V.pull π).aevalNeIdeal L) hCs
  obtain ⟨-, -, -, -, -, -, hDim_2, -, -⟩ := l.detIdentityZeroLeOne 1 _ ((V.pull π).aevalNeIdeal L) hCs
  set C := (V.pull π).aevalNeIdeal L
  have hEvalIdentity_17 : C.ContinuousOnClosedBallCondition (κ ∘ π) := by rw [hC]; exact hCover_8 κ (hPull_20 κ hHBSubmoduleIdentity)
  have hLamEqBy_4 : C.ContinuousOnClosedBallCondition (θ ∘ π) := by rw [hC]; exact hCover_8 θ (hPull_20 θ hAlgebraMapMemV)
  have hJC : C.LinearIndependentCondition fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := hSubringMembership_5 _ hPullIdentity_3
  have hLogIdentity_151 : C.IsCoveringMapOnCondition fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    hBHC l hCs (hBHC_2 l hCs (hBInProof_2 hSubringMembership_5 hPullEqBy_3)
      (subZero_2 l hCs hJC)) (subZero_2 l hCs (sumMembershipRange l hCs hDim_2 n))
  have hMulIdentity_152 : C.transcendentalEqFinrank (κ ∘ π) = e * V.sSupEvalIdentity κ := by
    rw [hC, (hDegree_5 κ (hPull_20 κ hHBSubmoduleIdentity)).2.2.2 _ π e hPull_3, hAlgebraMapEqBy_4]
  have hAevalIdentityIdentity_3 : C.transcendentalEqFinrank (θ ∘ π) = e * V.sSupEvalIdentity θ := by
    rw [hC, (hDegree_5 θ (hPull_20 θ hAlgebraMapMemV)).2.2.2 _ π e hPull_3, hFinrankIdentity_4]
  have hCardEqBy_39 : C.transcendentalEqFinrank (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    hIsUnitEqBy_6 (J ∘ π) (hSubringMembership_3 _ (hCover_10 J hPull_5)) fun z hz => hJ0Impl _ hz.1
  have hMulIdentity_80 : C.transcendentalEqFinrank C.α = e * V.asIdealEqP := by
    rw [hPosIdentity_7, hC, connectedComponentInInProof_2, hHUV_10]
    push_cast
    ring
  have hJt : C.ContinuousOnClosedBallCondition fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := hBSubmodule (subZero_2 l hCs hJC)
  have hαt : C.ContinuousOnClosedBallCondition ((n : ℝ) • C.α) :=
    hBSubmodule (subZero_2 l hCs (sumMembershipRange l hCs hDim_2 n))
  have hLogIdentity_156 : C.transcendentalEqFinrank (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.sSupEvalIdentity κ + e * n * V.asIdealEqP := by
    have h1 := ((hDegreePull _ (Submodule.sub_mem _ hEvalIdentity_17 hJt)).2.2.1 _ hJt).1
    have h2 := ((hDegreePull _ (Submodule.sub_mem _ hEvalIdentity_17 hJt)).2.2.1 _ hαt).1
    have h3 := (hDegreePull _ (hBSubmodule (subZero_2 l hCs hDim_2))).2.1 n
    rw [sub_add_cancel, hMulIdentity_152, hCardEqBy_39] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, hMulIdentity_80]
    linarith
  have lmulCharpoly_4 : ∀ σ a, C.PowerSeriesCoeffCondition σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) → LogCondition_2 σ (θ ∘ π) a →
      a = 0 ∨ a ≤ -m := by
    intro σ a hσ aevalInProof_87 hAdjoinRootIdentity
    have hLocEqU : (U.pull π).PowerSeriesCoeffCondition σ := by
      refine ⟨hσ.1.mono fun s hs => ⟨hs.1, hWU hs.2.1⟩, fun i => ?_⟩
      have hPull_11 : C.MvPolynomialEvalCondition_3 fun z => U.p (π z) i := hSubringMembership_3 _ (hPull_15 _ (hCover_23 _ (hUp i)))
      exact ((al 1 _ C hCs).1 σ hσ).1 _ hPull_11
    refine hj σ a hLocEqU ?_ hAdjoinRootIdentity
    by_contra hc
    rw [Filter.not_frequently] at hc
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        C.p (σ s) 0 ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0} := by
      filter_upwards [hc, hσ.1] with s hs hs'
      have hz := hs'.2
      have h0 := hQ (π (σ s)) hz.1 (not_not.1 hs)
      have hp : V.p (π (σ s)) = L.1 + C.p (σ s) 0 • L.2 := hz.2
      rw [hp] at h0
      exact h0
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        ∀ t ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}, C.p (σ s) 0 ≠ t :=
      (Filter.eventually_all_finite toConeInProof).2 fun t _ =>
        (aevalInProof_87 fun _ => t).mono fun s hs ht => hs (funext fun _ => ht)
    obtain ⟨s, hs1, hs2Impl⟩ := (h1.and h2).exists
    exact hs2Impl _ hs1 rfl
  have hENNRealGt_2 : C.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) x - (θ ∘ π) x / m))) < ⊤ := by
    convert hlocMon using 4 with z
    simp only [Function.comp_apply]
    ring_nf
  have hadj := uniformPointsSucc _ C _ (θ ∘ π) m hCs hLogIdentity_151 hLamEqBy_4 hm lmulCharpoly_4 hENNRealGt_2
  rw [hLogIdentity_156, hAevalIdentityIdentity_3] at hadj
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hkeyImpl : (e : ℝ) * (2 * V.sSupEvalIdentity θ / m) ≤ e * η := mul_le_mul_of_nonneg_left hLogEqBy_22 he
  have hsplit : 2 * (e * V.sSupEvalIdentity θ) / m = (e : ℝ) * (2 * V.sSupEvalIdentity θ / m) := by ring
  rw [hsplit] at hadj
  nlinarith

end Arithmetic.MilnorWood.Core
