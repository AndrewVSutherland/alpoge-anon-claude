import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.SumFinsuppEquivProdFinsuppApplyTheory

open scoped NNReal ENNReal Topology
open Filter UnlikelyIntersections.B

noncomputable section

theorem mvPowerSeriesIdentity_29 {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem analyticAtInProof_13 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (haddImpl : ∀ x y, L (x + y) = L x + L y) (hsmulImpl : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := haddImpl, map_smul' := hsmulImpl } : E →ₗ[ℂ] F)).analyticAt x

theorem tendstoGt_27 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (haddImpl : ∀ x y, L (x + y) = L x + L y) (hsmulImpl : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using hsmulImpl 0 0
  have := (analyticAtInProof_13 L haddImpl hsmulImpl 0).continuousAt.tendsto
  rwa [h0] at this

theorem valuePos_186 {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem topStrictBound_2 (sumFinsuppEquivProdFinsuppInProof_7 : MvPowerSeriesCondition_4) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ mvPowerSeries_15 σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, mvPowerSeriesCoeff_2 (fun _ => δ') (F i) < ⊤ := by
  simp only [mvPowerSeries_15, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := valuePos_186 (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' hLe_2 i => lt_of_le_of_lt
    (sumFinsuppEquivProdFinsuppInProof_7 σ _ _ (fun j => hLe_2.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem fMembership_61 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : mvPowerSeriesCoeff_2 (fun _ => δ) f < ⊤) : f ∈ mvPowerSeries_15 σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem hasSumEqMvPowerSeries (sumFinsuppEquivProdFinsuppInProof_5 : NormedCommRingNormedAlgebraCondition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ mvPowerSeries_11 ρ) (hg : g ∈ mvPowerSeries_11 ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • mvPowerSeries_8 y α) (ev f y) ∧
      ‖ev f y‖ ≤ (mvPowerSeriesCoeff_2 ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  sumFinsuppEquivProdFinsuppInProof_5 σ ℂ (by simp) ρ y hy f hf g hg

theorem addMembership_15 (extInProof_102 : MvPowerSeriesCondition_2) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ mvPowerSeries_11 ρ) (hg : g ∈ mvPowerSeries_11 ρ) : f + g ∈ mvPowerSeries_11 ρ :=
  lt_of_le_of_lt (extInProof_102 σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem smulIff (extInProof_102 : MvPowerSeriesCondition_2) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ mvPowerSeries_11 ρ) : c • f ∈ mvPowerSeries_11 ρ := by
  show mvPowerSeriesCoeff_2 ρ (c • f) < ⊤
  rw [(extInProof_102 σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem subEqAdd_8 {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem iffInterIdentityInterSelf (extInProof_102 : MvPowerSeriesCondition_2) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ mvPowerSeries_11 ρ) (hg : g ∈ mvPowerSeries_11 ρ) : f - g ∈ mvPowerSeries_11 ρ := by
  rw [subEqAdd_8]; exact addMembership_15 extInProof_102 hf (smulIff extInProof_102 _ hg)

theorem mulMembership_13 (sumFinsuppEquivProdFinsuppInProof_6 : MvPowerSeriesCondition_3) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ mvPowerSeries_11 ρ) (hg : g ∈ mvPowerSeries_11 ρ) : f * g ∈ mvPowerSeries_11 ρ :=
  lt_of_le_of_lt (sumFinsuppEquivProdFinsuppInProof_6 σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem sumMembership_59 (extInProof_102 : MvPowerSeriesCondition_2) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ mvPowerSeries_11 ρ) : ∑ i ∈ s, F i ∈ mvPowerSeries_11 ρ := by
  refine Finset.sum_induction F (fun g => g ∈ mvPowerSeries_11 ρ) (fun a b ha hb => addMembership_15 extInProof_102 ha hb) ?_ h
  show mvPowerSeriesCoeff_2 ρ 0 < ⊤
  rw [valueEqZero_229]; exact ENNReal.zero_lt_top

theorem subIdentity_218 (extInProof_102 : MvPowerSeriesCondition_2) (sumFinsuppEquivProdFinsuppInProof_5 : NormedCommRingNormedAlgebraCondition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ mvPowerSeries_11 ρ) (hg : g ∈ mvPowerSeries_11 ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [subEqAdd_8, (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hy hf (smulIff extInProof_102 (-1) hg)).2.2.1, (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem sumIdentity_693 (extInProof_102 : MvPowerSeriesCondition_2) (sumFinsuppEquivProdFinsuppInProof_5 : NormedCommRingNormedAlgebraCondition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ mvPowerSeries_11 ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev mvPowerSeriesCoeff; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hy (h a (Finset.mem_insert_self a s))
        (sumMembership_59 extInProof_102 s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem unfoldPushEq {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    mvPowerSeries_8 (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold mvPowerSeries_8
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem mvPowerSeriesIdentity_43 {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev mvPowerSeriesCoeff
  rw [tsum_eq_single 0]
  · simp [unfoldPushEq]
  · intro b hb; simp [unfoldPushEq, hb]

theorem depEqSupport {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = mvPowerSeries_8 y α := by
  classical
  unfold ev mvPowerSeriesCoeff
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem mvPowerSeriesIdentity_50 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    mvPowerSeriesCoeff_2 ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold mvPowerSeriesCoeff_2
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem analyticAtGtEval (sumFinsuppEquivProdFinsuppInProof_4 : AnalyticAtCondition_6) {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ mvPowerSeries_15 σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (sumFinsuppEquivProdFinsuppInProof_4 σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem arithmeticBound_2 {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem normLeA_2 {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem valueNeZero_197 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem topDistinct_2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem aLtTop {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem submatrixMatrix (subfieldInvFun : ContDiffAtSubmatrixCondition) : UnlikelyIntersections.F.AnalyticAtMatrixCondition := by
  intro M r h hh hminImpl hrk
  have hjacImpl : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (arithmeticEqMvPolynomial h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [arithmeticEqMvPolynomial, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := subfieldInvFun (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ hdetImpl => by
      rw [hjacImpl] at hdetImpl
      filter_upwards [hminImpl k e₁ e₂ hdetImpl] with x hx
      rw [hjacImpl]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (arithmeticEqMvPolynomial h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank arithmeticEqMvPolynomial
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def inlInr_116 {Λ ArithmeticSubmoduleMatrixCarrier I : Type} (v : Λ ⊕ (ArithmeticSubmoduleMatrixCarrier ⊕ I) → ℂ) : (Λ → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def elimInProof_126 {Λ ArithmeticSubmoduleMatrixCarrier I : Type} (w : (Λ → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) × (I → ℂ)) : Λ ⊕ (ArithmeticSubmoduleMatrixCarrier ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem tendstoElim {Λ ArithmeticSubmoduleMatrixCarrier I : Type} [Fintype Λ] [Fintype ArithmeticSubmoduleMatrixCarrier] [Fintype I] :
    Tendsto (elimInProof_126 (Λ := Λ) (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) (I := I)) (𝓝 0) (𝓝 0) :=
  tendstoGt_27 _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def finsuppEquivFunOnFinite_22 {ArithmeticSubmoduleMatrixCarrier I : Type} [Fintype ArithmeticSubmoduleMatrixCarrier] [Fintype I] {n : ℕ} (α : I → Fin n) : ArithmeticSubmoduleMatrixCarrier ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem elimIdentity_97 {ArithmeticSubmoduleMatrixCarrier I : Type} [Fintype ArithmeticSubmoduleMatrixCarrier] [Fintype I] {n : ℕ} (α : I → Fin n) (k : ArithmeticSubmoduleMatrixCarrier ⊕ I) :
    finsuppEquivFunOnFinite_22 α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def matrixInProof_34 (ArithmeticSubmoduleMatrixCarrier I : Type) [Fintype I] : Finset (ArithmeticSubmoduleMatrixCarrier ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem sumLtProd (ArithmeticSubmoduleMatrixCarrier I : Type) [Fintype ArithmeticSubmoduleMatrixCarrier] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (ArithmeticSubmoduleMatrixCarrier ⊕ I) ℂ) (ν : ArithmeticSubmoduleMatrixCarrier → ℂ) (t : I → ℂ) :
    ev (mvPowerSeries_5 (matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (finsuppEquivFunOnFinite_22 α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have hembImpl : Function.Injective (finsuppEquivFunOnFinite_22 (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [elimIdentity_97, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : ArithmeticSubmoduleMatrixCarrier ⊕ I →₀ ℕ, ∑ k ∈ matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [matrixInProof_34, Finset.sum_map]
  unfold ev mvPowerSeriesCoeff
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image finsuppEquivFunOnFinite_22)]
  · rw [Finset.sum_image (fun a _ b _ h => hembImpl h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have hcondImpl : (∑ k ∈ matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I, (finsuppEquivFunOnFinite_22 α) k) < n ∧ ∀ k, k ∉ matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I → (finsuppEquivFunOnFinite_22 α) k = 0 := by
        refine ⟨by rw [hS]; simpa [elimIdentity_97] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [matrixInProof_34]) hk
      simp only [mvPowerSeriesIdentity_29, mvPowerSeries_5]
      rw [if_pos hcondImpl]
      simp [mvPowerSeries_8, Fintype.prod_sum_type, elimIdentity_97, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [mvPowerSeriesIdentity_29, mvPowerSeries_5]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [matrixInProof_34])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [elimIdentity_97]; exact (hc.2 (Sum.inl j) (by simp [matrixInProof_34])).symm
        · rfl
    · simp

theorem unfoldENNRealLe {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : mvPowerSeriesCoeff_2 ρ (mvPowerSeries_5 S n f) ≤ mvPowerSeriesCoeff_2 ρ f := by
  unfold mvPowerSeriesCoeff_2
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [mvPowerSeriesIdentity_29, mvPowerSeries_5]
  split_ifs <;> simp

def mvPowerSeries_34 {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem analyticAtInlInr (extInProof_102 : MvPowerSeriesCondition_2) (sumFinsuppEquivProdFinsuppInProof_7 : MvPowerSeriesCondition_4) (sumFinsuppEquivProdFinsuppInProof_5 : NormedCommRingNormedAlgebraCondition) (sumFinsuppEquivProdFinsuppInProof_4 : AnalyticAtCondition_6) (extInProof_97 : MvPowerSeriesToRealCondition) (extInProof_101 : MvPowerSeriesElimCondition)
    (sumFinsuppEquivProdFinsuppInProof_10 : MvPowerSeriesElimCondition_2) : UnlikelyIntersections.F.AnalyticAtCondition_9 := by
  intro Λ ArithmeticSubmoduleMatrixCarrier I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (inlInr_116 v)) 0 :=
    AnalyticAt.comp (g := φ) (f := inlInr_116) (x := 0) hφ
      (analyticAtInProof_13 (inlInr_116 (Λ := Λ) (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, hfsImpl, hfe⟩ := (sumFinsuppEquivProdFinsuppInProof_4 _ _).mp hφ'
  obtain ⟨ρ₀, hOneBound_25, hSumFinsuppEquivProdFinsupp_3⟩ := topStrictBound_2 sumFinsuppEquivProdFinsuppInProof_7 (fun _ : Unit => fs) (fun _ => hfsImpl)
  have hW : mvPowerSeriesCoeff_2 (fun _ => ρ₀) fs < ⊤ := hSumFinsuppEquivProdFinsupp_3 ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : ArithmeticSubmoduleMatrixCarrier ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : mvPowerSeriesCoeff_2 (fun _ => ρ₀) fs =
      ∑' β : ArithmeticSubmoduleMatrixCarrier ⊕ I →₀ ℕ, mvPowerSeriesCoeff_2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := extInProof_101 Λ (ArithmeticSubmoduleMatrixCarrier ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have hslImpl : ∀ β : ArithmeticSubmoduleMatrixCarrier ⊕ I →₀ ℕ, mvPowerSeriesCoeff_2 (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : mvPowerSeriesCoeff_2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ mvPowerSeriesCoeff_2 (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => mvPowerSeriesCoeff_2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact aLtTop (lt_of_le_of_lt h1 hW) (valueNeZero_197 hOneBound_25 β)
  set W₀ : ℝ := (mvPowerSeriesCoeff_2 (fun _ => ρ₀) fs).toReal with monicInProof_36
  set Cc : ℝ := ∑ α : I → Fin n', (mvPowerSeriesCoeff_2 (fun _ : Λ => ρ₀) (slice fs (finsuppEquivFunOnFinite_22 (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) α))).toReal
    with hCc
  have hSumNonnegIdentity_4 : 0 ≤ Cc := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hPolynomialGtAlgebraMap : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨Cc + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (finsuppEquivFunOnFinite_22 (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) α)),
    fun α => analyticAtGtEval sumFinsuppEquivProdFinsuppInProof_4 (fMembership_61 hOneBound_25 (hslImpl _)), ?_⟩
  have logHeightLeFinrank : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) × (I → ℂ)), φ w = ev fs (elimInProof_126 w) :=
    tendstoElim.eventually hfe
  filter_upwards [logHeightLeFinrank, arithmeticBound_2 (E := (Λ → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast hOneBound_25)] with w hw hsmImpl
  rcases w with ⟨lam, ν, t⟩
  have hLamEqLtOfLeOfLt : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) hsmImpl
  have hNormEqLtOfLeOfLt_4 : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) hsmImpl
  have hNormEqLtOfLeOfLt : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) hsmImpl
  have hlam : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans hLamEqLtOfLeOfLt.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans hNormEqLtOfLeOfLt_4.le
    · exact (norm_le_pi_norm t i).trans hNormEqLtOfLeOfLt.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (finsuppEquivFunOnFinite_22 (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) α)) lam‖ ≤ Cc := by
    intro α
    refine ((hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 (ρ := fun _ => ρ₀) hlam (hslImpl (finsuppEquivFunOnFinite_22 α)) (hslImpl (finsuppEquivFunOnFinite_22 α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (mvPowerSeriesCoeff_2 (fun _ : Λ => ρ₀) (slice fs (finsuppEquivFunOnFinite_22 (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (ArithmeticSubmoduleMatrixCarrier ⊕ I) ℂ := mvPowerSeries_34 fs lam with hg
  have hgleImpl : mvPowerSeriesCoeff_2 (fun _ => ρ₀) g ≤ mvPowerSeriesCoeff_2 (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold mvPowerSeriesCoeff_2
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact normLeA_2 (hslImpl β).ne
      (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 (ρ := fun _ => ρ₀) hlam (hslImpl β) (hslImpl β)).2.1
  have hSupportEqBy_3 : mvPowerSeriesCoeff_2 (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt hgleImpl hW
  have hUnivIdentity_5 : mvPowerSeriesCoeff_2 (Sum.elim (fun _ : Λ => ρ₀) (fun _ : ArithmeticSubmoduleMatrixCarrier ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have hElimIdentity_17 : ev g (Sum.elim ν t) = ev fs (elimInProof_126 (lam, ν, t)) :=
    (sumFinsuppEquivProdFinsuppInProof_10.1 Λ (ArithmeticSubmoduleMatrixCarrier ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs hUnivIdentity_5 lam (Sum.elim ν t) hlam hx).tsum_eq
  have hlowImpl : mvPowerSeries_5 (matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I) n' g ∈ mvPowerSeries_11 (fun _ => ρ₀) :=
    lt_of_le_of_lt (unfoldENNRealLe _ _ _ _) hSupportEqBy_3
  have hsub := subIdentity_218 extInProof_102 sumFinsuppEquivProdFinsuppInProof_5 hx (show g ∈ mvPowerSeries_11 (fun _ => ρ₀) from hSupportEqBy_3) hlowImpl
  have hlpImpl := sumLtProd ArithmeticSubmoduleMatrixCarrier I n' g ν t
  have hB := extInProof_97 (ArithmeticSubmoduleMatrixCarrier ⊕ I) (matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) hOneBound_25
    (by exact_mod_cast hNormEqLtOfLeOfLt.le) (by exact_mod_cast hNormEqLtOfLeOfLt_4.le) hSupportEqBy_3
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [matrixInProof_34])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [matrixInProof_34]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (finsuppEquivFunOnFinite_22 (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - mvPowerSeries_5 (matrixInProof_34 ArithmeticSubmoduleMatrixCarrier I) n' g) (Sum.elim ν t) := by
    rw [hsub, hlpImpl, hElimIdentity_17, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have hTotalDegreeLeG : (mvPowerSeriesCoeff_2 (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne hgleImpl
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have hr2Impl : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right hTotalDegreeLeG hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg hPolynomialGtAlgebraMap (mul_nonneg (pow_nonneg hq n') hr2Impl),
    mul_nonneg hPolynomialGtAlgebraMap (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg hSumNonnegIdentity_4 (add_nonneg (pow_nonneg hr1 n') hr2Impl),
    mul_nonneg hPolynomialGtAlgebraMap (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg hPolynomialGtAlgebraMap (mul_nonneg hq hr2Impl)]

def elimInProof_141 {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def finsuppSingle_51 {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def mvPowerSeries_42 {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (finsuppSingle_51 k)

theorem injectiveFinsuppSingle_2 {Y : Type} : Function.Injective (finsuppSingle_51 (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [finsuppSingle_51] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem elimInProof_137 {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    mvPowerSeries_8 (elimInProof_141 (Y := Y) u) (finsuppSingle_51 k) = u ^ (k ()) := by
  simp [mvPowerSeries_8, Fintype.prod_option, elimInProof_141, finsuppSingle_51, Finsupp.single_apply]

theorem powIdentity_1156 (v : Unit → ℂ) (k : Unit →₀ ℕ) : mvPowerSeries_8 v k = v () ^ (k ()) := by
  simp [mvPowerSeries_8]

theorem subringMembership_35 {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (elimInProof_141 u) = ev (mvPowerSeries_42 P) (fun _ => u) := by
  unfold ev mvPowerSeriesCoeff
  rw [← (injectiveFinsuppSingle_2 (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • mvPowerSeries_8 (elimInProof_141 u) α)]
  · refine tsum_congr fun k => ?_
    simp only [mvPowerSeriesIdentity_29, mvPowerSeries_42, elimInProof_137, powIdentity_1156]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : mvPowerSeries_8 (elimInProof_141 u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold mvPowerSeries_8
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [elimInProof_141, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [finsuppSingle_51]
    · simp [finsuppSingle_51, hz y]

theorem finsuppSingleIdentity_9 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (finsuppSingle_51 k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, finsuppSingle_51, Finsupp.single_apply]

theorem unfoldENNRealLe_2 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    mvPowerSeriesCoeff_2 (fun _ => ρ) (mvPowerSeries_42 P) ≤ mvPowerSeriesCoeff_2 (fun _ => ρ) P := by
  unfold mvPowerSeriesCoeff_2
  have := ENNReal.tsum_comp_le_tsum_of_injective (injectiveFinsuppSingle_2 (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [finsuppSingleIdentity_9] at this
  exact this

theorem mvPowerSeriesNeZero_5 (sumFinsuppEquivProdFinsuppInProof_6 : MvPowerSeriesCondition_3) (sumFinsuppEquivProdFinsuppInProof_7 : MvPowerSeriesCondition_4) (sumFinsuppEquivProdFinsuppInProof_5 : NormedCommRingNormedAlgebraCondition) (sumFinsuppEquivProdFinsuppInProof_4 : AnalyticAtCondition_6) (sumFinsuppEquivProdFinsuppInProof_8 : MvPowerSeriesCondition_6)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ mvPowerSeries_15 (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (hordImpl : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have hlinImpl : Tendsto (elimInProof_141 (Y := Y)) (𝓝 0) (𝓝 0) :=
    tendstoGt_27 _ (fun x y => by funext o; rcases o with _ | y <;> simp [elimInProof_141])
      (fun c x => by funext o; rcases o with _ | y <;> simp [elimInProof_141])
  have hAsIdealIff : AnalyticAt ℂ (fun u : ℂ => P (elimInProof_141 u)) 0 :=
    AnalyticAt.comp (g := P) (f := elimInProof_141) (x := 0)
      (by have h0 : elimInProof_141 (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (analyticAtInProof_13 _ (fun x y => by funext o; rcases o with _ | y <;> simp [elimInProof_141])
        (fun c x => by funext o; rcases o with _ | y <;> simp [elimInProof_141]) 0)
  obtain ⟨g, hg, hg0, hgeImpl⟩ := (hAsIdealIff.analyticOrderAt_eq_natCast).mp hordImpl
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    tendstoGt_27 _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (analyticAtInProof_13 _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, hSumFinsuppEquivProdFinsupp_8⟩ := (sumFinsuppEquivProdFinsuppInProof_4 Unit _).mp hG
  obtain ⟨ρ₁, hSizeLePow, hSumFinsuppEquivProdFinsupp_2⟩ := topStrictBound_2 sumFinsuppEquivProdFinsuppInProof_7 (fun _ : Unit => gt) (fun _ => hgt)
  have hLeRflIdentity_52 : gt ∈ mvPowerSeries_11 (fun _ : Unit => ρ₁) := hSumFinsuppEquivProdFinsupp_2 ρ₁ le_rfl ()
  set mvPowerSeriesMonomial_2 : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with hXIdentity_7
  have hXB : mvPowerSeriesMonomial_2 ∈ mvPowerSeries_11 (fun _ : Unit => ρ₁) := by
    show mvPowerSeriesCoeff_2 _ mvPowerSeriesMonomial_2 < ⊤
    rw [hXIdentity_7, mvPowerSeriesIdentity_50]; exact lt_top_iff_ne_top.mpr (topDistinct_2 _ _)
  have hProdMembership_2 := mulMembership_13 sumFinsuppEquivProdFinsuppInProof_6 hXB hLeRflIdentity_52
  have hq : mvPowerSeries_42 Ps ∈ mvPowerSeries_15 Unit := by
    obtain ⟨ρ₂, hSizeLePow_2, hSumFinsuppEquivProdFinsupp_4⟩ := topStrictBound_2 sumFinsuppEquivProdFinsuppInProof_7 (fun _ : Unit => Ps) (fun _ => hPs)
    exact fMembership_61 hSizeLePow_2 (lt_of_le_of_lt (unfoldENNRealLe_2 ρ₂ Ps) (hSumFinsuppEquivProdFinsupp_4 ρ₂ le_rfl ()))
  have heq : mvPowerSeries_42 Ps = mvPowerSeriesMonomial_2 * gt := by
    refine sumFinsuppEquivProdFinsuppInProof_8 _ hq _ (fMembership_61 hSizeLePow hProdMembership_2) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (elimInProof_141 (v ())) = ev Ps (elimInProof_141 (v ())) :=
      (hlinImpl.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (elimInProof_141 (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually hgeImpl
    filter_upwards [h1, h2, hSumFinsuppEquivProdFinsupp_8, arithmeticBound_2 (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast hSizeLePow)]
      with v hv1 hv2Impl hOneIdentity_14 hPowEqAlgebraMap
    have hvv : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans hPowEqAlgebraMap.le
    rw [(hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hy hXB hLeRflIdentity_52).2.2.2.1, hXIdentity_7, depEqSupport, powIdentity_1156, ← hvv, ← subringMembership_35, ← hv1, hv2Impl]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [hvv, ← hOneIdentity_14]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (mvPowerSeriesMonomial_2 * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (finsuppSingle_51 (Finsupp.single () k))
    simp [finsuppSingle_51]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, hXIdentity_7, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, hXIdentity_7, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← mvPowerSeriesIdentity_43, ← hSumFinsuppEquivProdFinsupp_8.self_of_nhds]
    exact hg0

def finsuppEquivFunOnFinite_19 {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem elimIdentity_96 {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    finsuppEquivFunOnFinite_19 γ i o = o.elim i fun y => γ y := rfl

def mvPowerSeries_43 {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (finsuppEquivFunOnFinite_19 γ i)

theorem injectiveGt_31 {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => finsuppEquivFunOnFinite_19 γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [elimIdentity_96] using DFunLike.congr_fun h (some y)

theorem powIdentity_1190 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (finsuppEquivFunOnFinite_19 γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, elimIdentity_96]

theorem powIdentity_720 {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    mvPowerSeries_8 w (finsuppEquivFunOnFinite_19 γ i) = w none ^ i * mvPowerSeries_8 (fun y => w (some y)) γ := by
  simp [mvPowerSeries_8, Fintype.prod_option, elimIdentity_96]

theorem unfoldENNRealMem {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ mvPowerSeries_11 (fun _ => ρ)) (i : ℕ) : mvPowerSeries_43 R i ∈ mvPowerSeries_11 (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * mvPowerSeriesCoeff_2 (fun _ => ρ) (mvPowerSeries_43 R i) ≤ mvPowerSeriesCoeff_2 (fun _ => ρ) R := by
    unfold mvPowerSeriesCoeff_2
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (injectiveGt_31 (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [powIdentity_1190] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [mvPowerSeriesIdentity_29, mvPowerSeries_43]; ring
  have h2 : mvPowerSeriesCoeff_2 (fun _ => ρ) (mvPowerSeries_43 R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact aLtTop h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem sumIdentity_571 {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (mvPowerSeries_43 R i) • mvPowerSeries_8 (fun y => w (some y)) γ)
      (ev (mvPowerSeries_43 R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (mvPowerSeries_43 R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • mvPowerSeries_8 w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (mvPowerSeries_43 R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (injectiveGt_31 (Y := Y) i).hasSum_iff]
    · have hfunImpl : (F i ∘ fun γ => finsuppEquivFunOnFinite_19 γ i) = fun γ =>
          (MvPowerSeries.coeff γ (mvPowerSeries_43 R i) • mvPowerSeries_8 (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, elimIdentity_96, Option.elim_none, if_true, mvPowerSeriesIdentity_29, mvPowerSeries_43,
          powIdentity_720, smul_eq_mul]
        ring
      rw [hfunImpl]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [elimIdentity_96, h]⟩ hα
      · rfl
  have hallImpl := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev mvPowerSeriesCoeff at *
  rw [← hallImpl.tsum_eq]
  refine tsum_congr fun α => ?_
  by_cases hα : α none < μ
  · rw [Finset.sum_eq_single ⟨α none, hα⟩]
    · simp [F]
    · intro j _ hj
      simp only [F]
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hR α (not_lt.mp hα), zero_smul]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp only [F]
    rw [if_neg]
    intro h; exact hα (h ▸ j.isLt)

theorem sumFinsuppEquivProdFinsuppInProof (extInProof_102 : MvPowerSeriesCondition_2) (sumFinsuppEquivProdFinsuppInProof_6 : MvPowerSeriesCondition_3) (sumFinsuppEquivProdFinsuppInProof_7 : MvPowerSeriesCondition_4) (sumFinsuppEquivProdFinsuppInProof_5 : NormedCommRingNormedAlgebraCondition) (sumFinsuppEquivProdFinsuppInProof_4 : AnalyticAtCondition_6) (sumFinsuppEquivProdFinsuppInProof_8 : MvPowerSeriesCondition_6)
    (sumFinsuppEquivProdFinsuppInProof_9 : MvPowerSeriesCoeffCondition_2) : UnlikelyIntersections.F.AnalyticAtAnalyticOrderAtCondition := by
  intro Y _ P μ hP hordImpl f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (sumFinsuppEquivProdFinsuppInProof_4 _ P).mp hP
  obtain ⟨fs, hfsImpl, hfe⟩ := (sumFinsuppEquivProdFinsuppInProof_4 _ f).mp hf
  obtain ⟨hk, hμ⟩ := mvPowerSeriesNeZero_5 sumFinsuppEquivProdFinsuppInProof_6 sumFinsuppEquivProdFinsuppInProof_7 sumFinsuppEquivProdFinsuppInProof_5 sumFinsuppEquivProdFinsuppInProof_4 sumFinsuppEquivProdFinsuppInProof_8 P μ Ps hPs hPe hP hordImpl
  obtain ⟨h, hh, hR⟩ := sumFinsuppEquivProdFinsuppInProof_9 Y Ps μ hPs hk hμ fs hfsImpl
  obtain ⟨ρ, hρ, hSumFinsuppEquivProdFinsupp_3⟩ := topStrictBound_2 sumFinsuppEquivProdFinsuppInProof_7 ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have logHeightInProof_8 : Ps ∈ mvPowerSeries_11 (fun _ => ρ) := by show mvPowerSeriesCoeff_2 _ _ < ⊤; simpa using hSumFinsuppEquivProdFinsupp_3 ρ le_rfl 0
  have hfB : fs ∈ mvPowerSeries_11 (fun _ => ρ) := by show mvPowerSeriesCoeff_2 _ _ < ⊤; simpa using hSumFinsuppEquivProdFinsupp_3 ρ le_rfl 1
  have hCardEqBy_2 : h ∈ mvPowerSeries_11 (fun _ => ρ) := by show mvPowerSeriesCoeff_2 _ _ < ⊤; simpa using hSumFinsuppEquivProdFinsupp_3 ρ le_rfl 2
  set R := fs - h * Ps with hSubmoduleConditionEqMaxSubmodule
  have hRenameIdentity_2 : h * Ps ∈ mvPowerSeries_11 (fun _ => ρ) := mulMembership_13 sumFinsuppEquivProdFinsuppInProof_6 hCardEqBy_2 logHeightInProof_8
  have hAlgebraMapMemO : R ∈ mvPowerSeries_11 (fun _ => ρ) := iffInterIdentityInterSelf extInProof_102 hfB hRenameIdentity_2
  refine ⟨ev h, fun i => ev (mvPowerSeries_43 R i), analyticAtGtEval sumFinsuppEquivProdFinsuppInProof_4 hh,
    fun i => analyticAtGtEval sumFinsuppEquivProdFinsuppInProof_4 (fMembership_61 hρ (unfoldENNRealMem hρ R hAlgebraMapMemO i)), ?_⟩
  filter_upwards [hPe, hfe, arithmeticBound_2 (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 hw2Impl hPowIdentity_11
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans hPowIdentity_11.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have hdec := sumIdentity_571 μ R hR w
    (fun i => (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hy' (unfoldENNRealMem hρ R hAlgebraMapMemO i) (unfoldENNRealMem hρ R hAlgebraMapMemO i)).1)
  have hFsEqSubAddCancel : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [hw2Impl, hFsEqSubAddCancel, (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hy hAlgebraMapMemO hRenameIdentity_2).2.2.1, (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hy hCardEqBy_2 logHeightInProof_8).2.2.2.1, hdec, hw1]
  ring

theorem analyticAtGt_57 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (haddImpl : ∀ x y, L (x + y) = L x + L y) (hsmulImpl : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using hsmulImpl 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (analyticAtInProof_13 L haddImpl hsmulImpl 0)

theorem sliceLtTop (extInProof_101 : MvPowerSeriesElimCondition) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : mvPowerSeriesCoeff_2 (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    mvPowerSeriesCoeff_2 (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := extInProof_101 Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : mvPowerSeriesCoeff_2 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ mvPowerSeriesCoeff_2 (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => mvPowerSeriesCoeff_2 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact aLtTop (lt_of_le_of_lt h1 hf) (valueNeZero_197 hδ β)

theorem inlIdentity_53 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    finsuppSumFinsuppEquivProdFinsupp γ β (Sum.inl a) = γ a := by
  simp [finsuppSumFinsuppEquivProdFinsupp, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem inrIdentity_42 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    finsuppSumFinsuppEquivProdFinsupp γ β (Sum.inr x) = β x := by
  simp [finsuppSumFinsuppEquivProdFinsupp, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem finsuppEqInl_4 {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem finsuppEqInr {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem inrIdentity_71 {Y R ArithmeticSubmoduleMatrixCarrier : Type} (γ : Y ⊕ (R ⊕ ArithmeticSubmoduleMatrixCarrier) →₀ ℕ) (j : ArithmeticSubmoduleMatrixCarrier) :
    finsuppSumFinsuppEquivProdFinsupp_2 γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [finsuppSumFinsuppEquivProdFinsupp_2, finsuppEqInr]

open Classical in
theorem sliceInProof_15 {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (mvPowerSeries_18 (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, mvPowerSeries_18, finsuppSumFinsuppEquivProdFinsupp, mvPowerSeriesIdentity_29, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem elimTsumEqSingleGt (extInProof_101 : MvPowerSeriesElimCondition) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : mvPowerSeriesCoeff_2 (fun _ => δ) (mvPowerSeries_18 (X := X) a) = mvPowerSeriesCoeff_2 (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := extInProof_101 Λ X (fun _ => δ) (fun _ => δ) (mvPowerSeries_18 (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [sliceInProof_15, wt]
  · intro b hb; simp [sliceInProof_15, hb, valueEqZero_229]

theorem monoIdentity_12 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : UnlikelyIntersections.F.mono v α = mvPowerSeries_8 v α := by
  unfold UnlikelyIntersections.F.mono mvPowerSeries_8
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem elimEqMono {I ArithmeticSubmoduleMatrixCarrier : Type} [Fintype I] [Fintype ArithmeticSubmoduleMatrixCarrier] (t : I → ℂ) (ν : ArithmeticSubmoduleMatrixCarrier → ℂ)
    (β : I ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ) :
    mvPowerSeries_8 (Sum.elim t ν) β = UnlikelyIntersections.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      UnlikelyIntersections.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [monoIdentity_12, monoIdentity_12]
  simp only [mvPowerSeries_8, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, finsuppEqInl_4, finsuppEqInr]

theorem elimUnfold {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (mvPowerSeries_16 (Λ := Λ) β) (Sum.elim l x) = mvPowerSeries_8 x β := by
  unfold mvPowerSeries_16
  rw [depEqSupport]
  simp [mvPowerSeries_8, Fintype.prod_sum_type, inlIdentity_53, inrIdentity_42]

theorem unfoldLtTopIffNeTopGt {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    mvPowerSeriesCoeff_2 (fun _ => δ) (mvPowerSeries_16 (Λ := Λ) β) < ⊤ := by
  unfold mvPowerSeries_16
  rw [mvPowerSeriesIdentity_50]; exact lt_top_iff_ne_top.mpr (topDistinct_2 _ _)

theorem finsuppIdentity_127 {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem finsuppIdentity_129 {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem unfoldFinsuppGt {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : mvPowerSeriesCoeff_2 (fun _ => δ) (mvPowerSeries_23 e f) = mvPowerSeriesCoeff_2 (fun _ => δ) f := by
  unfold mvPowerSeriesCoeff_2
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, finsuppIdentity_129]
  simp only [mvPowerSeriesIdentity_29, mvPowerSeries_23, finsuppIdentity_127]

def toFunElim_15 (Λ I R ArithmeticSubmoduleMatrixCarrier : Type) : (Λ ⊕ I) ⊕ (R ⊕ ArithmeticSubmoduleMatrixCarrier) ≃ (Λ ⊕ R) ⊕ (I ⊕ ArithmeticSubmoduleMatrixCarrier) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def isTranscendenceBasisEqTrdeg {Λ R I ArithmeticSubmoduleMatrixCarrier : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ ArithmeticSubmoduleMatrixCarrier) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def inlInr_133 {Λ I ArithmeticSubmoduleMatrixCarrier : Type} (v : (Λ ⊕ I) ⊕ ArithmeticSubmoduleMatrixCarrier → ℂ) : (Λ → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def coefficientNormImpl {Λ R I ArithmeticSubmoduleMatrixCarrier : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ)) : (Λ ⊕ I) ⊕ ArithmeticSubmoduleMatrixCarrier → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem analyticAtInlInr_2 (extInProof_102 : MvPowerSeriesCondition_2) (sumFinsuppEquivProdFinsuppInProof_6 : MvPowerSeriesCondition_3) (sumFinsuppEquivProdFinsuppInProof_7 : MvPowerSeriesCondition_4) (sumFinsuppEquivProdFinsuppInProof_5 : NormedCommRingNormedAlgebraCondition) (sumFinsuppEquivProdFinsuppInProof_4 : AnalyticAtCondition_6) (extInProof_101 : MvPowerSeriesElimCondition)
    (sumFinsuppEquivProdFinsuppInProof_10 : MvPowerSeriesElimCondition_2) (sumFinsuppEquivProdFinsuppInProof_2 : MvPowerSeriesSliceCondition) (sumFinsuppEquivProdFinsuppInProof_3 : IsStrictTotalOrderCondition) : UnlikelyIntersections.F.IsStrictTotalOrderCondition_2 := by
  intro Λ I ArithmeticSubmoduleMatrixCarrier _ _ _ ℓ lt hlt haddImpl h0 κ
  classical
  obtain ⟨r, β, β', hββ', hSumFinsuppEquivProdFinsupp_7⟩ := sumFinsuppEquivProdFinsuppInProof_3 (Λ ⊕ I) ArithmeticSubmoduleMatrixCarrier ℓ lt hlt haddImpl h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have latticeInProof_18 : AnalyticAt ℂ (fun v => Φ (inlInr_133 v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := inlInr_133) (x := 0) hΦ
      (analyticAtInProof_13 (inlInr_133 (Λ := Λ) (I := I) (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨hSumFinsuppEquivProdFinsupp_6, hΦs, hEuclideanDomainIdentity⟩ := (sumFinsuppEquivProdFinsuppInProof_4 _ _).mp latticeInProof_18
  obtain ⟨mvPowerSeries_55, hHeval_2, hHeval_5, realInProof_177, hHeval_3, hHeval_4, derivativeEqSubmodule, heval⟩ := hSumFinsuppEquivProdFinsupp_7 hSumFinsuppEquivProdFinsupp_6 hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ ArithmeticSubmoduleMatrixCarrier)) ℂ := mvPowerSeries_23 (toFunElim_15 Λ I (Fin r) ArithmeticSubmoduleMatrixCarrier) mvPowerSeries_55 with hΨ
  have hByIdentity_597 : Ψ ∈ mvPowerSeries_15 _ := by
    obtain ⟨δ, hδ, hSumFinsuppEquivProdFinsupp_5⟩ := topStrictBound_2 sumFinsuppEquivProdFinsuppInProof_7 (fun _ : Unit => mvPowerSeries_55) (fun _ => hHeval_2)
    exact fMembership_61 hδ (by rw [hΨ, unfoldFinsuppGt]; exact hSumFinsuppEquivProdFinsupp_5 δ le_rfl ())
  obtain ⟨A, U, hA, hU, hdec⟩ := sumFinsuppEquivProdFinsuppInProof_2 (Λ ⊕ Fin r) (I ⊕ ArithmeticSubmoduleMatrixCarrier) Ψ hByIdentity_597
  obtain ⟨δ, hδ, hSumFinsuppEquivProdFinsupp_5⟩ := topStrictBound_2 sumFinsuppEquivProdFinsuppInProof_7
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact hByIdentity_597
      · exact (hU b.1 b.2).1)
  have hLeRflIdentity_14 : Ψ ∈ mvPowerSeries_11 (fun _ => δ) := hSumFinsuppEquivProdFinsupp_5 δ le_rfl none
  have hPolynomialIdentity_2 : ∀ b ∈ A, U b ∈ mvPowerSeries_11 (fun _ => δ) := fun b hb => hSumFinsuppEquivProdFinsupp_5 δ le_rfl (some ⟨b, hb⟩)
  have hSliceIdentity_3 : ∀ b, slice Ψ b ∈ mvPowerSeries_11 (fun _ => δ) := fun b => sliceLtTop extInProof_101 hδ Ψ hLeRflIdentity_14 b
  have hSliceIdentity_4 : ∀ b, mvPowerSeries_18 (X := I ⊕ ArithmeticSubmoduleMatrixCarrier) (slice Ψ b) ∈ mvPowerSeries_11 (fun _ => δ) := fun b => by
    show mvPowerSeriesCoeff_2 _ _ < ⊤; rw [elimTsumEqSingleGt extInProof_101]; exact hSliceIdentity_3 b
  have hSumFinsuppEquivProdFinsupp : ∀ b : I ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ, mvPowerSeries_16 (Λ := Λ ⊕ Fin r) b ∈ mvPowerSeries_11 (fun _ => δ) :=
    fun b => unfoldLtTopIffNeTopGt δ b
  have hSliceIdentity : ∀ b ∈ A, mvPowerSeries_18 (X := I ⊕ ArithmeticSubmoduleMatrixCarrier) (slice Ψ b) * mvPowerSeries_16 b * U b ∈ mvPowerSeries_11 (fun _ => δ) :=
    fun b hb => mulMembership_13 sumFinsuppEquivProdFinsuppInProof_6 (mulMembership_13 sumFinsuppEquivProdFinsuppInProof_6 (hSliceIdentity_4 b) (hSumFinsuppEquivProdFinsupp b)) (hPolynomialIdentity_2 b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (isTranscendenceBasisEqTrdeg w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨q1Impl, hq1Impl, rfl⟩ := hx
    obtain ⟨q2Impl, hq2Impl, rfl⟩ := hy
    obtain ⟨b1Impl, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq1Impl)
    obtain ⟨b2Impl, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq2Impl)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ ArithmeticSubmoduleMatrixCarrier) →₀ ℕ, MvPowerSeries.coeff γ mvPowerSeries_55 ≠ 0 ∧
        finsuppSumFinsuppEquivProdFinsupp_2 γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have hNeInProof := hA b hb
      obtain ⟨hValuePos_30, hValueNonneg_24⟩ : ∃ hValuePos_30, slice Ψ b hValuePos_30 ≠ 0 := by
        by_contra hc; push Not at hc; exact hNeInProof (funext hc)
      refine ⟨Finsupp.equivMapDomain (toFunElim_15 Λ I (Fin r) ArithmeticSubmoduleMatrixCarrier).symm (finsuppSumFinsuppEquivProdFinsupp hValuePos_30 b), hValueNonneg_24, ?_⟩
      ext j
      rw [inrIdentity_71, finsuppEqInr, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact inrIdentity_42 hValuePos_30 b (Sum.inr j)
    obtain ⟨gcdInProof_2, h1, e1⟩ := hnz b1Impl hb1
    obtain ⟨gcdInProof_3, h2, e2⟩ := hnz b2Impl hb2
    rw [← e1, ← e2] at hxy ⊢
    exact hHeval_5 gcdInProof_2 gcdInProof_3 h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨analyticAtGt_57 (analyticAtGtEval sumFinsuppEquivProdFinsuppInProof_4 (fMembership_61 hδ (hSliceIdentity_3 b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      analyticAtGt_57 (analyticAtGtEval sumFinsuppEquivProdFinsuppInProof_4 (hU b hb).1) isTranscendenceBasisEqTrdeg
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : isTranscendenceBasisEqTrdeg (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (isTranscendenceBasisEqTrdeg 0) = 1
    rw [hc0, mvPowerSeriesIdentity_43]
    have h1 : MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ ArithmeticSubmoduleMatrixCarrier)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : finsuppSumFinsuppEquivProdFinsupp (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ ArithmeticSubmoduleMatrixCarrier →₀ ℕ) = 0 := by simp [finsuppSumFinsuppEquivProdFinsupp]
    rw [hs0] at h1
    rw [h1]; simp
  · have hL1Impl : Tendsto (coefficientNormImpl (Λ := Λ) (R := Fin r) (I := I) (ArithmeticSubmoduleMatrixCarrier := ArithmeticSubmoduleMatrixCarrier)) (𝓝 0) (𝓝 0) :=
      tendstoGt_27 _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have hMvPolynomialIdentity_12 := hL1Impl.eventually hEuclideanDomainIdentity
    have hε : 0 < min (min (realInProof_177 : ℝ) ((realInProof_177 : ℝ) ^ derivativeEqSubmodule)) (δ : ℝ) := by
      have : (0 : ℝ) < realInProof_177 := by exact_mod_cast hHeval_3
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [hMvPolynomialIdentity_12, arithmeticBound_2 (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ)) _ hε]
      with w hw1 hw2Impl hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have n2Impl : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have toNNRealSubmodule : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have powBoundInProof_3 : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < realInProof_177 :=
      lt_of_lt_of_le hw2Impl ((min_le_left _ _).trans (min_le_left _ _))
    have hm2Impl : ‖(a, l, t, ν)‖ < (realInProof_177 : ℝ) ^ derivativeEqSubmodule :=
      lt_of_lt_of_le hw2Impl ((min_le_left _ _).trans (min_le_right _ _))
    have hMBound : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le hw2Impl (min_le_right _ _)
    have h8Impl := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans toNNRealSubmodule) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans powBoundInProof_3) hm1)
      (fun i => ((norm_le_pi_norm l i).trans n2Impl).trans hm2Impl.le)
      (fun i => by rw [← monoIdentity_12, ← monoIdentity_12]; exact hrel i)
    have hSymIdentity : ∀ k, ‖isTranscendenceBasisEqTrdeg (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans hMBound.le
      · exact ((norm_le_pi_norm l i).trans n2Impl).trans hMBound.le
      · exact ((norm_le_pi_norm t i).trans toNNRealSubmodule).trans hMBound.le
      · exact ((norm_le_pi_norm ν i).trans powBoundInProof_3).trans hMBound.le
    have hAevalIdentity_81 : ev Ψ (isTranscendenceBasisEqTrdeg (a, l, t, ν)) = ev mvPowerSeries_55 (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, sumFinsuppEquivProdFinsuppInProof_10.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have hSliceIdentity_5 : ev Ψ (isTranscendenceBasisEqTrdeg (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        mvPowerSeries_8 (Sum.elim t ν) b * ev (U b) (isTranscendenceBasisEqTrdeg (a, l, t, ν)) := by
      conv_lhs => rw [hdec]
      rw [sumIdentity_693 extInProof_102 sumFinsuppEquivProdFinsuppInProof_5 hSymIdentity A (fun b => mvPowerSeries_18 (X := I ⊕ ArithmeticSubmoduleMatrixCarrier) (slice Ψ b) * mvPowerSeries_16 b * U b)
        hSliceIdentity]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hSymIdentity (mulMembership_13 sumFinsuppEquivProdFinsuppInProof_6 (hSliceIdentity_4 b) (hSumFinsuppEquivProdFinsupp b)) (hPolynomialIdentity_2 b hb)).2.2.2.1,
        (hasSumEqMvPowerSeries sumFinsuppEquivProdFinsuppInProof_5 hSymIdentity (hSliceIdentity_4 b) (hSumFinsuppEquivProdFinsupp b)).2.2.2.1]
      congr 2
      · exact sumFinsuppEquivProdFinsuppInProof_10.2.1 (Λ ⊕ Fin r) (I ⊕ ArithmeticSubmoduleMatrixCarrier) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact elimUnfold b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have hw1Impl : Φ (a, t, ν) = ev hSumFinsuppEquivProdFinsupp_6 (Sum.elim (Sum.elim a t) ν) := hw1
    rw [hw1Impl, ← h8Impl, ← hAevalIdentity_81, hSliceIdentity_5]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, elimEqMono]
    ring

end

end UnlikelyIntersections.B.SumFinsuppEquivProdFinsuppApplyTheory

namespace UnlikelyIntersections.B

theorem finSumFinEquivInProof_2 : UnlikelyIntersections.B.MvPowerSeriesCondition := by
  intro extInProof_102 sumFinsuppEquivProdFinsuppInProof_6 sumFinsuppEquivProdFinsuppInProof_7 sumFinsuppEquivProdFinsuppInProof_11 sumFinsuppEquivProdFinsuppInProof_5 sumFinsuppEquivProdFinsuppInProof_4 sumFinsuppEquivProdFinsuppInProof_8 extInProof_97 extInProof_101 sumFinsuppEquivProdFinsuppInProof_13 sumFinsuppEquivProdFinsuppInProof_10 sumFinsuppEquivProdFinsuppInProof_15 sumFinsuppEquivProdFinsuppInProof_17 sumFinsuppEquivProdFinsuppInProof_9 sumFinsuppEquivProdFinsuppInProof_12 sumFinsuppEquivProdFinsuppInProof_14 sumFinsuppEquivProdFinsuppInProof_2 sumFinsuppEquivProdFinsuppInProof_3
    sumFinsuppEquivProdFinsuppInProof_18 sumFinsuppEquivProdFinsuppInProof_16
  exact ⟨SumFinsuppEquivProdFinsuppApplyTheory.sumFinsuppEquivProdFinsuppInProof extInProof_102 sumFinsuppEquivProdFinsuppInProof_6 sumFinsuppEquivProdFinsuppInProof_7 sumFinsuppEquivProdFinsuppInProof_5 sumFinsuppEquivProdFinsuppInProof_4 sumFinsuppEquivProdFinsuppInProof_8 sumFinsuppEquivProdFinsuppInProof_9,
    SumFinsuppEquivProdFinsuppApplyTheory.analyticAtInlInr_2 extInProof_102 sumFinsuppEquivProdFinsuppInProof_6 sumFinsuppEquivProdFinsuppInProof_7 sumFinsuppEquivProdFinsuppInProof_5 sumFinsuppEquivProdFinsuppInProof_4 extInProof_101 sumFinsuppEquivProdFinsuppInProof_10 sumFinsuppEquivProdFinsuppInProof_2 sumFinsuppEquivProdFinsuppInProof_3,
    SumFinsuppEquivProdFinsuppApplyTheory.analyticAtInlInr extInProof_102 sumFinsuppEquivProdFinsuppInProof_7 sumFinsuppEquivProdFinsuppInProof_5 sumFinsuppEquivProdFinsuppInProof_4 extInProof_97 extInProof_101 sumFinsuppEquivProdFinsuppInProof_10, SumFinsuppEquivProdFinsuppApplyTheory.submatrixMatrix sumFinsuppEquivProdFinsuppInProof_18, sumFinsuppEquivProdFinsuppInProof_16⟩

end UnlikelyIntersections.B
