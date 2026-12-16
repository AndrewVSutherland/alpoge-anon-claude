module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ConCardSdiffOfSubset

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → OneCoordFiltration M} {d m : ℝ} {φ w η : MonotoneCharZeroCondition p M}

theorem matrixLeSub_5 {s : OnePoint K} {z z' : OneCoordFiltration M} {ξ : MonotoneCharZeroCondition p M}
    (h : dist z z' ^ 2 + radius ξ ^ 2 ≤ 2 * (submonoidEnd.isIntegralToSubring s z' ξ - submonoidEnd.isIntegralToSubring s z ξ)) (η : MonotoneCharZeroCondition p M) :
    conePairing ξ η ≤ submonoidEnd.isIntegralToSubring s z' η - submonoidEnd.isIntegralToSubring s z η := by
  have e : √(dist z z' ^ 2 + radius ξ ^ 2 - 2 * (submonoidEnd.isIntegralToSubring s z' ξ - submonoidEnd.isIntegralToSubring s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using submonoidEnd.matrixLeSub ξ η s z z'

theorem submonoidEndNonpos (h₀ : radius (submoduleInProof_34 p N z₀) = 0) (hη : η.MatrixSubmonoidEndCondition) : submonoidEnd.TotalDegreeTopCondition N z₀ η ≤ 0 := by
  have := RadialMetricAction.matrixLeMul η (submoduleInProof_34 p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(submoduleInProof_52 p N z₀).le η hη, le_abs_self (conePairing η (submoduleInProof_34 p N z₀))]

theorem subEqSum_2 (N : Finset (OnePoint K)) (x y : OnePoint K → OneCoordFiltration M) (η : MonotoneCharZeroCondition p M) :
    submonoidEnd.TotalDegreeTopCondition N x η - submonoidEnd.TotalDegreeTopCondition N y η = ∑ v ∈ N, (submonoidEnd.isIntegralToSubring v (x v) η - submonoidEnd.isIntegralToSubring v (y v) η) := by
  rw [submonoidEnd.TotalDegreeTopCondition, submonoidEnd.TotalDegreeTopCondition, Finset.sum_sub_distrib]
  ring

theorem distBound_218 (hw : submoduleInProof_80 N y m w) {v} (hvImpl : v ∈ N) (z : OneCoordFiltration M) :
    m ^ 2 - dist (y v) z * m ≤ submonoidEnd.isIntegralToSubring v z w := by
  have := submonoidEnd.subLeDist w v (y v) z
  rw [hw.con v hvImpl, hw.norm] at this
  linarith

theorem matrixBound_157 (hw : submoduleInProof_80 N y m w) {v} (hvImpl : v ∈ N) (hn : radius (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : MonotoneCharZeroCondition p M) : θ * conePairing w η ≤ submonoidEnd.isIntegralToSubring v (θ • y v) η := by
  have hc := submonoidEnd.leOfTendstoOfTendstoConstMul w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [RadialMetricAction.toNNRealIdentity_2 _ _ ⟨θ.coe_nonneg, hθ⟩, RadialMetricAction.valueEqZero_10, RadialMetricAction.xIdentity,
    Real.toNNReal_coe, submonoidEnd.valueEqZero_29, hw.con v hvImpl, mul_zero, zero_add] at hc
  have := matrixLeSub_5 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (RadialMetricAction.valuationIdentity_3 θ (y v)).trans (by rw [hn]),
      RadialMetricAction.valuationIdentity_3, hw.norm,
      submonoidEnd.mulIdentity_37, submonoidEnd.mulIdentity_37, submonoidEnd.valueEqZero_29]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [RadialMetricAction.matrixIdentity_4, submonoidEnd.valueEqZero_29, sub_zero] at this

structure OnePointSignIdentityDistAbsData (N : Finset (OnePoint K)) (z₀ x : OnePoint K → OneCoordFiltration M) (d : ℝ) (φ : MonotoneCharZeroCondition p M) :
    Prop where
  heightConjectureIffRoot : radius (submoduleInProof_34 p N z₀) = 0
  signIdentity : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.MatrixSubmonoidEndCondition
  norm : radius φ = d
  deg : submonoidEnd.TotalDegreeTopCondition N z₀ φ = 0
  slope : ∀ v ∈ N, submonoidEnd.isIntegralToSubring v (x v) φ - submonoidEnd.isIntegralToSubring v (z₀ v) φ = d ^ 2

theorem evalNeZero_15 (hN : 0 < N.card) (h₀ : radius (submoduleInProof_34 p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : radius (submoduleInProof_34 p N x) = N.card * d) :
    ∃ φ : MonotoneCharZeroCondition p M, OnePointSignIdentityDistAbsData N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := submoduleInProof_52 p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • submoduleInProof_34 p N x with hφ
  have hn : radius φ = d := by rw [hφ, RadialMetricAction.valuationIdentity_3, hS]; push_cast; field_simp
  have hx : submonoidEnd.TotalDegreeTopCondition N x φ = N.card * d ^ 2 := by
    rw [hφ, submonoidEnd.mulIdentity_38, H.eq, hS]; push_cast; field_simp
  have hle : ∀ v ∈ N, submonoidEnd.isIntegralToSubring v (x v) φ - submonoidEnd.isIntegralToSubring v (z₀ v) φ ≤ d ^ 2 := fun v hvImpl => by
    have := submonoidEnd.subLeDist φ v (x v) (z₀ v)
    rwa [dist_comm, hd v hvImpl, hn, ← sq] at this
  have e := subEqSum_2 N x z₀ φ
  have h0 := submonoidEndNonpos h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (Finset.sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

namespace OnePointSignIdentityDistAbsData
variable (h : OnePointSignIdentityDistAbsData N z₀ x d φ)
include h

theorem mvPolynomialEqLam {v} (hvImpl : v ∈ N) (η : MonotoneCharZeroCondition p M) :
    conePairing φ η ≤ submonoidEnd.isIntegralToSubring v (x v) η - submonoidEnd.isIntegralToSubring v (z₀ v) η :=
  matrixLeSub_5 (by rw [h.signIdentity v hvImpl, h.norm, h.slope v hvImpl]; linarith) η

private theorem submoduleEqCard_2 {z : OnePoint K → OneCoordFiltration M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ submonoidEnd.isIntegralToSubring v (z v) φ - submonoidEnd.isIntegralToSubring v (z₀ v) φ) : submoduleInProof_34 p N z = (N.card * θ) • φ := by
  have H := submoduleInProof_52 p N z
  have hn := RadialMetricAction.valueNonneg (submoduleInProof_34 p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := Finset.sum_le_sum fun v hvImpl => (submonoidEnd.subLeDist (submoduleInProof_34 p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v hvImpl).1 hn)
  have s2 := Finset.sum_le_sum fun v hvImpl => (hz v hvImpl).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have ha : radius (submoduleInProof_34 p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ RadialMetricAction.valueNonneg φ), subEqSum_2 N z z₀ (submoduleInProof_34 p N z),
      submonoidEndNonpos h.heightConjectureIffRoot H.fin]
  refine (H.sIdentity_3 (h.fin.smul _) ?_).symm
  rw [submonoidEnd.mulIdentity_38, RadialMetricAction.valuationIdentity_3, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ submonoidEnd.TotalDegreeTopCondition N z φ by
    linarith [h.deg, subEqSum_2 N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

theorem cardIdentity_86 {θ : ℝ≥0} (hθ : θ ≤ 1) :
    submoduleInProof_34 p N (fun v => geodesicPoint (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.submoduleEqCard_2 fun v hvImpl => ⟨?_, ?_⟩
  · have := dist_sq_geodesicPoint_le (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.signIdentity v hvImpl] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ RadialMetricAction.valueNonneg φ)) two_ne_zero).1 (by linarith)
  · have := submonoidEnd.leOfTendstoOfTendstoConstMul φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (submonoidEnd.isIntegralToSubring v (x v) φ - submonoidEnd.isIntegralToSubring v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v hvImpl]
    simp only at this
    linarith

theorem powLeMatrix_26 (hN : 0 < N.card) (hw : submoduleInProof_80 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * conePairing w φ + θ * d ^ 2 := by
  have H := (submoduleInProof_52 p N fun v => geodesicPoint (z₀ v) (x v) θ).le w hw.fin
  rw [h.cardIdentity_86 hθ, RadialMetricAction.matrixIdentity_2, submonoidEnd.TotalDegreeTopCondition, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * submonoidEnd.isIntegralToSubring v (geodesicPoint (z₀ v) (x v) θ) w := fun v hvImpl => by
    have h1 := dist_sq_geodesicPoint_le (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v hvImpl, hr v hvImpl, h.signIdentity v hvImpl] at h1
    nlinarith [distBound_218 hw hvImpl (geodesicPoint (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (geodesicPoint (z₀ v) (x v) θ))]
  have := Finset.sum_le_sum s
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem finrankBound_24 (hN : 0 < N.card) (hw : submoduleInProof_80 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * conePairing w φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.powLeMatrix_26 hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end OnePointSignIdentityDistAbsData

theorem addLeMatrix_9 {a b : OnePoint K} (hab : a ≠ b) (u u' : OneCoordFiltration M) (hη : η.MatrixSubmonoidEndCondition)
    (c : OnePoint K) : submonoidEnd.isIntegralToSubring a u η + submonoidEnd.isIntegralToSubring b u' η - η.ringHomEqSupport ≤ conePairing (η.ringHomBound c) (u ⊞₂ u') := by
  have := submonoidEnd.matrixBound_5 η (submonoidEnd.coeffEqSupport _ (u ⊞₂ u')) c
  rw [submonoidEnd.zIdentity_3] at this
  linarith [addLeMatrix p hab u u' hη]

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : OnePointSignIdentityDistAbsData N (fun v => β • y v) x d φ) (hw : submoduleInProof_80 N y m w)
  (hy : ∀ v ∈ N, radius (y v) = m) (hx : ∀ v ∈ N, radius (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, conePairing (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem distEqMul_8 {v} (hvImpl : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := RadialMetricAction.dist_smul_smul_eq_abs_sub 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v hvImpl)

include h hy hx ht
private theorem OnePointSignIdentityDistAbsData.powIdentity_241 {v} (hvImpl : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := RadialMetricAction.integrableOnEqIoi (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.signIdentity v hvImpl, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_4, hy v hvImpl,
    hx v hvImpl, ht v hvImpl] at this
  linarith

include hw
private theorem OnePointSignIdentityDistAbsData.powLeMatrix_19 {v} (hvImpl : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * conePairing w φ := by
  have := h.finrankBound_24 (Finset.card_pos.2 ⟨v, hvImpl⟩) hw hs hk (fun _ => he ▸ distEqMul_8 hy)
    fun u hu => by rw [RadialMetricAction.integrableOnEqIoi, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.powIdentity_241 hy hx ht hvImpl]

theorem OnePointSignIdentityDistAbsData.finitePlaceLeInfinitePlace (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ conePairing (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.powLeMatrix_19 hw hy hx ht ha (by linarith) (by linarith) e
  have hca := distBound_218 hw ha (β • y a)
  rw [distEqMul_8 hy ha, e] at hca
  have h3 := addLeMatrix_9 hab (x a) (y b) hw.fin c
  rw [hw.ringHomBound hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.mvPolynomialEqLam ha w, RadialMetricAction.matrixIdentity φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * conePairing w φ)
      (sub_pos.2 hβ')]

theorem OnePointSignIdentityDistAbsData.logHeightLeFinrank_3 (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ conePairing (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.powLeMatrix_19 hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : conePairing w w = m ^ 2 := by rw [RadialMetricAction.matrixEqPow, hw.norm]
  have hs := matrixBound_157 hw ha (hy a ha) hβ.le w
  have hf := submonoidEnd.matrixBound_3 w a (x a)
  rw [hww] at hs
  rw [hw.ringHomBound ha (hy a ha), RadialMetricAction.matrixIdentity, ht a ha] at hf
  have hφw : conePairing φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.mvPolynomialEqLam ha w])
    (by rw [RadialMetricAction.matrixIdentity]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : radius (φ ⊞₂ β • w) ^ 2 = f := by
    rw [RadialMetricAction.powEqMatrix, RadialMetricAction.valuationIdentity_3, h.norm, hw.norm, RadialMetricAction.matrixIdentity_2, hφw,
      h.powIdentity_241 hy hx ht ha]
    ring
  have hMulIdentity_173 := RadialMetricAction.matrixBound w φ (β • w)
  have hMatrixBoundIdentity_7 := RadialMetricAction.matrixBound φ φ (β • w)
  rw [RadialMetricAction.matrixIdentity_2, hww] at hMulIdentity_173
  rw [RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixEqPow, h.norm, hφw, h.powIdentity_241 hy hx ht ha] at hMatrixBoundIdentity_7
  have hMatrixEqMatrixIdentity_2 : t ≤ conePairing w (φ ⊞₂ β • w) := by linarith [RadialMetricAction.matrixIdentity φ w]
  have hcon : ∀ v ∈ N, f ≤ submonoidEnd.isIntegralToSubring v (x v) (φ ⊞₂ β • w) := fun v hvImpl => by
    linarith [h.mvPolynomialEqLam hvImpl (φ ⊞₂ β • w), matrixBound_157 hw hvImpl (hy v hvImpl) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left hMatrixEqMatrixIdentity_2 β.coe_nonneg]
  have hSLeUniv : ∀ v ∈ N, (φ ⊞₂ β • w).ringHomBound v = x v := fun v hvImpl => by
    have h1 := submonoidEnd.matrixBound_3 (φ ⊞₂ β • w) v (x v)
    have h2 := RadialMetricAction.integrableOnEqIoi ((φ ⊞₂ β • w).ringHomBound v) (x v)
    rw [submonoidEnd.matrixIdentityMatrixEq, hx v hvImpl, hΦ, RadialMetricAction.matrixIdentity] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v hvImpl]) (sq_nonneg _)))
  have s1 : ∑ v ∈ N, (β : ℝ) * m ^ 2 ≤ ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (β • y v) w :=
    Finset.sum_le_sum fun v hvImpl => hww ▸ matrixBound_157 hw hvImpl (hy v hvImpl) hβ.le w
  have s2 : ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    Finset.sum_le_sum fun v hvImpl => by
      have := submonoidEnd.matrixBound_3 (φ ⊞₂ β • w) v (x v)
      rw [hSLeUniv v hvImpl, RadialMetricAction.matrixEqPow, hx v hvImpl] at this
      linarith [h.mvPolynomialEqLam hvImpl (φ ⊞₂ β • w)]
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have hD := submonoidEnd.addBound_18 N (fun v => β • y v) h.fin (hw.fin.smul β)
  rw [submonoidEnd.mulIdentity_38, h.deg] at hD
  simp only [submonoidEnd.TotalDegreeTopCondition, hw.dg] at hD
  have h3 := addLeMatrix_9 hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := matrixBound_157 hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [hSLeUniv c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have hDw : 0 ≤ ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg hDw, congrArg (· * t) hk]

end Order

end ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
