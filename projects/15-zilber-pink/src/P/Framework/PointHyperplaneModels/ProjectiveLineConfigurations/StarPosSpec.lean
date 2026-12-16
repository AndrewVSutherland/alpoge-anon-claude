module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.EnumOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace LeOfTendstoOfTendstoSqueezeZeroTheory
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem subLeDist_29 (s : OnePoint K) (z z' : M.F) (ξ finiteIndexInProof : submonoidEnd Λ M) :
    submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z' finiteIndexInProof ≤ dist z z' * radius ξ + radius z' * dist ξ finiteIndexInProof := by
  have h₁ := submonoidEnd.subLeDist ξ s z z'
  have h₂ := submonoidEnd.subLeDist_5 ξ finiteIndexInProof s z'
  linarith

theorem tendstoGtMatrix_2 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → submonoidEnd Λ M}
    {η : submonoidEnd Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => submonoidEnd.isIntegralToSubring s (z i) (ξ i)) l (𝓝 (submonoidEnd.isIntegralToSubring s y η)) := by
  have totalDegreeEqElim : Tendsto (fun i => dist (z i) y) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hz
  have finiteIndexInProof_24 : Tendsto (fun i => dist (ξ i) η) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i => radius (z i)) l (𝓝 (radius y)) := hz.dist tendsto_const_nhds
  have hTendstoEqDist : Tendsto (fun i => radius (ξ i)) l (𝓝 (radius η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i => dist (z i) y * (radius (ξ i) + radius η) + (radius (z i) + radius y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (totalDegreeEqElim.mul (hTendstoEqDist.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul finiteIndexInProof_24)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  have a := subLeDist_29 s (z i) y (ξ i) η
  have b := subLeDist_29 s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := valueNonneg (ξ i)
  have := valueNonneg η
  have := valueNonneg (z i)
  have := valueNonneg y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem tendstoGtLim {α X : Type*} [MetricSpace X] [RadialMetricAction X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => conePairing (x i) (y i)) l (𝓝 (conePairing a b)) :=
      by
  unfold conePairing radius
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → submonoidEnd Λ M}

theorem cauchySeqInProof (H : ∀ n, submonoidEnd.DegMatrixCondition N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n => ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v hvImpl => tendsto_iff_dist_tendsto_zero.1 (hz v hvImpl)
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).filterLeDist (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

theorem matrixLeOfTendstoOfTendsto (H : ∀ n, submonoidEnd.DegMatrixCondition N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : submonoidEnd Λ M} (hg : Tendsto h atTop (𝓝 g)) : submonoidEnd.DegMatrixCondition N y g := by
  have hle : ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition → submonoidEnd.TotalDegreeTopCondition N y ξ ≤ conePairing ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v hvImpl => tendstoGtMatrix_2 v (hz v hvImpl) tendsto_const_nhds).sub_const ξ.ringHomEqSupport)
      (tendstoGtLim tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  set L := ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) g - radius g ^ 2
  have torsionPoints : Tendsto (fun n => (h n).ringHomEqSupport) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v hvImpl => tendstoGtMatrix_2 v (hz v hvImpl) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n => ?_
    have := (H n).eq
    unfold submonoidEnd.TotalDegreeTopCondition radius at this
    linarith
  have hL : 0 ≤ L := ge_of_tendsto' torsionPoints fun n => ENNReal.toReal_nonneg
  have hD : Tendsto (fun n => (h n).matrixInProof_16) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal torsionPoints).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have hGLeSize : g.matrixInProof_16 ≤ ENNReal.ofReal L := (submonoidEnd.matrixLeLiminf g h hg).trans_eq hD.liminf_eq
  have fin : g.MatrixSubmonoidEndCondition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGLeSize
  have hgd : g.ringHomEqSupport ≤ L := ENNReal.toReal_le_of_le_ofReal hL hGLeSize
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (matrixEqPow g)) ?_⟩
  delta submonoidEnd.TotalDegreeTopCondition
  linarith

omit [Infinite K] in
theorem lamMemAdd (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem onePointIdentity_2 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem addEqMul_6 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold Frobenius.Q
  push_cast
  ring

omit [Infinite K] in
theorem injectiveInProof_24 (f : ℕ) : Function.Injective (Λ.down f) := fun a b hab => by
  rw [← Λ.sIdentity_5 f a, hab, Λ.sIdentity_5]

theorem valuationBoundIdentity_25 (f : ℕ) (ξ : submonoidEnd Λ M) (s : OnePoint K) : (submonoidEnd.valuationBound_3^[f] ξ).ringHomBound s = ξ.ringHomBound (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, onePointIdentity_2]
  | succ f ih => rw [Function.iterate_succ_apply', submonoidEnd.valuationBoundIdentity_15, ih, lamMemAdd f s]

theorem matrixIdentity_709 (f : ℕ) (ξ η : submonoidEnd Λ M) (s : OnePoint K) (x : M.F) :
    conePairing (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) = conePairing ξ η ∧ (submonoidEnd.valuationBound_3^[f] ξ).matrixInProof_16 = Λ.Q f * ξ.matrixInProof_16 ∧
      submonoidEnd.isIntegralToSubring s (Λ.Q f • x) (submonoidEnd.valuationBound_3^[f] ξ) = Λ.Q f * submonoidEnd.isIntegralToSubring (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [Frobenius.Q, onePointIdentity_2]
  | succ f ih =>
    obtain ⟨i1Impl, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨i2Impl, d2, c2⟩ := submonoidEnd.matrixIdentity_252 (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨i2Impl.trans i1Impl, ?_, ?_⟩
    · rw [d2, d1, addEqMul_6]
      push_cast
      ring
    · rw [addEqMul_6, mul_smul, c2, c1, lamMemAdd f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

theorem insertEqAdd {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : submonoidEnd Λ M) :
    submonoidEnd.TotalDegreeTopCondition (insert s N) y' ξ = submonoidEnd.isIntegralToSubring s (y' s) ξ + submonoidEnd.TotalDegreeTopCondition N y ξ := by
  have : ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y' v) ξ = ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) ξ :=
    Finset.sum_congr rfl fun v hvImpl => by rw [e v hvImpl]
  delta submonoidEnd.TotalDegreeTopCondition
  rw [Finset.sum_insert hs, this]
  ring

theorem imageEqMul (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : submonoidEnd Λ M) :
    submonoidEnd.TotalDegreeTopCondition (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v)) (submonoidEnd.valuationBound_3^[f] ξ) = Λ.Q f * submonoidEnd.TotalDegreeTopCondition N y ξ :=
      by
  have hc : ∀ v, submonoidEnd.isIntegralToSubring (Λ.down f v) (Λ.Q f • y (Λ.up f (Λ.down f v))) (submonoidEnd.valuationBound_3^[f] ξ) =
      Λ.Q f * submonoidEnd.isIntegralToSubring v (y v) ξ := fun v => by
    rw [(matrixIdentity_709 f ξ ξ _ _).2.2, Λ.sIdentity_5]
  have hd : (submonoidEnd.valuationBound_3^[f] ξ).ringHomEqSupport = Λ.Q f * ξ.ringHomEqSupport := by
    show ((submonoidEnd.valuationBound_3^[f] ξ).matrixInProof_16).toReal = (Λ.Q f : ℝ) * ξ.matrixInProof_16.toReal
    rw [(matrixIdentity_709 f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta submonoidEnd.TotalDegreeTopCondition
  simp only [Finset.sum_image fun a _ b _ hab => injectiveInProof_24 f hab, hc, hd, ← Finset.mul_sum]
  ring

theorem starPosSpec (f : ℕ) {g : submonoidEnd Λ M}
    (H : submonoidEnd.DegMatrixCondition (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • submonoidEnd.valuationBound_3^[f] g)) :
    submonoidEnd.DegMatrixCondition N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.starPos f
  have hCastSuccIdentity : ∀ ξ : submonoidEnd Λ M, (submonoidEnd.valuationBound_3^[f] ξ).matrixInProof_16 = Λ.Q f * ξ.matrixInProof_16 :=
    fun ξ => (matrixIdentity_709 f ξ ξ OnePoint.infty 0).2.1
  have sqrtLog_7 : ∀ ξ : submonoidEnd Λ M, radius (submonoidEnd.valuationBound_3^[f] ξ) = radius ξ := fun ξ => by
    have := (matrixIdentity_709 f ξ ξ OnePoint.infty 0).1
    rw [matrixEqPow, matrixEqPow] at this
    exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 this
  have fin : g.MatrixSubmonoidEndCondition := by
    intro htop
    have h1 : (Λ.Q f • submonoidEnd.valuationBound_3^[f] g).matrixInProof_16 ≠ ∞ := H.fin
    simp [submonoidEnd.matrixIdentity_64, hCastSuccIdentity, htop, (Λ.starPos f).ne'] at h1
  refine ⟨fin, fun ξ hξ => ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [hCastSuccIdentity]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [imageEqMul, matrixIdentity_2, (matrixIdentity_709 f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [submonoidEnd.mulIdentity_38, imageEqMul, valuationIdentity_3, sqrtLog_7] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * submonoidEnd.TotalDegreeTopCondition N y g) = Λ.Q f * (Λ.Q f * radius g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end LeOfTendstoOfTendstoSqueezeZeroTheory
end BinaryForms
end ArithmeticProofFramework
