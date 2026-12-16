import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Arithmetic.Hyperbolic.TsupportFderivApplySubsetTsupportTheory

variable {n : ℕ}

private lemma contDiffInProof_12 {Ω : Set (Space n)} {F : Space n → ℂ} {k : ℕ∞ω}
    (hF : ∀ y ∈ Ω, ContDiffAt ℝ k F y) (hs : tsupport F ⊆ Ω) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hF y hy
  · have h0 : F =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0

private lemma continuousGtMul {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {F G : Space n → ℂ}
    (hF : ContinuousOn F Ω) (hG : Continuous G) (hs : tsupport G ⊆ Ω) :
    Continuous fun y => F y * G y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact ((hF.continuousAt (mvPowerSeriesPderiv.mem_nhds hy)).mul hG.continuousAt)
  · have h0 : G =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    have : (fun y => F y * G y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const).congr this.symm

theorem mulGt_72 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u θ : Space n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiffHasCompactSupportCondition Ω θ) : ContDiffHasCompactSupportCondition Ω fun y => u y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hs : tsupport (fun y => u y * θ y) ⊆ Ω :=
    (tsupport_mul_subset_right (f := u) (g := θ)).trans h3
  refine ⟨contDiffInProof_12 (fun y hy => ?_) hs, h2.mul_left, hs⟩
  exact (hu.contDiffAt (mvPowerSeriesPderiv.mem_nhds hy)).mul h1.contDiffAt

theorem conjGt {Ω : Set (Space n)} {θ : Space n → ℂ} (hθ : ContDiffHasCompactSupportCondition Ω θ) :
    ContDiffHasCompactSupportCondition Ω fun y => conj (θ y) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
  exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) θ).trans h3

theorem conjIdentity_12 {θ : Space n → ℂ} {y : Space n} (hθ : DifferentiableAt ℝ θ y) (v : Space n) :
    endInProof_2 (fun z => conj (θ z)) y v = conj (fderivInProof_2 θ y v) := by
  have h : HasFDerivAt (fun z => conj (θ z)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ θ y)) y :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hθ.hasFDerivAt
  simp only [endInProof_2, fderivInProof_2, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

private lemma integrableEqFderiv {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g θ : Space n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : ContDiffHasCompactSupportCondition Ω θ) (w : Space n) :
    Integrable (fun y => g y * fderiv ℝ θ y w) ∧ Integrable (fun y => fderiv ℝ g y w * θ y) ∧
    ∫ y, g y * fderiv ℝ θ y w = -∫ y, fderiv ℝ g y w * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hgcImpl : ContinuousOn g Ω := hg.continuousOn
  have torsionPoints : ContinuousOn (fun y => fderiv ℝ g y w) Ω :=
    ((hg.continuousOn_fderiv_of_isOpen mvPowerSeriesPderiv le_rfl).clm_apply continuousOn_const)
  have hOneLeExp : Continuous fun y => fderiv ℝ θ y w :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : tsupport (fun y => fderiv ℝ θ y w) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ w).trans h3
  have i1Impl : Integrable (fun y => g y * fderiv ℝ θ y w) :=
    (continuousGtMul mvPowerSeriesPderiv hgcImpl hOneLeExp hs1).integrable_of_hasCompactSupport
      ((h2.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have i2Impl : Integrable (fun y => fderiv ℝ g y w * θ y) :=
    (continuousGtMul mvPowerSeriesPderiv torsionPoints h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  have i3Impl : Integrable (fun y => g y * θ y) :=
    (continuousGtMul mvPowerSeriesPderiv hgcImpl h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  refine ⟨i1Impl, i2Impl, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2Impl i1Impl i3Impl ?_ ?_⟩
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (mvPowerSeriesPderiv.mem_nhds (h3 hx))
  · intro x _
    exact h1.differentiable (by simp) x

theorem fderivIdentity_55 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g θ : Space n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : ContDiffHasCompactSupportCondition Ω θ) (v : Space n) :
    ∫ y, g y * fderivInProof_2 θ y v = -∫ y, fderivInProof_2 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrableEqFderiv mvPowerSeriesPderiv hg hθ v
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := integrableEqFderiv mvPowerSeriesPderiv hg hθ (I • v)
  have e1 : (fun y => g y * fderivInProof_2 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [fderivInProof_2]; ring
  have e2 : (fun y => fderivInProof_2 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [fderivInProof_2]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (b1Impl.const_mul _), integral_add (a2.const_mul _)
    (b2Impl.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, b3Impl]
  ring

theorem integralIdentity_36 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g θ : Space n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : ContDiffHasCompactSupportCondition Ω θ) (v : Space n) :
    ∫ y, g y * endInProof_2 θ y v = -∫ y, endInProof_2 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrableEqFderiv mvPowerSeriesPderiv hg hθ v
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := integrableEqFderiv mvPowerSeriesPderiv hg hθ (I • v)
  have e1 : (fun y => g y * endInProof_2 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (-I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [endInProof_2]; ring
  have e2 : (fun y => endInProof_2 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (-I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [endInProof_2]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (b1Impl.const_mul _), integral_add (a2.const_mul _)
    (b2Impl.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, b3Impl]
  ring

private lemma contDiffOnGtFderiv_3 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g : Space n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space n) : ContDiffOn ℝ ∞ (fun y => fderivInProof_2 g y v) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := hg.fderiv_of_isOpen mvPowerSeriesPderiv (by simp)
  have h1 := hd.clm_apply (contDiffOn_const (c := v))
  have h2 := hd.clm_apply (contDiffOn_const (c := I • v))
  simp only [fderivInProof_2]
  exact ((h1.add (contDiffOn_const.mul h2)).div_const _)

private lemma fderivIdentity_138 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g : Space n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {y : Space n} (hy : y ∈ Ω) (a c : Space n) :
    fderivInProof_2 (fun z => fderivInProof_2 g z c) y a = fderivInProof_2 (fun z => fderivInProof_2 g z a) y c := by
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (mvPowerSeriesPderiv.mem_nhds hy)
  have hsymm := hgy.isSymmSndFDerivAt (by simp)
  have hdd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have key : ∀ u w : Space n, fderiv ℝ (fun z => fderiv ℝ g z u) y w = fderiv ℝ (fderiv ℝ g) y w u := by
    intro u w
    rw [fderiv_clm_apply hdd (differentiableAt_const u)]
    simp
  have hdu : ∀ u : Space n, DifferentiableAt ℝ (fun z => fderiv ℝ g z u) y :=
    fun u => hdd.clm_apply (differentiableAt_const u)
  have hf : ∀ u w : Space n,
      fderiv ℝ (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) y w =
        (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
    intro u w
    have h := ((hdu u).hasFDerivAt.add ((hdu (I • u)).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    have e : (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) = fun z =>
        (1 / 2 : ℂ) * (((fun z => fderiv ℝ g z u) + fun z => I * fderiv ℝ g z (I • u)) z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [e, h.fderiv]
    simp [key]
    ring
  simp only [fderivInProof_2]
  rw [hf c a, hf c (I • a), hf a c, hf a (I • c), hsymm a c, hsymm a (I • c), hsymm (I • a) c,
    hsymm (I • a) (I • c)]
  ring

theorem fderivEqZero_17 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g θ : Space n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hθ : ContDiffHasCompactSupportCondition Ω θ) (j k : Fin n) :
    ∫ y, (fderivInProof_2 g y (tendstoGtAtTop_3 k) * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - fderivInProof_2 g y (tendstoGtAtTop_3 j) * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) = 0 := by
  have hk := contDiffOnGtFderiv_3 mvPowerSeriesPderiv hg (tendstoGtAtTop_3 k)
  have hj := contDiffOnGtFderiv_3 mvPowerSeriesPderiv hg (tendstoGtAtTop_3 j)
  have i1Impl : Integrable (fun y => fderivInProof_2 g y (tendstoGtAtTop_3 k) * fderivInProof_2 θ y (tendstoGtAtTop_3 j)) := by
    obtain ⟨a1, -, -⟩ := integrableEqFderiv mvPowerSeriesPderiv (hk.of_le (by simp)) hθ (tendstoGtAtTop_3 j)
    obtain ⟨b1Impl, -, -⟩ := integrableEqFderiv mvPowerSeriesPderiv (hk.of_le (by simp)) hθ (I • tendstoGtAtTop_3 j)
    have : (fun y => fderivInProof_2 g y (tendstoGtAtTop_3 k) * fderivInProof_2 θ y (tendstoGtAtTop_3 j)) = fun y =>
        (1 / 2 : ℂ) * (fderivInProof_2 g y (tendstoGtAtTop_3 k) * fderiv ℝ θ y (tendstoGtAtTop_3 j)) +
          (I / 2) * (fderivInProof_2 g y (tendstoGtAtTop_3 k) * fderiv ℝ θ y (I • tendstoGtAtTop_3 j)) := by
      funext y; simp only [fderivInProof_2]; ring
    rw [this]; exact (a1.const_mul _).add (b1Impl.const_mul _)
  have i2Impl : Integrable (fun y => fderivInProof_2 g y (tendstoGtAtTop_3 j) * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) := by
    obtain ⟨a1, -, -⟩ := integrableEqFderiv mvPowerSeriesPderiv (hj.of_le (by simp)) hθ (tendstoGtAtTop_3 k)
    obtain ⟨b1Impl, -, -⟩ := integrableEqFderiv mvPowerSeriesPderiv (hj.of_le (by simp)) hθ (I • tendstoGtAtTop_3 k)
    have : (fun y => fderivInProof_2 g y (tendstoGtAtTop_3 j) * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) = fun y =>
        (1 / 2 : ℂ) * (fderivInProof_2 g y (tendstoGtAtTop_3 j) * fderiv ℝ θ y (tendstoGtAtTop_3 k)) +
          (I / 2) * (fderivInProof_2 g y (tendstoGtAtTop_3 j) * fderiv ℝ θ y (I • tendstoGtAtTop_3 k)) := by
      funext y; simp only [fderivInProof_2]; ring
    rw [this]; exact (a1.const_mul _).add (b1Impl.const_mul _)
  rw [integral_sub i1Impl i2Impl, fderivIdentity_55 mvPowerSeriesPderiv (hk.of_le (by simp)) hθ,
    fderivIdentity_55 mvPowerSeriesPderiv (hj.of_le (by simp)) hθ]
  have : (fun y => fderivInProof_2 (fun z => fderivInProof_2 g z (tendstoGtAtTop_3 k)) y (tendstoGtAtTop_3 j) * θ y) =
      fun y => fderivInProof_2 (fun z => fderivInProof_2 g z (tendstoGtAtTop_3 j)) y (tendstoGtAtTop_3 k) * θ y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [fderivIdentity_138 mvPowerSeriesPderiv hg hy]
    · have : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθ.2.2 h))
      simp [this]
  rw [this]; ring

end Arithmetic.Hyperbolic.TsupportFderivApplySubsetTsupportTheory
