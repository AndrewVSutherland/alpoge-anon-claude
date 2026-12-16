module

public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology

section piFinSuccAboveInProof_2

open Complex Matrix Real

variable {g : ℕ}

private lemma prodGt_5 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have hrestImpl := prodGt_5 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) hrestImpl (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summableGtExp_2 {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos hlam pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 hlam.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg hlam.le (sq_nonneg a)]

private lemma lamBound_15 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, hminImpl⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := hminImpl hxS
  have evalEqNatDegree : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := evalEqNatDegree.symm

private def continuousLinearMapProj_4 (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma dotProductEq_2 (u v : Fin g → ℂ) : continuousLinearMapProj_4 u v = u ⬝ᵥ v := by
  simp [continuousLinearMapProj_4, dotProduct]

private lemma normLeSum (u : Fin g → ℂ) : ‖continuousLinearMapProj_4 u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [dotProductEq_2, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def cexpInProof_5 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma addEqSum (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma cexpLeExp (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (injectiveAlgebraMap_27 : 2 * π * R ≤ C) (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖cexpInProof_5 τ u b z‖ ≤ ∏ j, Real.exp (-(π * lam) * u j ^ 2 + C * |u j|) := by
  rw [cexpInProof_5, Complex.norm_exp, addEqSum, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have htermImpl : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => htermImpl j
  have h2 : (2 * π * R) * ∑ j, |u j| ≤ C * ∑ j, |u j| :=
    mul_le_mul_of_nonneg_right injectiveAlgebraMap_27 (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [pi_pos]

private lemma hasFDerivAtGt (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (cexpInProof_5 τ u b)
      (cexpInProof_5 τ u b z • ((2 * π * I) • continuousLinearMapProj_4 fun j => (u j : ℂ))) z := by
  have he : cexpInProof_5 τ u b = fun x => cexp ((π * I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (b j : ℂ))) +
      ((2 * π * I) • continuousLinearMapProj_4 fun j => (u j : ℂ)) x) := by
    funext x
    simp only [cexpInProof_5, _root_.smul_apply, dotProductEq_2, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * I) • continuousLinearMapProj_4 fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma cexpLeExp_2 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖cexpInProof_5 τ u b z • ((2 * π * I) • continuousLinearMapProj_4 fun j => (u j : ℂ))‖ ≤
      2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
  have hT := cexpLeExp τ hq le_rfl u b z hz
  have hL : ‖continuousLinearMapProj_4 fun j => (u j : ℂ)‖ ≤ ∏ j, Real.exp |u j| := by
    refine (normLeSum _).trans ?_
    rw [← Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖cexpInProof_5 τ u b z‖ * (2 * π * ‖continuousLinearMapProj_4 fun j => (u j : ℂ)‖)
      ≤ (∏ j, Real.exp (-(π * lam) * u j ^ 2 + 2 * π * R * |u j|)) *
          (2 * π * ∏ j, Real.exp |u j|) := by
        gcongr
    _ = 2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        ring_nf
private theorem differentiableGt_17 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (c : CharZeroDerivationRankGermData g M) :
    Differentiable ℂ fun z => expInProof_2 M τ z c := by
  obtain ⟨lam, hlam, hq⟩ := lamBound_15 _ hτ.2
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hθ : (fun z => expInProof_2 M τ z c) =
      fun z => ∑' n, cexpInProof_5 τ (idx n) shift z := by
    funext z
    simp only [expInProof_2, cexpInProof_5, idx, shift]
    push_cast
    rfl
  rw [hθ]
  intro z₀
  obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R : ℝ, R = ‖z₀‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hSubmoduleConditionEqMaxSubmodule]; positivity
  have hprodImpl : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-(π * lam) * idx n j ^ 2 + (2 * π * R + 1) * |idx n j|) :=
    prodGt_5 g
      (fun j k => Real.exp (-(π * lam) * ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
        (2 * π * R + 1) * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => summableGtExp_2 (mul_pos pi_pos hlam) (by positivity) _
  have hball : ∀ x ∈ Metric.ball z₀ 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z₀‖ + ‖x - z₀‖ := norm_le_norm_add_norm_sub' x z₀
      _ ≤ R := by rw [hSubmoduleConditionEqMaxSubmodule]; linarith
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  have rEqZero : Summable fun n => cexpInProof_5 τ (idx n) shift z₀ := by
    have hC : 2 * π * R ≤ 2 * π * R + 1 := by linarith
    have hnorm : Summable fun n => ‖cexpInProof_5 τ (idx n) shift z₀‖ :=
      hprodImpl.of_nonneg_of_le (fun n => norm_nonneg _)
        fun n => cexpLeExp τ hq hC (idx n) shift z₀ (hball z₀ hz₀)
    exact hnorm.of_norm
  exact (hasFDerivAt_tsum_of_isPreconnected (hprodImpl.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z₀ 1).isPreconnected
    (fun n x _ => hasFDerivAtGt τ (idx n) shift x)
    (fun n x hx => cexpLeExp_2 τ hq _ _ x (hball x hx)) hz₀ rEqZero
    hz₀).differentiableAt

end piFinSuccAboveInProof_2

section piFinSuccAboveInProof

private lemma zIdentity_35 {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).2 : Fin (n + 1) → ℂ) = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma differentiableCons {n : ℕ} (t : ℂ) :
    Differentiable ℂ fun w : Fin n → ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simpa using differentiable_apply k

private lemma differentiableCons_2 {n : ℕ} (w : Fin n → ℂ) :
    Differentiable ℂ fun t : ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp

private lemma volumeEqZero_3 {h : ℂ → ℂ} (hh : Differentiable ℂ h) {x : ℂ}
    (hx : h x ≠ 0) : volume {t | h t = 0} = 0 := by
  have hcod : h ⁻¹' {0}ᶜ ∈ codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => hh.analyticAt z) hx
  have hae := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ hcod
  rw [Measure.restrict_univ, mem_ae_iff] at hae
  have hsetImpl : (h ⁻¹' {0}ᶜ)ᶜ = {t | h t = 0} := by
    ext t
    simp
  rwa [hsetImpl] at hae

private lemma volumeEqZero_4 (n : ℕ) : ∀ f : (Fin n → ℂ) → ℂ,
    Differentiable ℂ f → ∀ a, f a ≠ 0 → volume {z | f z = 0} = 0 := by
  induction n with
  | zero =>
    intro f _ a ha
    have hempty : {z : Fin 0 → ℂ | f z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim z a]
    rw [hempty, measure_empty]
  | succ n ih =>
    intro f hf a ha
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with measurableEquivPiFinSuccAbove
    have he : MeasurePreserving e volume
        ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    set S : Set (ℂ × (Fin n → ℂ)) := {p | f (Fin.cons p.1 p.2) = 0} with consInProof_35
    have hpre : {z : Fin (n + 1) → ℂ | f z = 0} = e ⁻¹' S := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e, zIdentity_35]
    have hS : MeasurableSet S :=
      e.measurableSet_preimage.mp
        (hpre ▸ (isClosed_eq hf.continuous continuous_const).measurableSet)
    rw [hpre, he.measure_preimage_equiv, Measure.prod_apply_symm hS]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have mvPolynomialInProof_1019 := ih (fun w => f (Fin.cons (a 0) w)) (hf.comp (differentiableCons (a 0)))
      (Fin.tail a) (by simpa only [Fin.cons_self_tail] using ha)
    have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℂ)), f (Fin.cons (a 0) s) ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using mvPolynomialInProof_1019
    filter_upwards [hae] with s hs
    exact volumeEqZero_3 (hf.comp (differentiableCons_2 s)) hs

private theorem evalIdentity_297 {g : ℕ} {h : (Fin g → ℂ) → ℂ} (hd : Differentiable ℂ h)
    (hNeInProof : ∃ z, h z ≠ 0) : volume {z | h z = 0} = 0 := by
  obtain ⟨a, ha⟩ := hNeInProof
  exact volumeEqZero_4 g h hd a ha

end piFinSuccAboveInProof


private theorem matrixIdentity_881 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (φ : K →+* ℂ) (δ : Fin g → K → ℂ) (haddImpl : ∀ l a b, δ l (a + b) = δ l a + δ l b)
    (hmul : ∀ l a b, δ l (a * b) = φ a * δ l b + φ b * δ l a)
    (halg : ∀ l (a : L), δ l (algebraMap L K a) = 0) (f f' e : K) (x x' : Fin g → K)
    (h : f • exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (x j)) =
      e • (f' • exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (x' j)))) :
    φ f * (Matrix.of fun j l => δ l (x j)).det =
      φ e * (φ f' * (Matrix.of fun j l => δ l (x' j)).det) := by
  let _ : Algebra K ℂ := φ.toAlgebra
  let _ : Algebra L ℂ := (φ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D : Fin g → Derivation L K ℂ := fun l => Derivation.mk'
    { toFun := δ l
      map_add' := haddImpl l
      map_smul' := fun a k => by
        simp only [Algebra.smul_def, RingHom.id_apply, hmul, halg, mul_zero, add_zero]
        rfl }
    (fun a b => by simp only [LinearMap.coe_mk, AddHom.coe_mk, hmul]; rfl)
  let Λ : Ω[K⁄L] →ₗ[K] (Fin g → ℂ) := LinearMap.pi fun l => (D l).liftKaehlerDifferential
  let A : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ℂ :=
    { ((Matrix.detRowAlternating : (Fin g → ℂ) [⋀^Fin g]→ₗ[ℂ] ℂ).toMultilinearMap.restrictScalars
        K).compLinearMap (fun _ => Λ) with
      map_eq_zero_of_eq' := fun v i j hvImpl hij =>
        Matrix.detRowAlternating.map_eq_zero_of_eq (fun r => Λ (v r)) (by simp [hvImpl]) hij }
  have key : ∀ y : Fin g → K, exteriorPower.alternatingMapLinearEquiv A
      (exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (y j))) =
        (Matrix.of fun j l => δ l (y j)).det := by
    intro y
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    show Matrix.detRowAlternating (fun j => Λ (KaehlerDifferential.D L K (y j))) = _
    congr 1
    ext j l
    simp [Λ, D, Derivation.liftKaehlerDifferential_comp_D]
  have := congrArg (exteriorPower.alternatingMapLinearEquiv A) h
  rw [map_smul, map_smul, map_smul, key, key] at this
  simp only [Algebra.smul_def] at this
  exact this


section Realisation

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
  {ε : CharZeroDerivationRankGermData g M → ℂ}

private theorem mvPolynomialIdentity_197 (s : L →+* ℂ) (G : CharZeroDerivationRankGermData g M → (Fin g → ℂ) → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) G P z =
      MvPolynomial.eval₂ s (fun c => G c z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, hp, eval₂_mul, eval₂Hom_X', eval₂_X]

private theorem valueEqZero_156
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hP : ρ P = 0) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = 0 := by
  have h1 : P ∈ idealMvPolynomial_7 L s τ M σ ε := hkerImpl ▸ RingHom.mem_ker.mpr hP
  rw [idealMvPolynomial_7, RingHom.mem_ker] at h1
  exact (mvPolynomialIdentity_197 _ _ _ z).symm.trans (congrFun h1 z)

private theorem valueNeZero_320
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) :
    ∃ z, mvPolynomialEval_3 s τ σ ε Q z ≠ 0 := by
  by_contra! h
  refine hQ (RingHom.mem_ker.mp (hkerImpl ▸ ?_))
  rw [idealMvPolynomial_7, RingHom.mem_ker]
  exact funext fun z => (mvPolynomialIdentity_197 _ _ _ z).trans (h z)

private theorem differentiableInProof_15
    (hθ : ∀ c, Differentiable ℂ fun z => expInProof_2 M τ z c)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    Differentiable ℂ (mvPolynomialEval_3 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    convert differentiable_const (s a) using 1
    funext z
    simp [mvPolynomialEval_3]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [mvPolynomialEval_3, eval₂_add]
  | mul_X p c hp =>
    convert hp.mul ((differentiable_const (ε c)).mul (hθ (σ c))) using 1
    funext z
    simp [mvPolynomialEval_3, eval₂_mul]

private theorem hQHkEq
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) {k : F}
    (hk : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2)
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) (hKIdentity : k = ρ P / ρ Q)
    {z : Fin g → ℂ} (hz : mvPolynomialEval_3 s τ σ ε hk.choose.2 z ≠ 0)
    (hzQ : mvPolynomialEval_3 s τ σ ε Q z ≠ 0) :
    mvPolynomialInProof_34 s τ σ ε ρ k z =
      mvPolynomialEval_3 s τ σ ε P z / mvPolynomialEval_3 s τ σ ε Q z := by
  obtain ⟨hQ', hk'⟩ := hk.choose_spec
  rw [mvPolynomialInProof_34, dite_eq_left hk, div_eq_div_iff hz hzQ]
  have hrel : ρ (hk.choose.1 * Q - P * hk.choose.2) = 0 := by
    rw [map_sub, map_mul, map_mul, sub_eq_zero]
    have h2 : ρ P / ρ Q = ρ hk.choose.1 / ρ hk.choose.2 := hKIdentity.symm.trans hk'
    rw [div_eq_div_iff hQ hQ'] at h2
    linear_combination (-1 : F) * h2
  have h0 := valueEqZero_156 hkerImpl hrel z
  simp only [mvPolynomialEval_3, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem idealBound_2 (hM : 0 < M) (k : intermediateFieldInProof_4 hM ρ) :
    ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  let S : Subfield F :=
    { carrier := {x | ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L ×
        MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ PQ.2 ≠ 0 ∧ x = ρ PQ.1 / ρ PQ.2}
      mul_mem' := by
        rintro _ _ ⟨⟨P, Q⟩, hQ, rfl⟩ ⟨⟨P', Q'⟩, hQ', rfl⟩
        exact ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ',
          by simp only [map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨(1, 1), by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨⟨P, Q⟩, hQ, rfl⟩ ⟨⟨P', Q'⟩, hQ', rfl⟩
        exact ⟨(P * Q' + Q * P', Q * Q'), by simpa using mul_ne_zero hQ hQ',
          by simp only [div_add_div _ _ hQ hQ', map_add, map_mul]⟩
      zero_mem' := ⟨(0, 1), by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨⟨P, Q⟩, hQ, rfl⟩
        exact ⟨(-P, Q), hQ, by simp [neg_div]⟩
      inv_mem' := by
        rintro _ ⟨⟨P, Q⟩, hQ, rfl⟩
        by_cases hP : ρ P = 0
        · exact ⟨(0, 1), by simp, by simp [hP]⟩
        · exact ⟨(Q, P), hP, by simp [inv_div]⟩ }
  let S' : IntermediateField L F := S.toIntermediateField fun a =>
    ⟨(C a, 1), by simp, by simp [← MvPolynomial.algebraMap_eq]⟩
  have hle : intermediateFieldInProof_4 hM ρ ≤ S' := by
    rw [intermediateFieldInProof_4, IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨(0, 1), by simp, by simp [h0]⟩
    · exact ⟨(X c, X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)), h0, rfl⟩
  exact hle k.2

end Realisation

private theorem mulIdentity_904 {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type}
    [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
    {ε : CharZeroDerivationRankGermData g M → ℂ} (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (hV : ∀ P, Differentiable ℂ (mvPolynomialEval_3 s τ σ ε P))
    (m m' : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (e : intermediateFieldInProof_4 hM ρ)
    (hform : TopFormModel.natDegreeIdentity m = e • TopFormModel.natDegreeIdentity m') {z₀ : Fin g → ℂ}
    (hz₀ : ∀ Q, ρ Q ≠ 0 → mvPolynomialEval_3 s τ σ ε Q z₀ ≠ 0) :
    mvPolynomialCoeff hM m s τ σ ε z₀ =
      mvPolynomialInProof_34 s τ σ ε ρ (e : F) z₀ * mvPolynomialCoeff hM m' s τ σ ε z₀ := by
  set V := mvPolynomialEval_3 s τ σ ε with hVdef
  let R : intermediateFieldInProof_4 hM ρ → (Fin g → ℂ) → ℂ := fun k => mvPolynomialInProof_34 s τ σ ε ρ (k : F)
  have hrep : ∀ k : intermediateFieldInProof_4 hM ρ, ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L ×
      MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 :=
    fun k => idealBound_2 hM k
  have logHeightLeFinrank : ∀ k : intermediateFieldInProof_4 hM ρ, ∀ᶠ z in nhds z₀, V (hrep k).choose.2 z ≠ 0 :=
    fun k =>
    (hV _).continuous.continuousAt.eventually_ne (hz₀ _ (hrep k).choose_spec.1)
  have hIntermediateField_2 : ∀ k : intermediateFieldInProof_4 hM ρ,
      R k = fun z => V (hrep k).choose.1 z / V (hrep k).choose.2 z := fun k => funext fun z => by
    simp only [R, mvPolynomialInProof_34, dite_eq_left (hrep k), hVdef]
  have hdiff : ∀ k : intermediateFieldInProof_4 hM ρ, DifferentiableAt ℂ (R k) z₀ := fun k => by
    rw [hIntermediateField_2 k]
    exact ((hV _).differentiableAt.mul ((hV _).differentiableAt.inv
      (hz₀ _ (hrep k).choose_spec.1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => div_eq_mul_inv _ _)
  have hden : ∀ (a b : intermediateFieldInProof_4 hM ρ) (z : Fin g → ℂ),
      V (hrep a).choose.2 z ≠ 0 →
      V (hrep b).choose.2 z ≠ 0 → ρ ((hrep a).choose.2 * (hrep b).choose.2) ≠ 0 ∧
        V ((hrep a).choose.2 * (hrep b).choose.2) z ≠ 0 := by
    intro a b z matrixInProof_62 subringInProof_19
    refine ⟨by rw [map_mul]; exact mul_ne_zero (hrep a).choose_spec.1 (hrep b).choose_spec.1, ?_⟩
    simp only [hVdef, mvPolynomialEval_3, eval₂_mul] at matrixInProof_62 subringInProof_19 ⊢
    exact mul_ne_zero matrixInProof_62 subringInProof_19
  have hMulEqNhds : ∀ a b : intermediateFieldInProof_4 hM ρ, R (a * b) =ᶠ[nhds z₀] R a * R b := fun a b => by
    obtain ⟨hQa, ha⟩ := (hrep a).choose_spec
    obtain ⟨hQb, hb⟩ := (hrep b).choose_spec
    filter_upwards [logHeightLeFinrank a, logHeightLeFinrank b, logHeightLeFinrank (a * b)] with z matrixInProof_62 subringInProof_19 filterUpwardsMatrix
    obtain ⟨hQ, hV2⟩ := hden a b z matrixInProof_62 subringInProof_19
    rw [Pi.mul_apply, hIntermediateField_2 a, hIntermediateField_2 b]
    simp only [R]
    rw [hQHkEq hkerImpl (hrep (a * b)) hQ (P := (hrep a).choose.1 * (hrep b).choose.1)
      (by push_cast; rw [map_mul, map_mul, ← div_mul_div_comm, ← ha, ← hb]) filterUpwardsMatrix hV2]
    simp only [hVdef, mvPolynomialEval_3, eval₂_mul]
    rw [div_mul_div_comm]
  have hAddEqNhds : ∀ a b : intermediateFieldInProof_4 hM ρ, R (a + b) =ᶠ[nhds z₀] R a + R b := fun a b => by
    obtain ⟨hQa, ha⟩ := (hrep a).choose_spec
    obtain ⟨hQb, hb⟩ := (hrep b).choose_spec
    filter_upwards [logHeightLeFinrank a, logHeightLeFinrank b, logHeightLeFinrank (a + b)] with z matrixInProof_62 subringInProof_19 filterUpwardsMatrix
    obtain ⟨hQ, hV2⟩ := hden a b z matrixInProof_62 subringInProof_19
    rw [Pi.add_apply, hIntermediateField_2 a, hIntermediateField_2 b]
    simp only [R]
    rw [hQHkEq hkerImpl (hrep (a + b)) hQ
      (P := (hrep a).choose.1 * (hrep b).choose.2 + (hrep a).choose.2 * (hrep b).choose.1)
      (by push_cast; rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ hQa hQb,
        ← ha, ← hb]) filterUpwardsMatrix hV2]
    simp only [hVdef, mvPolynomialEval_3, eval₂_mul, eval₂_add] at matrixInProof_62 subringInProof_19 ⊢
    rw [div_add_div _ _ matrixInProof_62 subringInProof_19]
  have hAlgebraMapEqNhds : ∀ a : L, R (algebraMap L (intermediateFieldInProof_4 hM ρ) a) =ᶠ[nhds z₀]
      fun _ => s a := fun a => by
    filter_upwards [logHeightLeFinrank (algebraMap L (intermediateFieldInProof_4 hM ρ) a)] with z matrixInProof_62
    simp only [R]
    rw [hQHkEq hkerImpl (hrep (algebraMap L (intermediateFieldInProof_4 hM ρ) a)) (Q := 1)
      (P := C a) (by simp)
      (by simp [← MvPolynomial.algebraMap_eq]) matrixInProof_62 (by simp [mvPolynomialEval_3])]
    simp [mvPolynomialEval_3]
  let φ : intermediateFieldInProof_4 hM ρ →+* ℂ :=
    { toFun := fun k => R k z₀
      map_one' := by simpa using (hAlgebraMapEqNhds 1).self_of_nhds
      map_mul' := fun a b => (hMulEqNhds a b).self_of_nhds
      map_zero' := by simpa using (hAlgebraMapEqNhds 0).self_of_nhds
      map_add' := fun a b => (hAddEqNhds a b).self_of_nhds }
  let δ : Fin g → intermediateFieldInProof_4 hM ρ → ℂ := fun l k => fderiv ℂ (R k) z₀ (Pi.single l 1)
  have haddImpl : ∀ l a b, δ l (a + b) = δ l a + δ l b := fun l a b => by
    simp only [δ]
    rw [(hAddEqNhds a b).fderiv_eq, fderiv_add (hdiff a) (hdiff b)]
    rfl
  have hmul : ∀ l a b, δ l (a * b) = φ a * δ l b + φ b * δ l a := fun l a b => by
    simp only [δ]
    rw [(hMulEqNhds a b).fderiv_eq, fderiv_mul (hdiff a) (hdiff b)]
    simp [φ]
  have halg : ∀ l (a : L), δ l (algebraMap L (intermediateFieldInProof_4 hM ρ) a) = 0 := fun l a => by
    simp only [δ]
    rw [(hAlgebraMapEqNhds a).fderiv_eq]
    simp
  simp only [TopFormModel.natDegreeIdentity] at hform
  exact matrixIdentity_881 φ δ haddImpl hmul halg (m.coeff : intermediateFieldInProof_4 hM ρ)
    (m'.coeff : intermediateFieldInProof_4 hM ρ) e
    (fun j => (m.coord j : intermediateFieldInProof_4 hM ρ))
    (fun j => (m'.coord j : intermediateFieldInProof_4 hM ρ)) hform

theorem hformDifferentiable : NumberFieldMvPolynomialCondition_76 := by
  intro g M hM L _ _ F _ _ ρ s τ' σ ε m m' e hτ _ hkerImpl hform
  have hV : ∀ P, Differentiable ℂ (mvPolynomialEval_3 s τ' σ ε P) :=
    differentiableInProof_15 (differentiableGt_17 hτ)
  have : Countable L := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hgood : ∀ᵐ z, ∀ Q, ρ Q ≠ 0 → mvPolynomialEval_3 s τ' σ ε Q z ≠ 0 := by
    rw [ae_iff]
    have hsetImpl : {z | ¬∀ Q, ρ Q ≠ 0 → mvPolynomialEval_3 s τ' σ ε Q z ≠ 0} =
        ⋃ Q : {Q : MvPolynomial (CharZeroDerivationRankGermData g M) L // ρ Q ≠ 0},
          {z | mvPolynomialEval_3 s τ' σ ε Q.1 z = 0} := by ext z; simp
    rw [hsetImpl]
    exact measure_iUnion_null fun Q =>
      evalIdentity_297 (hV Q.1) (valueNeZero_320 hkerImpl Q.2)
  filter_upwards [hgood] with z hz
  exact mulIdentity_904 hM hkerImpl hV m m' e hform hz

end Arithmetic.AbelianHeights
