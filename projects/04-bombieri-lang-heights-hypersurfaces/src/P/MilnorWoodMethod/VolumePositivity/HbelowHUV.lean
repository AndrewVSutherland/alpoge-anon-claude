import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X]

private lemma isEvenlyCoveredToIsEvenlyCovered {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

private lemma freeSubmodule (hl : ModelCondition) (elimInProof_171 : TopologicalSpaceSpaceCondition_9) {m d : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X m} {y : X → Space (d + 2)}
    {κ : X → ℝ} (hU : U.MvPolynomialEvalCondition) (hy : U.ContinuousInjectiveCondition y) (hκ : U.IsHomogeneousEvalCondition y κ) (v : ℤ × ℤ × ℤ) :
    U.ContinuousOnClosedBallCondition (U.gramEqDet y κ v) := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.detIdentityZeroLeOne m X U hU
  have hψ := (elimInProof_171 m d X U y hU hy).1
  obtain ⟨c, hc⟩ := hκ.free
  have transcendentalAlgebraMap_9 : ∀ B, U.LinearIndependentCondition B → U.ContinuousOnClosedBallCondition B := fun B hB => Submodule.subset_span hB
  have hOneLeMul_8 : U.ContinuousOnClosedBallCondition κ := by
    have : κ = (κ + (c : ℝ) • U.α) - (c : ℝ) • U.α := by abel
    rw [this]
    exact Submodule.sub_mem _ (transcendentalAlgebraMap_9 _ hc) (Submodule.smul_mem _ _ (transcendentalAlgebraMap_9 _ hα))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (transcendentalAlgebraMap_9 _ hα))
    (Submodule.smul_mem _ _ (transcendentalAlgebraMap_9 _ hψ))) (Submodule.smul_mem _ _ hOneLeMul_8)

private lemma detIdentityIdentity_9 (hl : ModelCondition) {m : ℕ} {U V : SpaceMvPolynomialIsCoveringMapOnData X m} {J : X → ℂ} (hU : U.IsConnectedCondition)
    (hUV : U.CoeffCondition_4 V J) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) {h : X → ℂ} (hh : h ∈ V.isBoundedAtImInftyGtModularForm (φ - V.α)) :
    ∃ σ : Fin (m + 1) → X → ℂ, (∀ i, σ i ∈ U.isBoundedAtImInftyGtModularForm φ) ∧ ∀ x ∈ V.Ω, sNeMass σ x = ‖h x‖ ^ 2 * (1 + detIdentity (V.p x)) := by
  obtain ⟨t2SpaceInProof_4, hzeroImpl, C, hC⟩ := hh
  have hContDiffEqContDiffId : ∀ x, 0 ≤ detIdentity (V.p x) := fun x => Finset.sum_nonneg fun j _ => by positivity
  have hexpImpl : ∀ x, Real.exp (V.α x) = 1 + detIdentity (V.p x) := fun x => by
    unfold SpaceMvPolynomialIsCoveringMapOnData.α
    rw [Real.exp_log]
    linarith [hContDiffEqContDiffId x]
  have hmainImpl : ∀ x ∈ V.Ω, ‖h x‖ ^ 2 * (1 + detIdentity (V.p x)) ≤ C * Real.exp (φ x) := by
    intro x hx
    have h1 := hC x hx
    rw [← hexpImpl, show φ x = (φ - V.α) x + V.α x by simp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hcoord : ∀ i : Fin m, V.OpensDifferentiableAtToMulData fun x => V.p x i := by
    intro i O σ' hσ'
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiable.differentiableOn).congr
      fun ξ hξ => ?_
    simp [(hσ'.2.2 ξ hξ).2]
  let f : Fin (m + 1) → X → ℂ := Fin.cons h (fun i x => h x * V.p x i)
  have rEqZero : f 0 = h := rfl
  have hfsImpl : ∀ i : Fin m, f i.succ = fun x => h x * V.p x i := fun i => rfl
  have hfb : ∀ i, ∀ x ∈ V.Ω, ‖f i x‖ ^ 2 ≤ ‖h x‖ ^ 2 * (1 + detIdentity (V.p x)) := by
    intro i x hx
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [rEqZero]
      nlinarith [hContDiffEqContDiffId x, sq_nonneg ‖h x‖]
    · rw [hfsImpl, norm_mul, mul_pow]
      have hj : ‖V.p x j‖ ^ 2 ≤ detIdentity (V.p x) :=
        Finset.single_le_sum (f := fun j => ‖V.p x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hSubsetAdjoinIdentity_2 : ∀ i, f i ∈ V.isBoundedAtImInftyGtModularForm φ := by
    intro i
    refine ⟨?_, ?_, C, fun x hx => (hfb i x hx).trans (hmainImpl x hx)⟩
    · refine Fin.cases t2SpaceInProof_4 (fun j => ?_) i
      rw [hfsImpl]
      intro O σ' hσ'
      exact (t2SpaceInProof_4 O σ' hσ').mul (hcoord j O σ' hσ')
    · intro x hx
      refine Fin.cases (hzeroImpl x hx) (fun j => ?_) i
      simp [hfsImpl, hzeroImpl x hx]
  have fIdentity := fun i => (((hl.change m X U V J hU hUV).2.2.2 X id 1 (isEvenlyCoveredToIsEvenlyCovered U)).2.2.2.2 φ hφ).2.1 (f i)
    (hSubsetAdjoinIdentity_2 i)
  choose σ hσ fIdentity_67 using fIdentity
  refine ⟨σ, fun i => hσ i, fun x hx => ?_⟩
  have hOneLeAlgebraMap : ∀ i, σ i x = f i x := fun i => fIdentity_67 i hx
  simp only [sNeMass, detIdentity, hOneLeAlgebraMap, Fin.sum_univ_succ, rEqZero, hfsImpl, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

private lemma valueNeZero_193 (hl : ModelCondition) {m : ℕ} {V T : SpaceMvPolynomialIsCoveringMapOnData X m} {J : X → ℂ} (hV : V.IsConnectedCondition)
    (hNormLeT_2 : V.CoeffCondition_4 T J) {h : X → ℂ} (hh : V.OpensDifferentiableAtToMulData h) (hx : ∃ x ∈ V.Ω, h x ≠ 0) : ∃ x ∈ T.Ω, h x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, hidImpl, -⟩ := hl.fderivIdentity_2 m X V hV.1
  obtain ⟨k, hk, hTopologicalSpaceIsOpenBiUnion, -⟩ := hNormLeT_2.2.2.1
  obtain ⟨x₀, hx₀⟩ := hNormLeT_2.2.1
  rw [hTopologicalSpaceIsOpenBiUnion] at hx₀ ⊢
  obtain ⟨hMemFilterIdentity_2, hHUV_19⟩ := hx₀
  have hdenseImpl := (hidImpl hV.2.isPreconnected h hh hx).1 hMemFilterIdentity_2
  have realInProof_40 : ContinuousWithinAt k V.Ω x₀ := hcont k hk.1 x₀ hMemFilterIdentity_2
  have hmem : k ⁻¹' {0}ᶜ ∈ 𝓝[V.Ω] x₀ :=
    realInProof_40.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds hHUV_19)
  obtain ⟨t, ht, htsImpl⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨y, hytImpl, hyV, hy⟩ := mem_closure_iff_nhds.1 hdenseImpl t ht
  exact ⟨y, ⟨hyV, htsImpl ⟨hytImpl, hyV⟩⟩, hy⟩

private lemma gNeZero {m l : ℕ} {T : SpaceMvPolynomialIsCoveringMapOnData X m} {h q : X → ℂ} (hh : T.OpensDifferentiableAtToMulData h) (hq : T.OpensDifferentiableAtToMulData q)
    (hq0Impl : ∀ x ∈ T.Ω, q x ≠ 0) {ψ : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ T.Ω, ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x)) (hx : ∃ x ∈ T.Ω, h x ≠ 0) :
    ∃ g ∈ T.isBoundedAtImInftyGtModularForm ψ, g ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, hHUV_13⟩ := hx
  refine ⟨fun x => if x ∈ T.Ω then h x * (q x)⁻¹ ^ l else 0, ⟨?_, ?_, K, ?_⟩, ?_⟩
  · intro O σ hσ
    have hd : DifferentiableOn ℂ (fun ξ => h (σ ξ) * (q (σ ξ))⁻¹ ^ l) O :=
      (hh O σ hσ).mul (((hq O σ hσ).inv fun ξ hξ => hq0Impl _ (hσ.2.2 ξ hξ).1).pow l)
    refine hd.congr fun ξ hξ => ?_
    simp [Function.comp, (hσ.2.2 ξ hξ).1]
  · intro x hx
    simp [hx]
  · intro x hxTImpl
    have hQ : 0 < (‖q x‖ ^ 2) ^ l := pow_pos (pow_pos (norm_pos_iff.2 (hq0Impl x hxTImpl)) 2) l
    have e : ‖h x * (q x)⁻¹ ^ l‖ ^ 2 = ‖h x‖ ^ 2 / (‖q x‖ ^ 2) ^ l := by
      rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      ring
    simp only [hxTImpl, ite_true]
    rw [e, div_le_iff₀ hQ]
    calc ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x) := hb x hxTImpl
      _ = K * Real.exp (ψ x) * (‖q x‖ ^ 2) ^ l := by ring
  · intro h0
    have := congrFun h0 x₀
    simp [hx₀, hHUV_13, hq0Impl x₀ hx₀] at this

private lemma aLeMax {l c : ℕ} (hl : 0 < l) {a s u w q t C C₂ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h₁ : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) ≤ C * w)
    (h₂ : w * (1 + u) ≤ C₂ * (q * (1 + t))) :
    a ≤ (max C 0 * max C₂ 0) ^ l * q ^ l *
      Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) := by
  have hA : 0 ≤ a * (1 + s) := mul_nonneg ha (by linarith)
  have hUnitsGt : Real.exp (Real.log (1 + u)) = 1 + u := Real.exp_log (by linarith)
  have h1s : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log (by linarith)
  have h1t : Real.exp (Real.log (1 + t)) = 1 + t := Real.exp_log (by linarith)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hR : 0 ≤ (a * (1 + s)) ^ (l : ℝ)⁻¹ := Real.rpow_nonneg hA _
  have h3 : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) ≤
      max C 0 * max C₂ 0 * (q * (1 + t)) := by
    have e : Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) = Real.exp (c * Real.log (1 + u)) * (1 + u) := by
      rw [add_mul, one_mul, Real.exp_add, hUnitsGt]
    rw [e, ← mul_assoc]
    calc (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) * (1 + u)
        ≤ (max C 0 * w) * (1 + u) :=
          mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
            (by linarith)
      _ = max C 0 * (w * (1 + u)) := by ring
      _ ≤ max C 0 * (max C₂ 0 * (q * (1 + t))) :=
          mul_le_mul_of_nonneg_left
            (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hq (by linarith)))) hC
      _ = max C 0 * max C₂ 0 * (q * (1 + t)) := by ring
  have h4 := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) h3 l
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by omega), ← Real.exp_nat_mul] at h4
  have hE : 0 < Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have eRImpl : Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) =
      (1 + t) ^ l / (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s)) := by
    rw [show (l : ℝ) * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s) =
        l * Real.log (1 + t) - (l * ((c + 1 : ℝ) * Real.log (1 + u)) + Real.log (1 + s)) by ring,
      Real.exp_sub, Real.exp_add, h1s, Real.exp_nat_mul, h1t]
  rw [eRImpl, ← mul_div_assoc, le_div_iff₀ hE]
  calc a * (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s))
      = a * (1 + s) * Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) := by ring
    _ ≤ (max C 0 * max C₂ 0 * (q * (1 + t))) ^ l := h4
    _ = (max C 0 * max C₂ 0) ^ l * q ^ l * (1 + t) ^ l := by
      rw [mul_pow (max C 0 * max C₂ 0), mul_pow q, ← mul_assoc]

private lemma hcardFderivIdentityEq (hl : ModelCondition) {n : ℕ} {V W : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hV : V.MvPolynomialEvalCondition) (hW : W.MvPolynomialEvalCondition)
    (hp : W.p = V.p) (mvPowerSeriesPderiv : W.Ω ⊆ V.Ω) (hNeInProof : V.Ω.Nonempty) (hdegImpl : W.asIdealEqP = V.asIdealEqP) {φ : X → ℝ}
    (hφ : V.ContinuousOnClosedBallCondition φ) : W.sSupEvalIdentity φ = V.sSupEvalIdentity φ := by
  have hpos : 1 ≤ V.asIdealEqP := by
    obtain ⟨x, hx⟩ := hNeInProof
    have hcard := (hl.fderivIdentity_2 (n + 1) X V hV).2.1 (V.p x) (hV.2.1 x hx)
    have hfin : (V.detLogIff (V.p x)).Finite := hV.2.2.2 _
    have hmem : x ∈ V.detLogIff (V.p x) := ⟨hx, rfl⟩
    rw [← hcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨x, hmem⟩).ne'
  have logHeightLeFinrank : ∀ᶠ L in evalIdentity_9 n, (W.aevalNeIdeal L).transcendentalEqFinrank φ = (V.aevalNeIdeal L).transcendentalEqFinrank φ := by
    filter_upwards [(hl.line n).2.2.2.2.2 X V hV, (hl.line n).2.2.2.2.2 X W hW] with L hBoundaryEqCanonicalHeights subringMembership_2
    obtain ⟨hCV, hHUV_10, -, -, -, hHUV_14, -, -⟩ := hBoundaryEqCanonicalHeights
    obtain ⟨smoothCurve_4, hSubringMembership_4, -⟩ := subringMembership_2
    obtain ⟨a, c, hac⟩ := ((hl.degree X (V.aevalNeIdeal L) hCV).2.2.2.2 φ (hHUV_14 φ hφ)).1
    refine (hl.degree X (W.aevalNeIdeal L) smoothCurve_4).1 φ _ ⟨a, c, fun s hs hsa => ?_⟩
    have hsub : (W.aevalNeIdeal L).detLogIff s ⊆ (V.aevalNeIdeal L).detLogIff s := by
      rintro x ⟨⟨hxW, hxL⟩, hxs⟩
      refine ⟨⟨mvPowerSeriesPderiv hxW, ?_⟩, ?_⟩
      · rw [hp] at hxL; exact hxL
      · simp only [SpaceMvPolynomialIsCoveringMapOnData.aevalNeIdeal, Set.mem_preimage, Set.mem_singleton_iff] at hxs ⊢
        rw [← hp]; exact hxs
    have hCardEqCardImageLe_3 := (hl.fderivIdentity_2 1 X (W.aevalNeIdeal L) smoothCurve_4).2.1 s hs
    have hne' : ((W.aevalNeIdeal L).detLogIff s).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [hCardEqCardImageLe_3, hSubringMembership_4, hdegImpl]; omega
    obtain ⟨z, hz⟩ := hne'
    have hzV := hsub hz
    have hValuationEqOne_4 : MvPolynomial.eval s (V.aevalNeIdeal L).Δ ≠ 0 := by
      have h1 := hCV.2.1 z hzV.1
      have h2 : (V.aevalNeIdeal L).p z = s := hzV.2
      rwa [h2] at h1
    have hCardEqCardImageLe := (hl.fderivIdentity_2 1 X (V.aevalNeIdeal L) hCV).2.1 s hValuationEqOne_4
    have heq : (W.aevalNeIdeal L).detLogIff s = (V.aevalNeIdeal L).detLogIff s :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hCardEqCardImageLe_3, hCardEqCardImageLe, hSubringMembership_4, hHUV_10, hdegImpl]) (hCV.2.2.2 s)
    rw [heq]
    exact hac s hValuationEqOne_4 hsa
  unfold SpaceMvPolynomialIsCoveringMapOnData.sSupEvalIdentity
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    filter_upwards [hb, logHeightLeFinrank] with L h1 h2
    rw [← h2]; exact h1
  · intro hb
    filter_upwards [hb, logHeightLeFinrank] with L h1 h2
    rw [h2]; exact h1

theorem hbelowHUV : ModelConditionCondition_19 := by
  intro hl hClosureEqBy _ hvc hsecImpl hsbImpl logHeightLeFinrank groupInProof_3 elimInProof_171 n d X _ U y κ hD
  obtain ⟨hSizeNonneg, -, hy, -, hcan⟩ := hD
  have hUs := hSizeNonneg.1
  obtain ⟨c₀, hex⟩ := hcan.exact
  refine ⟨c₀ + 1, fun v V' l hAlgebraMapNeZero hbelow => ?_⟩
  obtain ⟨⟨J', hUV'⟩, h', hh', hExpEqMulPos⟩ := hbelow
  have hCombIdentity := freeSubmodule hl elimInProof_171 hUs hy hcan v
  obtain ⟨-, -, -, -, -, -, hXIdentity_5, -, htc⟩ := hl.detIdentityZeroLeOne (n + 1) X U hUs
  have hSubmoduleIdentity_75 : ∀ {W : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {B}, W.LinearIndependentCondition B → W.ContinuousOnClosedBallCondition B := fun hB => Submodule.subset_span hB
  have hSubmoduleIdentity_118 : U.ContinuousOnClosedBallCondition ((l : ℝ) • U.gramEqDet y κ v) := Submodule.smul_mem _ _ hCombIdentity
  obtain ⟨hHUV_16, hHUV_18, hHUV_15, -⟩ := hl.change (n + 1) X U V' J' hSizeNonneg hUV'
  obtain ⟨σ, hσ, hOneLeAlgebraMap⟩ := detIdentityIdentity_9 hl hSizeNonneg hUV' (htc _ hSubmoduleIdentity_118).1 hh'
  obtain ⟨C, hC⟩ := hex v l (n + 2) σ hAlgebraMapNeZero hσ
  have hφ₀ : U.ContinuousOnClosedBallCondition (U.gramEqDet y κ v + (c₀ : ℝ) • U.α) :=
    Submodule.add_mem _ hCombIdentity (Submodule.smul_mem _ _ (hSubmoduleIdentity_75 hXIdentity_5))
  obtain ⟨r, W, hW, hsizeInProof_2⟩ := (logHeightLeFinrank (n + 1) X U _ hUs hφ₀).2
  have hdom : ∀ x ∈ U.Ω, sNeMass σ x ^ (l : ℝ)⁻¹ * Real.exp (c₀ * U.α x) ≤ C * sNeMass W x := by
    intro x hx
    obtain ⟨f, hf, hfb, hfx⟩ := hC x hx
    exact hfx.trans (hsizeInProof_2 f C hf (fun z hz => by simpa using hfb z hz) x hx)
  have hHhIdentity : ∀ x ∉ V'.Ω, h' x = 0 := hh'.2.1
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hExpEqMulPos
  have hByIdentity_168 : x₁ ∈ V'.Ω := by
    by_contra hx
    exact hx₁ (hHhIdentity x₁ hx)
  obtain ⟨k', -, hHhHV, -⟩ := hUV'.2.2.1
  have hLeTransIdentity_59 : V'.Ω ⊆ U.Ω := fun x hx => by rw [hHhHV] at hx; exact hx.1
  have hPolynomialGtAlgebraMap : W ≠ 0 := by
    rintro rfl
    have h1 := hdom x₁ (hLeTransIdentity_59 hByIdentity_168)
    have hSqrtEqMulNonneg : sNeMass (0 : Fin r → X → ℂ) x₁ = 0 := by simp [sNeMass, detIdentity]
    rw [hSqrtEqMulNonneg, mul_zero, hOneLeAlgebraMap x₁ hByIdentity_168] at h1
    have hpos : 0 < ‖h' x₁‖ ^ 2 * (1 + detIdentity (V'.p x₁)) := by
      have : 0 ≤ detIdentity (V'.p x₁) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 < ‖h' x₁‖ := norm_pos_iff.2 hx₁
      positivity
    have := mul_pos (Real.rpow_pos_of_pos hpos (l : ℝ)⁻¹) (Real.exp_pos (c₀ * U.α x₁))
    linarith
  obtain ⟨V, hM, C₂, hHUV_11, hHUV_12, hMb⟩ := groupInProof_3 (n + 1) r X U _ W hSizeNonneg hφ₀ hW hPolynomialGtAlgebraMap
  have hAddIdentity_454 : U.gramEqDet y κ v + (c₀ : ℝ) • U.α + U.α = U.gramEqDet y κ (v + (((c₀ + 1 : ℕ) : ℤ), 0, 0)) := by
    funext x
    simp only [SpaceMvPolynomialIsCoveringMapOnData.gramEqDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  rw [hAddIdentity_454] at hHUV_11
  refine ⟨V, hHUV_11, ?_⟩
  obtain ⟨⟨J, hUV⟩, -⟩ := hHUV_11
  obtain ⟨hVv, hHVspanSizeDim, -, -⟩ := hl.change (n + 1) X U V J hSizeNonneg hUV
  obtain ⟨T, I, I', hPowEqPolynomial, hNormLeT_2, hHUV_17⟩ := hClosureEqBy (n + 1) X U V V' J J' hSizeNonneg hUV hUV'
  obtain ⟨hTvImpl, hHUV_23, hDerivInProof_2, -⟩ := hl.change (n + 1) X V T I hVv hNormLeT_2
  obtain ⟨-, -, hHUV_20, -⟩ := hl.change (n + 1) X V' T I' hHUV_16 hHUV_17
  obtain ⟨T₂, I₂, -, hHUV_24, hPowEqPowLePowRight_45, -⟩ := hClosureEqBy (n + 1) X V' T T I' I' hHUV_16 hHUV_17 hHUV_17
  obtain ⟨hHUV_22, -, -, -⟩ := hl.change (n + 1) X T T₂ I₂ hTvImpl hPowEqPowLePowRight_45
  have hsub : ∀ {A B : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {K : X → ℂ}, A.CoeffCondition_4 B K → B.Ω ⊆ A.Ω := by
    intro A B K hAB x hx
    obtain ⟨k, -, hk, -⟩ := hAB.2.2.1
    rw [hk] at hx
    exact hx.1
  have hHUV_9 : T₂.Ω ⊆ T.Ω := hsub hPowEqPowLePowRight_45
  have dvdRefl : T.Ω ⊆ V.Ω := hsub hNormLeT_2
  have hHUV : T.Ω ⊆ V'.Ω := hsub hHUV_17
  have hVU : V.Ω ⊆ U.Ω := hsub hUV
  set c : ℕ := c₀ + 1 with hc
  set φ : X → ℝ := V.α - (c : ℝ) • U.α with hφ
  have hByIdentity_11 : V.LinearIndependentCondition V.α := by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.detIdentityZeroLeOne (n + 1) X V hVv.1
    exact h
  have hSubmoduleIdentity_7 : T.ContinuousOnClosedBallCondition φ := Submodule.sub_mem _ (hSubmoduleIdentity_75 (hHUV_23 _ hByIdentity_11))
    (Submodule.smul_mem _ _ (hSubmoduleIdentity_75 (hHUV_23 _ (hHVspanSizeDim _ hXIdentity_5))))
  have hHUV_7 : T.LinearIndependentCondition U.α := hHUV_23 _ (hHVspanSizeDim _ hXIdentity_5)
  have hHUV_5 : T₂.α = V'.α := by
    funext x
    simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hHUV_24]
  have hByIdentity_60 : V'.MvPolynomialEvalCondition_3 h' := by
    have hSubIdentity_26 : V'.ContinuousOnClosedBallCondition ((l : ℝ) • U.gramEqDet y κ v - V'.α) :=
      Submodule.sub_mem _ (hHUV_15 _ hSubmoduleIdentity_118) (hSubmoduleIdentity_75 (by
        obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.detIdentityZeroLeOne (n + 1) X V' hHUV_16.1
        exact h))
    exact ((hl.sliceInProof (n + 1) X V' hHUV_16.1).2 _ hSubIdentity_26).2.2.1 h' (Or.inr hh')
  have hHUV_6 : T.MvPolynomialEvalCondition_3 h' := hHUV_17.2.2.2.1 h' hByIdentity_60
  have hHUV_2 : T₂.MvPolynomialEvalCondition_3 h' := hPowEqPowLePowRight_45.2.2.2.1 h' hHUV_6
  have hHUV_3 : T₂.MvPolynomialEvalCondition_3 hM := hPowEqPowLePowRight_45.2.2.2.1 _ (hNormLeT_2.2.2.2.1 _ (hUV.2.2.2.1 _ hHUV_12))
  obtain ⟨x₂, hx₂, hFactorialIdentity_4⟩ := valueNeZero_193 hl hHUV_16 hHUV_17 hByIdentity_60.1 ⟨x₁, hByIdentity_168, hx₁⟩
  obtain ⟨x₃, hx₃, hHUV_21⟩ := valueNeZero_193 hl hTvImpl hPowEqPowLePowRight_45 hHUV_6.1 ⟨x₂, hx₂, hFactorialIdentity_4⟩
  have hbound : ∀ x ∈ T₂.Ω, ‖h' x‖ ^ 2 ≤ (max C 0 * max C₂ 0) ^ l * (‖hM x‖ ^ 2) ^ l *
      Real.exp (((l : ℝ) • φ - T₂.α) x) := by
    intro x hx
    have hxTImpl := hHUV_9 hx
    have hxV := dvdRefl hxTImpl
    have hxVImpl := hHUV hxTImpl
    have hxU := hVU hxV
    have h1 := hdom x hxU
    rw [hOneLeAlgebraMap x hxVImpl] at h1
    have h2 := (hMb x hxV).2
    have hn : ∀ {k : ℕ} (z : Fin k → ℂ), 0 ≤ detIdentity z := fun z => Finset.sum_nonneg fun i _ => by positivity
    have h1Impl : (‖h' x‖ ^ 2 * (1 + detIdentity (V'.p x))) ^ (l : ℝ)⁻¹ * Real.exp (c₀ * Real.log (1 + detIdentity (U.p x))) ≤
        C * sNeMass W x := h1
    have key := aLeMax (c := c₀) (a := ‖h' x‖ ^ 2) (s := detIdentity (V'.p x)) (u := detIdentity (U.p x)) (w := sNeMass W x)
      (q := ‖hM x‖ ^ 2) (t := detIdentity (V.p x)) hAlgebraMapNeZero (sq_nonneg _) (hn _) (hn _) (hn _) (sq_nonneg _) (hn _) h1Impl h2
    convert key using 3
    simp only [hφ, hHUV_5, hc, SpaceMvPolynomialIsCoveringMapOnData.α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hg, hg0⟩ := gNeZero hHUV_2.1 hHUV_3.1
    (fun x hx => ((hMb x (dvdRefl (hHUV_9 hx))).1)) hbound ⟨x₃, hx₃, hHUV_21⟩
  have hBelowIdentity_2 : T.BelowInProof T₂ ((l : ℝ) • φ) := ⟨⟨I₂, hPowEqPowLePowRight_45⟩, g, hg, hg0⟩
  have integerInProof_23 : (0 : ℝ) < l := by exact_mod_cast hAlgebraMapNeZero
  have hHUV_4 := hsbImpl n X T T₂ φ U.α l (c : ℝ) hTvImpl hSubmoduleIdentity_7 hHUV_7 integerInProof_23 hBelowIdentity_2
  have hφc : φ + (c : ℝ) • U.α = V.α := by simp [hφ]
  rw [hφc] at hHUV_4
  have hα' : V'.ContinuousOnClosedBallCondition V'.α := hSubmoduleIdentity_75 (by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.detIdentityZeroLeOne (n + 1) X V' hHUV_16.1
    exact h)
  have hHUV_8 : T₂.asIdealEqP = V'.asIdealEqP := by
    have e1 := (hsecImpl n X T₂ hHUV_22).2.1
    have e2 := (hsecImpl n X V' hHUV_16).2.1
    have e3Impl := (hvc n X T T₂ I₂ V'.α hTvImpl hPowEqPowLePowRight_45 (hHUV_20 _ hα')).1
    have e4 := (hvc n X V' T I' V'.α hHUV_16 hHUV_17 hα').1
    rw [hHUV_5] at e1
    exact_mod_cast e1.symm.trans (e3Impl.trans (e4.trans e2))
  have hNatDegreeMapOfLeadingCoeffNeZero : T₂.sSupEvalIdentity U.α = V'.sSupEvalIdentity U.α :=
    hcardFderivIdentityEq hl hHUV_16.1 hHUV_22.1 hHUV_24 (hHUV_9.trans hHUV) hUV'.2.1 hHUV_8 (hSubmoduleIdentity_75 (hHUV_18 _ hXIdentity_5))
  have e5 := (hvc n X V T I V.α hVv hNormLeT_2 (hSubmoduleIdentity_75 hByIdentity_11)).1
  have e6 := (hsecImpl n X V hVv).2.1
  rw [hHUV_8, hNatDegreeMapOfLeadingCoeffNeZero, e5, e6] at hHUV_4
  exact hHUV_4

end Arithmetic.MilnorWood.VolumePositivity
