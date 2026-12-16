import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

variable {N n : ℕ}

private lemma fderivIdentity_18 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    fderivInProof (fun z => f z + a * h z) y v = fderivInProof f y v + a * fderivInProof h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hh1Impl : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, hh1Impl] with z hfz botInProof_2
    rw [fderiv_fun_add hfz (botInProof_2.const_mul a), fderiv_const_mul botInProof_2]
  have hdfImpl : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDenLeH : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDifferentiableAtEqConstSmul : DifferentiableAt ℝ (fun z => a • fderiv ℝ h z) y := hDenLeH.const_smul a
  unfold fderivInProof
  rw [heq.fderiv_eq, fderiv_fun_add hdfImpl hDifferentiableAtEqConstSmul, fderiv_fun_const_smul hDenLeH]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma unfoldFderivEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : fderivInProof f y v = fderivInProof h y v := by
  unfold fderivInProof
  rw [hfh.fderiv.fderiv_eq]

private lemma fderivIdentity_8 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    fderivInProof (fun z => f z + b) y v = fderivInProof f y v := by
  unfold fderivInProof
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma contDiffSpace {k : ℕ} : ContDiff ℝ ∞ (cardEqT : (Fin k → Space N) → ℝ) := by
  have hE : ∀ a b : Fin k, ContDiff ℝ ∞ fun B : Fin k → Space N => star (B a) ⬝ᵥ B b := by
    intro a b
    simp only [dotProduct]
    refine ContDiff.sum fun i _ => ?_
    refine ContDiff.mul ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun B : Fin k → Space N => B a i :=
        (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Space N) a)
      exact (Complex.conjCLE.contDiff).comp h1
    · exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Space N) b)
  have hdetImpl : ContDiff ℝ ∞ fun B : Fin k → Space N => (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => ?_
    refine ContDiff.const_smul _ ?_
    exact contDiff_prod fun i _ => hE _ _
  exact Complex.reCLM.contDiff.comp hdetImpl

private lemma contDiffGt : ContDiff ℝ ∞ (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma analyticAtSpace {χ : Space n → Space N} {U : Set (Space n)} (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) {t : Space n} (ht : t ∈ U) : AnalyticAt ℂ (spaceInProof χ) t := by
  rw [show spaceInProof χ = fun x i => spaceInProof χ x i from rfl, analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [spaceInProof] using hχ t ht
  · have h1 : AnalyticAt ℂ (fderiv ℂ χ) t := hχ.fderiv_of_isOpen hU t ht
    have h2 : AnalyticAt ℂ (fun x => (ContinuousLinearMap.apply ℂ (Space N) (tendstoGtAtTop_3 j)) (fderiv ℂ χ x)) t :=
      (ContinuousLinearMap.apply ℂ (Space N) (tendstoGtAtTop_3 j)).analyticAt _ |>.comp h1
    simpa [spaceInProof] using h2

private lemma logEqZero_2 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : AnalyticAt ℂ g y) (hy : g y ≠ 0) (v : E) :
    fderivInProof (fun z => Real.log (‖g z‖ ^ 2)) y v = 0 := by
  set G : E → Space 1 := fun z _ => g z with hGdef
  have hAnalyticAtEqAnalyticOnNhd : AnalyticAt ℂ G y := analyticAt_pi_iff.2 fun _ => hg
  have hNeInProof : G y ≠ 0 := fun h => hy (congrFun h 0)
  have hContDiffEqContDiffId : ContDiff ℝ 2 (detIdentity : Space 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : detIdentity (G y) ≠ 0 := by simp [detIdentity, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (detIdentity x)) (G y) := hContDiffEqContDiffId.contDiffAt.log hpos
  have hfunImpl : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : Space 1 => Real.log (detIdentity x)) ∘ G := by
    funext z; simp [detIdentity, G]
  rw [hfunImpl, hL.2.1 E (Space 1) (fun x => Real.log (detIdentity x)) G y v hcd hAnalyticAtEqAnalyticOnNhd, ((hG 1 0).2 (G y) hNeInProof).2 _ |>.1]
  simp only [measurableEqCons, detIdentity, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring

private lemma consSpace (hG : DepLamAllDepData) (C : Cone N n) {y : Space N} (D : Space n →L[ℂ] Space N)
    (hfr : C.OrthonormalCondition y (Fin.cons y fun j => D (tendstoGtAtTop_3 j))) (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.OrthonormalCondition y (Fin.cons y fun j => D (M j)) ∧
      cardEqT (Fin.cons y fun j => D (M j) : Fin (n + 1) → Space N) =
        ‖M.det‖ ^ 2 * cardEqT (Fin.cons y fun j => D (tendstoGtAtTop_3 j) : Fin (n + 1) → Space N) := by
  set B : Fin (n + 1) → Space N := Fin.cons y fun j => D (tendstoGtAtTop_3 j) with hB
  have hclosedInProof_2 : ∀ i, D (M i) = ∑ k, M i k • D (tendstoGtAtTop_3 k) := by
    intro i
    have : M i = ∑ k, M i k • tendstoGtAtTop_3 k := by
      ext l
      simp [tendstoGtAtTop_3, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have hCombIdentity : (Fin.cons y fun j => D (M j) : Fin (n + 1) → Space N) = fun a => ∑ b, M' a b • B b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', B, Fin.sum_univ_succ]
    · simp [M', B, Fin.sum_univ_succ, hclosedInProof_2]
  have hdetImpl : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, hlinImpl⟩ := (hG N (n + 1)).1 B
  have transvectionInProof_6 : cardEqT (Fin.cons y fun j => D (M j) : Fin (n + 1) → Space N) = ‖M.det‖ ^ 2 * cardEqT B := by
    rw [hCombIdentity, hlinImpl M', hdetImpl]
  refine ⟨⟨hfr.1, fun a => ?_, ?_⟩, transvectionInProof_6⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa [B] using hfr.2.1 0
    · intro j
      simp only [Fin.cons_succ, hclosedInProof_2, dotProduct_sum, dotProduct_smul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : C.EqnCondition y (D (tendstoGtAtTop_3 k)) := by simpa [B] using hfr.2.1 k.succ
      simp [hk j]
  · have hB0 : 0 < cardEqT B := hpos.2 hfr.2.2
    have hM0Impl : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG N (n + 1)).1 _).2.1.1 (by rw [transvectionInProof_6]; positivity)

private lemma csInfLeLe {C : ConeSpaceToConeEqnData N n} {δ D : ℝ} {z : Space N} (hD : ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ z)
    {φ : Space N → ℝ} (hφ : C.PtsCondition_2 δ φ) : C.sInfPtsCondition δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma leCsInfLe (hS : PtsCondition_3) {C : ConeSpaceToConeEqnData N n} {δ D : ℝ} (hn : 0 < n) {z : Space N}
    (hD : ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ z) : -D ≤ C.sInfPtsCondition δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma ptsConditionLtAdd (hS : PtsCondition_3) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} (hn : 0 < n) (z : Space N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.PtsCondition_2 δ φ ∧ φ z < C.sInfPtsCondition δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.PtsCondition_2 δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩

private def logSpaceInProof_2 (δ : ℝ) (χ : Space n → Space N) (g : Space n → ℂ) (s : Space n) : ℝ :=
  (1 + δ) * Real.log (cardEqT (spaceInProof χ s)) - (n + 1 - δ) * Real.log (detIdentity (χ s)) - (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma contDiffAtLogSpace (hG : DepLamAllDepData) {C : Cone N n} {δ : ℝ} {U : Set (Space n)}
    {χ : Space n → Space N} {g : Space n → ℂ} (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U)
    (hg : AnalyticOnNhd ℂ g U) {s : Space n} (hs : s ∈ U) (hfr : C.OrthonormalCondition (χ s) (spaceInProof χ s)) (hgs : g s ≠ 0) :
    ContDiffAt ℝ ∞ (logSpaceInProof_2 δ χ g) s := by
  have hJImpl : ContDiffAt ℝ ∞ (spaceInProof χ) s :=
    ((analyticAtSpace hU hχ hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hMaxEqAdd : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have transvectionInProof_6 : 0 < cardEqT (spaceInProof χ s) := ((hG N (n + 1)).1 _).2.1.2 hfr.2.2
  have hy : χ s ≠ 0 := hfr.1.1
  have hContDiffEqContDiffId : 0 < detIdentity (χ s) := by
    unfold detIdentity
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
  unfold logSpaceInProof_2
  refine ((contDiffAt_const.mul ((contDiffSpace.contDiffAt.comp s hJImpl).log transvectionInProof_6.ne')).sub
    (contDiffAt_const.mul ((contDiffGt.contDiffAt.comp s hX).log hContDiffEqContDiffId.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s hMaxEqAdd).log (by simp [hgs])))

private lemma fderivIdentity_121 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {U : Set (Space n)}
    {χ : Space n → Space N} {g : Space n → ℂ} (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U)
    (hg : AnalyticOnNhd ℂ g U) (hfr : ∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ g t ≠ 0)
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {ψ' : Space n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : Space n}
    (ht₀ : t₀ ∈ U) (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + logSpaceInProof_2 δ χ g s = ψ' s) (v : Space n) :
    C.natDegreeIdentity δ φ (χ t₀) (fderiv ℂ χ t₀ v) = fderivInProof ψ' t₀ v := by
  set L : ℂ → Space n := fun ζ => t₀ + ζ • v with hLdef
  have hAnalyticAtEqAnalyticAtConst : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hL0Impl : L 0 = t₀ := by simp [hLdef]
  have hDifferentiableOnStrictBound : HasDerivAt L v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t₀
    rw [one_smul] at h
    exact h
  have hBlockTriangularEqBy : Tendsto L (𝓝 0) (𝓝 t₀) := by
    have := hAnalyticAtEqAnalyticAtConst.continuousAt.tendsto; rwa [hL0Impl] at this
  have hAnalyticAtEqBy_2 : AnalyticAt ℂ (χ ∘ L) 0 := by
    have := hχ t₀ ht₀; rw [← hL0Impl] at this; exact this.comp hAnalyticAtEqAnalyticAtConst
  have hAlgebraMapIdentity_8 : AnalyticAt ℂ (spaceInProof χ ∘ L) 0 := by
    have := analyticAtSpace hU hχ ht₀; rw [← hL0Impl] at this; exact this.comp hAnalyticAtEqAnalyticAtConst
  have hframes : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.OrthonormalCondition ((χ ∘ L) ζ) ((spaceInProof χ ∘ L) ζ) := by
    filter_upwards [hBlockTriangularEqBy (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, hBallMembership_4⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (spaceInProof χ ∘ L) 0 hAnalyticAtEqBy_2 hAlgebraMapIdentity_8 hframes
  have hClosedBallMembership : (χ ∘ L) 0 = χ t₀ := by simp [hL0Impl]
  have cardInProof_132 : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have hHasFDerivAtEqDifferentiableAt : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (hHasFDerivAtEqDifferentiableAt.comp_hasDerivAt_of_eq 0 hDifferentiableOnStrictBound hL0Impl.symm).deriv
  rw [hClosedBallMembership, cardInProof_132] at hBallMembership_4
  rw [← hBallMembership_4]
  have hloc : (fun ζ => logDetIdentity δ φ ((χ ∘ L) ζ) ((spaceInProof χ ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [hBlockTriangularEqBy heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, logDetIdentity] at hζ ⊢
    unfold logSpaceInProof_2 at hζ
    linarith
  have hGLeSize : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← hL0Impl] at this; exact this.comp hAnalyticAtEqAnalyticAtConst
  have hCastNonnegIdentity_5 : (g ∘ L) 0 ≠ 0 := by simpa [hL0Impl] using (hfr t₀ ht₀).2
  have hContDiffAtIdentity_2 : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (hAnalyticAtEqAnalyticAtConst.contDiffAt.restrict_scalars ℝ)
  have hLogIdentity_3 : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (hGLeSize.contDiffAt.restrict_scalars ℝ)
  rw [unfoldFderivEq hloc, fderivIdentity_18 _ hContDiffAtIdentity_2 hLogIdentity_3, logEqZero_2 hL hG hGLeSize hCastNonnegIdentity_5, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (Space n) ψ' L 0 1 (by rw [hL0Impl]; exact hψ'.contDiffAt.of_le (by norm_num)) hAnalyticAtEqAnalyticAtConst
  rw [hchain, hL0Impl, hDifferentiableOnStrictBound.hasFDerivAt.fderiv]
  simp

private lemma pushNotInProof_33 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition)
    (hS : PtsCondition_3) (cardInProof_125 : SpacePtsCondition) (hE : SpaceAnalyticAtCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {U : Set (Space n)}
    {χ : Space n → Space N} {g : Space n → ℂ} {w : Space n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = logSpaceInProof_2 δ χ g t + C.sInfPtsCondition δ (χ t)) {t₀ : Space n} (ht₀ : t₀ ∈ U) {D c : ℝ}
    (hD : ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ (χ t₀)) (hc : 0 < c)
    (hq : c * (Real.exp D * detIdentity (χ t₀) ^ (n + 1)) ≤ cardEqT (spaceInProof χ t₀)) {ψ : Space n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : MatrixDetCondition_11 c ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨hSelfOfNhdsIdentity, hg₀⟩ := hfr t₀ ht₀
  set y := χ t₀ with hy
  set ψ' : Space n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have hContDiffEqContDiffConst : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : Space n → ℝ := fun s => ψ' s - logSpaceInProof_2 δ χ g s with hΨ
  have hImageEqBy : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact hContDiffEqContDiffConst.contDiffAt.sub (contDiffAtLogSpace hG hU hχ hg hs (hfr s hs).1 (hfr s hs).2)
  obtain ⟨φ', hToPair_4, hToPair_3⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) hSelfOfNhdsIdentity.2.2 hImageEqBy
  have hToPair : Ψ t₀ = C.sInfPtsCondition δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have hSelfOfNhdsIdentity_2 : φ' y = C.sInfPtsCondition δ y := by rw [hToPair_3.self_of_nhds, hToPair]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (hToPair_3.and hmax)
  have logHeightLeFinrank : ∀ᶠ z in 𝓝[C.pts] y, ∀ η > 0, ∃ φ, C.PtsCondition_2 δ φ ∧ φ z < φ' z + η := by
    have hparImpl := ((hC N n C.toCone).2.2 y hSelfOfNhdsIdentity.1).2.2.2.2 χ t₀ (hχ t₀ ht₀) rfl
      (by filter_upwards [hU.mem_nhds ht₀] with s hs using (hfr s hs).1) _ hW
    filter_upwards [hparImpl, self_mem_nhdsWithin] with z hzs hz η hη
    obtain ⟨s, ⟨hsU, hCardEqMulLeMulLeft, hToPair_2⟩, a, rfl⟩ := hzs
    have ha : a ≠ 0 := by rintro rfl; exact hz.1 (zero_smul _ _)
    obtain ⟨φ, hφ, hValuationEqBy_9⟩ := ptsConditionLtAdd hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, hToPair_4.2 a (χ s) ha, hCardEqMulLeMulLeft]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at hToPair_2
    simp only [hΨ, hψ']
    linarith
  have hdetImpl : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨hConsSpaceToCone, hConsSpaceToCone_2⟩ := consSpace hG C.toCone (fderiv ℂ χ t₀) hSelfOfNhdsIdentity M hdetImpl
  have hsup : C.SpaceConsCondition δ φ' y := by
    refine ⟨fun j => fderiv ℂ χ t₀ (M j), hConsSpaceToCone, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + logSpaceInProof_2 δ χ g s = ψ' s := by
        filter_upwards [hToPair_3] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.natDegreeIdentity δ φ' y (fderiv ℂ χ t₀ (M j)) = ∑ j, fderivInProof ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [fderivIdentity_121 hL hG hF hU hχ hg hfr hToPair_4 hContDiffEqContDiffConst ht₀ heq (M j)]
            exact fderivIdentity_8 ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · have hG₀ : 0 < cardEqT (spaceInProof χ t₀) := ((hG N (n + 1)).1 _).2.1.2 hSelfOfNhdsIdentity.2.2
      have hgr : cardEqT (Fin.cons y fun j => fderiv ℂ χ t₀ (M j) : Fin (n + 1) → Space N) =
          ‖M.det‖ ^ 2 * cardEqT (spaceInProof χ t₀) := hConsSpaceToCone_2
      rw [hgr, hSelfOfNhdsIdentity_2]
      have hP : 0 ≤ detIdentity y ^ (n + 1) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have hexpImpl : Real.exp (-C.sInfPtsCondition δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [leCsInfLe hS hn hD])
      have h1 : Real.exp (-C.sInfPtsCondition δ y) * detIdentity y ^ (n + 1) ≤ Real.exp D * detIdentity y ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hexpImpl hP
      have h2 : c * (Real.exp D * detIdentity y ^ (n + 1)) < c * (‖M.det‖ ^ 2 * cardEqT (spaceInProof χ t₀)) := by
        nlinarith
      linarith [lt_of_mul_lt_mul_left h2 hc.le]
  obtain ⟨φ, hφ, hValuationEqBy_9⟩ := cardInProof_125 N n C δ φ' y hn hToPair_4 hsup logHeightLeFinrank
  have := csInfLeLe hD hφ
  linarith

theorem spaceField : PtsConditionCondition_2 := by
  intro hL hG hC hF hS cardInProof_125 hE N n C δ U χ g w hn hU hχ hg hw
  have hfr : ∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ g t ≠ 0 := fun t ht => ⟨(hw t ht).1, (hw t ht).2.1⟩
  have hw' : ∀ t ∈ U, w t = logSpaceInProof_2 δ χ g t + C.sInfPtsCondition δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.1]; simp only [logDetIdentity, logSpaceInProof_2]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (logSpaceInProof_2 δ χ g) t := fun t ht =>
    (contDiffAtLogSpace hG hU hχ hg ht (hfr t ht).1 (hfr t ht).2).continuousAt
  have hbdImpl : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := hbdImpl t ht
    obtain ⟨φ, hφ, hValuationEqBy_9⟩ := ptsConditionLtAdd hS hn (χ t) (sub_pos.2 ha)
    have hUMembership_2 : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hUMembership_2)).comp (hχ t ht).continuousAt
    have hk : logSpaceInProof_2 δ χ g t + φ (χ t) < a := by rw [hw' t ht] at hValuationEqBy_9; linarith
    have logHeightLeFinrank := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [logHeightLeFinrank, hD] with s hs boundedDegree_140
    simp only [Pi.add_apply] at hs
    rw [hw' s boundedDegree_140.1]
    linarith [csInfLeLe boundedDegree_140.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := hbdImpl t ht
    refine ⟨logSpaceInProof_2 δ χ g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (logSpaceInProof_2 δ χ g t)))]
      with s boundedDegree_140 hs
    rw [hw' s boundedDegree_140.1]
    linarith [leCsInfLe hS hn boundedDegree_140.2]
  · intro t ht
    obtain ⟨D, hD⟩ := hbdImpl t ht
    have hG₀ : 0 < cardEqT (spaceInProof χ t) := ((hG N (n + 1)).1 _).2.1.2 (hfr t ht).1.2.2
    have hContDiffEqContDiffId : 0 < detIdentity (χ t) := by
      unfold detIdentity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (hfr t ht).1.1.1
      exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
    set c := cardEqT (spaceInProof χ t) / (2 * (Real.exp D * detIdentity (χ t) ^ (n + 1))) with hCEqAdd
    have hc : 0 < c := by positivity
    have hqt : 0 < cardEqT (spaceInProof χ t) - c * (Real.exp D * detIdentity (χ t) ^ (n + 1)) := by
      have hcP : c * (Real.exp D * detIdentity (χ t) ^ (n + 1)) = cardEqT (spaceInProof χ t) / 2 := by
        rw [hCEqAdd]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => cardEqT (spaceInProof χ s) - c * (Real.exp D * detIdentity (χ s) ^ (n + 1))) t :=
      (contDiffSpace.continuous.continuousAt.comp (analyticAtSpace hU hχ ht).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((contDiffGt.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, c, hc, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, boundedDegree_140⟩, hsq⟩ := hball hs
    exact pushNotInProof_33 hL hG hC hF hS cardInProof_125 hE hn hU hχ hg hfr hw' hsU boundedDegree_140 hc (by simp at hsq; linarith)
      hψ hmax

end Arithmetic.Hyperbolic
