import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log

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


private lemma analyticAtGtMvPolynomial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Space N} {x : E}
    (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (f s) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hf i)

private lemma sumIdentity_156 {R P m : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N)
    (a : Fin m → ℂ) (c : Fin m → Space R) : sumEqRange σ y (∑ k, a k • c k) = ∑ k, a k • sumEqRange σ y (c k) := by
  funext l
  simp only [sumEqRange, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma analyticAtGt_5 (C : Pair N n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E → Space N} {c : E → Fin n → Space C.R} {x : E} (hX : AnalyticAt ℂ X x) (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun s => C.finrankEqLogHeight (X s) (c s)) x := by
  rw [analyticAt_pi_iff]
  intro b
  rw [analyticAt_pi_iff]
  intro a
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa [Pair.finrankEqLogHeight] using analyticAtGtMvPolynomial hX (C.euler a)
  · simp only [Pair.finrankEqLogHeight, Fin.cons_succ, sumEqRange]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (analyticAtGtMvPolynomial hX _)

private lemma fieldEqDet (hG : DepLamAllDepData) (C : Pair N n) {y : Space N} {c : Fin n → Space C.R}
    (D : Space n →L[ℂ] Space N) (hc : C.BijectiveOfRealCondition y c) (hD : ∀ j, sumEqRange C.field y (c j) = D (tendstoGtAtTop_3 j))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.BijectiveOfRealCondition y (fun j => ∑ k, M j k • c k) ∧ (∀ j, sumEqRange C.field y (∑ k, M j k • c k) = D (M j)) ∧
      cardEqT (C.finrankEqLogHeight y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * cardEqT (C.finrankEqLogHeight y c) := by
  have hclosedInProof_2 : ∀ i, D (M i) = ∑ k, M i k • D (tendstoGtAtTop_3 k) := by
    intro i
    have : M i = ∑ k, M i k • tendstoGtAtTop_3 k := by
      ext l
      simp [tendstoGtAtTop_3, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have hCombIdentity : C.finrankEqLogHeight y (fun j => ∑ k, M j k • c k) = fun a => ∑ b, M' a b • C.finrankEqLogHeight y c b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', Pair.finrankEqLogHeight, Fin.sum_univ_succ]
    · simp [M', Pair.finrankEqLogHeight, Fin.sum_univ_succ, sumIdentity_156]
  have hdetImpl : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, hlinImpl⟩ := (hG C.P (n + 1)).1 (C.finrankEqLogHeight y c)
  have transvectionInProof_6 : cardEqT (C.finrankEqLogHeight y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * cardEqT (C.finrankEqLogHeight y c) := by
    rw [hCombIdentity, hlinImpl M', hdetImpl]
  refine ⟨⟨hc.1, ?_⟩, fun j => ?_, transvectionInProof_6⟩
  · have h0 : 0 < cardEqT (C.finrankEqLogHeight y c) := hpos.2 hc.2
    have hM0Impl : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG C.P (n + 1)).1 _).2.1.1 (by rw [transvectionInProof_6]; positivity)
  · rw [sumIdentity_156, hclosedInProof_2]
    simp only [hD]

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


private def logDetIdentity_2 (C : Pair N n) (δ : ℝ) (χ : Space n → Space N) (c : Space n → Fin n → Space C.R)
    (g : Space n → ℂ) (s : Space n) : ℝ :=
  (1 + δ) * Real.log (cardEqT (C.finrankEqLogHeight (χ s) (c s))) - ((n + 1) * (C.k + 1) - δ) * Real.log (detIdentity (χ s)) -
    (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  unfold detIdentity
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩

private lemma contDiffAtInProof_5 (hG : DepLamAllDepData) {C : Pair N n} {δ : ℝ} {U : Set (Space n)}
    {χ : Space n → Space N} {c : Space n → Fin n → Space C.R} {g : Space n → ℂ} (hχ : AnalyticOnNhd ℂ χ U)
    (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U) {s : Space n} (hs : s ∈ U)
    (hb : C.BijectiveOfRealCondition (χ s) (c s)) (hgs : g s ≠ 0) : ContDiffAt ℝ ∞ (logDetIdentity_2 C δ χ c g) s := by
  have hV : ContDiffAt ℝ ∞ (fun s => C.finrankEqLogHeight (χ s) (c s)) s :=
    ((analyticAtGt_5 C (hχ s hs) (hc s hs)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hMaxEqAdd : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have transvectionInProof_6 : 0 < cardEqT (C.finrankEqLogHeight (χ s) (c s)) := ((hG C.P (n + 1)).1 _).2.1.2 hb.2
  have hContDiffEqContDiffId : 0 < detIdentity (χ s) := arithmeticPos_2 hb.1.1
  unfold logDetIdentity_2
  exact ((contDiffAt_const.mul ((contDiffSpace.contDiffAt.comp s hV).log transvectionInProof_6.ne')).sub
    (contDiffAt_const.mul ((contDiffGt.contDiffAt.comp s hX).log hContDiffEqContDiffId.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s hMaxEqAdd).log (by simp [hgs])))

private lemma fderivIdentity_22 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {U : Set (Space n)} {χ : Space n → Space N} {c : Space n → Fin n → Space C.R} {g : Space n → ℂ}
    (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.BijectiveOfRealCondition (χ t) (c t) ∧ g t ≠ 0) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ)
    {ψ' : Space n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : Space n} (ht₀ : t₀ ∈ U)
    (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + logDetIdentity_2 C.toPair δ χ c g s = ψ' s) (v : Space n) :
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
  have hAlgebraMapLeT : AnalyticAt ℂ (c ∘ L) 0 := by
    have := hc t₀ ht₀; rw [← hL0Impl] at this; exact this.comp hAnalyticAtEqAnalyticAtConst
  have hByIdentity_225 : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.BijectiveOfRealCondition ((χ ∘ L) ζ) ((c ∘ L) ζ) := by
    filter_upwards [hBlockTriangularEqBy (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, hBallMembership_4⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (c ∘ L) 0 hAnalyticAtEqBy_2 hAlgebraMapLeT hByIdentity_225
  have hClosedBallMembership : (χ ∘ L) 0 = χ t₀ := by simp [hL0Impl]
  have cardInProof_132 : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have hHasFDerivAtEqDifferentiableAt : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (hHasFDerivAtEqDifferentiableAt.comp_hasDerivAt_of_eq 0 hDifferentiableOnStrictBound hL0Impl.symm).deriv
  rw [hClosedBallMembership, cardInProof_132] at hBallMembership_4
  rw [← hBallMembership_4]
  have hloc : (fun ζ => C.logDetIdentity δ φ ((χ ∘ L) ζ) ((c ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [hBlockTriangularEqBy heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, Pair.logDetIdentity] at hζ ⊢
    unfold logDetIdentity_2 at hζ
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

private lemma pushNotInProof_13 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hE : SpaceAnalyticAtCondition) (hF : SpaceContinuousOnCondition)
    (hS : PtsCondition_3) (cardInProof_125 : SpacePtsCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {U : Set (Space n)} {χ : Space n → Space N}
    {c : Space n → Fin n → Space C.R} {g : Space n → ℂ} {w : Space n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ C.BijectiveOfRealCondition (χ t) (c t) ∧
      (∀ j, sumEqRange C.field (χ t) (c t j) = fderiv ℂ χ t (tendstoGtAtTop_3 j)) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = logDetIdentity_2 C.toPair δ χ c g t + C.sInfPtsCondition δ (χ t)) {t₀ : Space n} (ht₀ : t₀ ∈ U)
    {D κ : ℝ} (hD : ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ (χ t₀)) (hκ : 0 < κ)
    (hq : κ * (Real.exp D * detIdentity (χ t₀) ^ ((n + 1) * (C.k + 1))) ≤ cardEqT (C.finrankEqLogHeight (χ t₀) (c t₀)))
    {ψ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : MatrixDetCondition_11 κ ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨hSelfOfNhdsIdentity, hb₀, hFactorialIdentity, -⟩ := hfr t₀ ht₀
  have hbg : ∀ t ∈ U, C.BijectiveOfRealCondition (χ t) (c t) ∧ g t ≠ 0 := fun t ht => ⟨(hfr t ht).2.1, (hfr t ht).2.2.2⟩
  set y := χ t₀ with hy
  set ψ' : Space n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have hContDiffEqContDiffConst : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : Space n → ℝ := fun s => ψ' s - logDetIdentity_2 C.toPair δ χ c g s with hΨ
  have hImageEqBy : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact hContDiffEqContDiffConst.contDiffAt.sub (contDiffAtInProof_5 hG hχ hc hg hs (hbg s hs).1 (hbg s hs).2)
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
  obtain ⟨hToPairFderiv_3, hToPairFderiv, hToPairFderiv_2⟩ := fieldEqDet hG C.toPair (fderiv ℂ χ t₀) hb₀ hFactorialIdentity M hdetImpl
  have hsup : C.SpaceConsCondition δ φ' y := by
    refine ⟨fun j => ∑ k, M j k • c t₀ k, hToPairFderiv_3, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + logDetIdentity_2 C.toPair δ χ c g s = ψ' s := by
        filter_upwards [hToPair_3] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.natDegreeIdentity δ φ' y (sumEqRange C.field y (∑ k, M j k • c t₀ k)) = ∑ j, fderivInProof ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hToPairFderiv j, fderivIdentity_22 hL hG hF hU hχ hc hg hbg hToPair_4 hContDiffEqContDiffConst ht₀ heq (M j)]
            exact fderivIdentity_8 ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · rw [hToPairFderiv_2, hSelfOfNhdsIdentity_2]
      have hP : 0 ≤ detIdentity y ^ ((n + 1) * (C.k + 1)) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have hexpImpl : Real.exp (-C.sInfPtsCondition δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [leCsInfLe hS hn hD])
      have h1 : Real.exp (-C.sInfPtsCondition δ y) * detIdentity y ^ ((n + 1) * (C.k + 1)) ≤
          Real.exp D * detIdentity y ^ ((n + 1) * (C.k + 1)) :=
        mul_le_mul_of_nonneg_right hexpImpl hP
      have h2 : κ * (Real.exp D * detIdentity y ^ ((n + 1) * (C.k + 1))) <
          κ * (‖M.det‖ ^ 2 * cardEqT (C.finrankEqLogHeight y (c t₀))) := by
        have hG₀ : 0 < cardEqT (C.finrankEqLogHeight y (c t₀)) := ((hG C.P (n + 1)).1 _).2.1.2 hb₀.2
        have h3 := mul_lt_mul_of_pos_right hM hG₀
        rw [← mul_assoc]
        linarith
      linarith [lt_of_mul_lt_mul_left h2 hκ.le]
  obtain ⟨φ, hφ, hValuationEqBy_9⟩ := cardInProof_125 N n C δ φ' y hn hToPair_4 hsup logHeightLeFinrank
  have := csInfLeLe hD hφ
  linarith

theorem spaceField : PtsConditionCondition_2 := by
  intro hL hG hC hE hF hS cardInProof_125 N n C δ U χ c g w hn hU hχ hc hg hw
  have hfr : ∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ C.BijectiveOfRealCondition (χ t) (c t) ∧
      (∀ j, sumEqRange C.field (χ t) (c t j) = fderiv ℂ χ t (tendstoGtAtTop_3 j)) ∧ g t ≠ 0 :=
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1, (hw t ht).2.2.2.1⟩
  have hw' : ∀ t ∈ U, w t = logDetIdentity_2 C.toPair δ χ c g t + C.sInfPtsCondition δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.2.2.1]; simp only [Pair.logDetIdentity, logDetIdentity_2]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (logDetIdentity_2 C.toPair δ χ c g) t := fun t ht =>
    (contDiffAtInProof_5 hG hχ hc hg ht (hfr t ht).2.1 (hfr t ht).2.2.2).continuousAt
  have hbdImpl : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := hbdImpl t ht
    obtain ⟨φ, hφ, hValuationEqBy_9⟩ := ptsConditionLtAdd hS hn (χ t) (sub_pos.2 ha)
    have hUMembership_2 : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hUMembership_2)).comp (hχ t ht).continuousAt
    have hk : logDetIdentity_2 C.toPair δ χ c g t + φ (χ t) < a := by rw [hw' t ht] at hValuationEqBy_9; linarith
    have logHeightLeFinrank := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [logHeightLeFinrank, hD] with s hs boundedDegree_140
    simp only [Pi.add_apply] at hs
    rw [hw' s boundedDegree_140.1]
    linarith [csInfLeLe boundedDegree_140.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := hbdImpl t ht
    refine ⟨logDetIdentity_2 C.toPair δ χ c g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (logDetIdentity_2 C.toPair δ χ c g t)))]
      with s boundedDegree_140 hs
    rw [hw' s boundedDegree_140.1]
    linarith [leCsInfLe hS hn boundedDegree_140.2]
  · intro t ht
    obtain ⟨D, hD⟩ := hbdImpl t ht
    have hG₀ : 0 < cardEqT (C.finrankEqLogHeight (χ t) (c t)) := ((hG C.P (n + 1)).1 _).2.1.2 (hfr t ht).2.1.2
    have hContDiffEqContDiffId : 0 < detIdentity (χ t) := arithmeticPos_2 (hfr t ht).1.1.1
    set κ := cardEqT (C.finrankEqLogHeight (χ t) (c t)) / (2 * (Real.exp D * detIdentity (χ t) ^ ((n + 1) * (C.k + 1)))) with hLogIdentity_6
    have hκ : 0 < κ := by positivity
    have hqt : 0 < cardEqT (C.finrankEqLogHeight (χ t) (c t)) - κ * (Real.exp D * detIdentity (χ t) ^ ((n + 1) * (C.k + 1))) := by
      have hExpIdentity_19 : κ * (Real.exp D * detIdentity (χ t) ^ ((n + 1) * (C.k + 1))) = cardEqT (C.finrankEqLogHeight (χ t) (c t)) / 2 := by
        rw [hLogIdentity_6]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => cardEqT (C.finrankEqLogHeight (χ s) (c s)) -
        κ * (Real.exp D * detIdentity (χ s) ^ ((n + 1) * (C.k + 1)))) t :=
      (contDiffSpace.continuous.continuousAt.comp (analyticAtGt_5 C.toPair (hχ t ht) (hc t ht)).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((contDiffGt.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, κ, hκ, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, boundedDegree_140⟩, hsq⟩ := hball hs
    exact pushNotInProof_13 hL hG hC hE hF hS cardInProof_125 hn hU hχ hc hg hfr hw' hsU boundedDegree_140 hκ
      (by simp at hsq; linarith) hψ hmax

end Arithmetic.Hyperbolic.Log
