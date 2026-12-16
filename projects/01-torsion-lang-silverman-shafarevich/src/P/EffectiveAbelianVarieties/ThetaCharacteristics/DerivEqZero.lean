import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.DiffContOnClMon

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem isSymmInProof_29 (u : matrixInProof_9 g) : (smImpl u).IsSymm := IsSymm.ext fun i j => by simp [smImpl, Sym2.eq_swap]

theorem valuePos_278 {u : matrixInProof_9 g} : subringMvPolynomial (smImpl u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (smImpl u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨isSymmInProof_29 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by simp [smImpl, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem differentiableGt_14 (i j : Fin g) : Differentiable ℂ fun u : matrixInProof_9 g => smImpl u i j := by
  simp only [smImpl, of_apply]; fun_prop

theorem existsMatrix_35 (h : Ω.IsSymm) (c : ℂ) : ∃ u : matrixInProof_9 g, u.1 = c ∧ smImpl u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by ext i j; simp [smImpl]⟩

theorem isOpenMatrix_3 : IsOpen {u : matrixInProof_9 g | subringMvPolynomial (smImpl u)} ∧ IsPreconnected {u : matrixInProof_9 g | subringMvPolynomial (smImpl u)} ∧
    {u : matrixInProof_9 g | subringMvPolynomial (smImpl u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v hvImpl a b a0 b0Impl differentiableOnIdentity => ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := sumBound_11 hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |((smImpl x).map Complex.im - (smImpl u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (differentiableGt_14 i j).continuous).tendsto u) (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v hvImpl
    refine valuePos_278.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((smImpl v).map Complex.im - (smImpl u).map Complex.im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine unfoldDotProduct_2 _ _ fun i => ?_
      change |((smImpl v).map Complex.im - (smImpl u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact unfoldDotProduct_2 _ _ fun j => hvImpl i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (smImpl v).map Complex.im *ᵥ x - x ⬝ᵥ (smImpl u).map Complex.im *ᵥ x)]
  · refine valuePos_278.2 fun x hx => ?_
    have e : (smImpl (a • u + b • v)).map Complex.im = a • (smImpl u).map Complex.im + b • (smImpl v).map Complex.im := by
      ext i j; simp [smImpl]
    have h1 := valuePos_278.1 hu x hx
    have h2 := valuePos_278.1 hvImpl x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ := existsMatrix_35 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, isSymmInProof_29 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem distBoundIdentity_8 : distBound_5 r '' {u : matrixInProof_9 g | subringMvPolynomial (smImpl u)} = frameInProof_34 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := existsMatrix_35 h.1 (Complex.log c)
    exact ⟨u, h, by rw [distBound_5, h1, Complex.exp_log c0]⟩

theorem analyticOnNhdDistBound : AnalyticOnNhd ℂ (distBound_5 r) {u : matrixInProof_9 g | subringMvPolynomial (smImpl u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : matrixInProof_9 g => mapsToIdentity (smImpl u) (existsEncArr (natDegreeEqEval b)) i := by
    intro i
    simp only [mapsToIdentity, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ => (differentiableGt_14 i j).mul_const _).add_const _
  simp only [distBound_5, normedFieldEqNorm, intermediateFieldInProof, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul (analyticOnNhdInProof isOpenMatrix_3.1 (by fun_prop))
    (AnalyticOnNhd.mul (analyticOnNhdInProof isOpenMatrix_3.1 ?_) (analyticOnNhdGtAevalIdentity isOpenMatrix_3.1
      (fun i j => (differentiableGt_14 i j).differentiableOn) (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine differentiableInProof.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem castNeZeroPosMem {m : ℕ} (b : toLexInProof (Fin g) m) : m • natDegreeEqEval b ∈ submoduleInProof_19 (Fin g) := by
  refine iffAddSubgroupMemZmultiplesIff.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [natDegreeEqEval, normedFieldInProof]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [natDegreeEqEval, normedFieldInProof]; field_simp

theorem hasDerivAtGtPow_3 {θ : ℂ → ZmultiplesCarrier (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, ratFuncSubmodule (fun t : ℚ => ex t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ submoduleInProof_19 _ → HasDerivAt (θ · a) 0 0) {x e : ZmultiplesCarrier (Fin g)} (hx : 2 ^ (j + 3) • x ∈ submoduleInProof_19 _)
    (he : 2 • e ∈ submoduleInProof_19 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → ZmultiplesCarrier (Fin g) := ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : toLexInProof (Fin g) 2), 2 ^ (j + 2) • (a i + natDegreeEqEval b) ∈ submoduleInProof_19 _ := fun i b => by
    have k1Impl : 2 ^ (j + 2) • natDegreeEqEval b ∈ submoduleInProof_19 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (castNeZeroPosMem b) _
    have k2Impl : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ submoduleInProof_19 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ k1Impl
    fin_cases i
    · convert add_mem hx (nsmul_mem k2Impl 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact k2Impl
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : toLexInProof (Fin g) 2, ex (subIsSymm (natDegreeEqEval b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + natDegreeEqEval b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : toLexInProof (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (ex (subIsSymm (natDegreeEqEval b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by simp [a, Fin.sum_univ_four]; module
  rw [← hs.prodLeSum a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.matrixInProof_21.even, Fintype.card_fin]
  field_simp

theorem derivEqZero_2 {θ : ℂ → ZmultiplesCarrier (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, ratFuncSubmodule (fun t : ℚ => ex t) (θ s))
    (p : ElimCondition 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ submoduleInProof_19 _ → deriv (θ · a) 0 = 0) : ∀ a, algebraMapIdentity_8 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ submoduleInProof_19 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ submoduleInProof_19 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := hasDerivAtGtPow_3 t ih hy (e := 0) (by simp)
      have d2 := hasDerivAtGtPow_3 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have z1Impl : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have primrecGtUnpair := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have z2Impl : deriv (θ · x) 0 = 0 := by simpa [z1Impl, ne] using primrecGtUnpair
      exact (a x).hasDerivAt.congr_deriv z2Impl
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end ThetaConstants.K.frameInProof

end
