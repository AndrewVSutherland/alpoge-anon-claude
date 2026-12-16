import P.MixedShimuraVarieties.MixedCaseAssembly.ClsCondition
import P.MixedShimuraVarieties.MixedCaseAssembly.AevalEqZero

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem hasDerivAtGtFderiv_5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (h : DifferentiableAt ℂ f x)
    (y : E) : HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 := h.hasFDerivAt.hasLineDerivAt y

theorem isSymmInProof_18 {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : ∀ᶠ T' : Pt (g + r) in 𝓝 T, T'.IsSymm → T' ∈ detEqUniv g r := by
  have hc : Continuous fun z : Pt (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((rankLeMinpoly z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((rankLeMinpoly T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        exact hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)
theorem tendstoGtAdd_3 {T Δ : Pt (g + r)} (hT : T ∈ detEqUniv g r) (hΔ : Δ.IsSymm) :
    Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝[detEqUniv g r] T) := by
  have c : Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝 T) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 T (by simp)
  exact tendsto_nhdsWithin_iff.2 ⟨c, (c.eventually (isSymmInProof_18 hT)).mono fun t h => h (hT.1.add (hΔ.smul t))⟩
abbrev normedAddCommGroupNormedSpace_2 (G : ℕ) := Fin G → Fin G → ℂ
theorem fderivIdentity_91 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → normedAddCommGroupNormedSpace_2 G} {w : E}
    (h : DifferentiableAt ℂ β w) (y : E) (i j : Fin G) : fderiv ℂ β w y i j = fderiv ℂ (fun s => β s i j) w y := by
  rw [((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h.hasFDerivAt i)) j).fderiv]; rfl
theorem matrixFderiv_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → normedAddCommGroupNormedSpace_2 G} {w : E}
    (h : DifferentiableAt ℂ β w) (hs : ∀ᶠ s in 𝓝 w, (Matrix.of (β s)).IsSymm) (y : E) :
    (Matrix.of (fderiv ℂ β w y)).IsSymm := by
  ext i j
  simp only [transpose_apply, of_apply, fderivIdentity_91 h]
  have e : (fun s => β s j i) =ᶠ[𝓝 w] fun s => β s i j := hs.mono fun s e => e.apply i j
  rw [e.fderiv_eq]
theorem analyticAtInProof_27 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → Pt G} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun s => β s i j) w) : AnalyticAt ℂ (fun s i j => β s i j) w :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
theorem isSymmInProof_15 (l : submoduleFrame) {𝔩 : Lie (g + r)} {T Δ : Pt (g + r)} (h : SubSubmoduleCondition 𝔩 T) (hΔ : Δ ∈ evalEqCoeff 𝔩 T) : Δ.IsSymm := by
  obtain ⟨D, Φ, Ξ, c⟩ := l.conjInProof_9 g r 𝔩 T h
  obtain ⟨oneMemPow, -, oneBound, mulBoundInProof_4, powBoundInProof_18⟩ := c.op
  obtain ⟨y, rfl⟩ := ((c.tan 0 oneBound).2 Δ).1 (by rwa [mulBoundInProof_4])
  exact matrixFderiv_2 (analyticAtInProof_27 fun i j => c.analyticAtGtPolynomial i j 0 oneBound).differentiableAt
    (Filter.mem_of_superset (oneMemPow.mem_nhds oneBound) fun s hs => (powBoundInProof_18 ▸ Set.mem_image_of_mem Φ hs : Φ s ∈ submoduleSubmodule 𝔩 T).1.1) y
theorem analyticAtGtMatrix (b1Impl : B1Impl) (M : ℕ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (k : elimAddCases g r M) :
    AnalyticAt ℂ (fun T' : normedAddCommGroupNormedSpace_2 (g + r) => co M (Matrix.of T') k) T := ((b1Impl g r).1 T hT).2.2.1 _
theorem analyticAtGtMatrix_3 (b1Impl : B1Impl) {M : ℕ} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {c₀ : elimAddCases g r M} (h0 : co M T c₀ ≠ 0) (k : elimAddCases g r M) :
    AnalyticAt ℂ (fun T' : normedAddCommGroupNormedSpace_2 (g + r) => F.totalDegreeEqAeval (co M) c₀ (Matrix.of T') k) T := (analyticAtGtMatrix b1Impl M hT k).div (analyticAtGtMatrix b1Impl M hT c₀) h0
theorem valueEqZero_347 (b1Impl : B1Impl) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {T : Pt (g + r)}
    (hT : T ∈ detEqUniv g r) {c₀ : elimAddCases g r M} (h0 : co M T c₀ ≠ 0) : ∃ L : Pt (g + r) →ₗ[ℂ] elimAddCases g r M → ℂ,
    (∀ Δ, differentiableOnGtFderiv (F.totalDegreeEqAeval (co M) c₀) T Δ = L Δ) ∧ ∀ Δ : Pt (g + r), Δ.IsSymm → L Δ = 0 → Δ = 0 := by
  refine ⟨LinearMap.pi fun k => (fderiv ℂ (fun T' : normedAddCommGroupNormedSpace_2 (g + r) => F.totalDegreeEqAeval (co M) c₀ (Matrix.of T') k) T).toLinearMap,
    fun Δ => funext fun k => (hasDerivAtGtFderiv_5 (analyticAtGtMatrix_3 b1Impl hT h0 k).differentiableAt Δ).deriv, fun Δ hs h => ?_⟩
  have hd : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) _ 0 := fun k => hasDerivAtGtFderiv_5 (analyticAtGtMatrix b1Impl M hT k).differentiableAt Δ
  refine submoduleInProof_8.imm T hT Δ (deriv (fun t : ℂ => co M (T + t • Δ) c₀) 0 / co M T c₀) hs fun k => ?_
  have e1 : HasDerivAt (fun t : ℂ => co M (T + t • Δ) k / co M (T + t • Δ) c₀) 0 0 := by
    have := hasDerivAtGtFderiv_5 (analyticAtGtMatrix_3 b1Impl hT h0 k).differentiableAt Δ
    rwa [show fderiv ℂ (fun T' : normedAddCommGroupNormedSpace_2 (g + r) => F.totalDegreeEqAeval (co M) c₀ (Matrix.of T') k) T Δ = 0 from congrFun h k] at this
  have e2 := e1.unique ((hd k).fun_div (hd c₀) (by simpa using h0))
  rw [(hd k).deriv, (hd c₀).deriv]
  simp only [zero_smul, add_zero] at e2
  have := (div_eq_zero_iff.1 e2.symm).resolve_right (pow_ne_zero _ h0)
  field_simp
  linear_combination this
def toFunDistBound (g r : ℕ) : Pt r →ₗ[ℂ] Pt (g + r) where
  toFun := distBound_6 g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [distBound_6]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [distBound_6]
theorem aIdentity_23 {S : Pt r} (h : distBound_6 g S = 0) : S = 0 := by
  ext i j
  simpa [distBound_6] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
def submoduleMatrixProjectiveVarieties {M : ℕ} (S : subalgebraInProof_3 r ℚ) (k : elimAddCases g r M) : ℚ := inlIdentity k.1 ⬝ᵥ S *ᵥ inlIdentity k.1
theorem distBoundEqMul_3 (l : submoduleFrame) (b1Impl : B1Impl) {M : ℕ} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (c₀ : elimAddCases g r M) {S : subalgebraInProof_3 r ℚ}
    (hS : S.IsSymm) (k : elimAddCases g r M) : differentiableOnGtFderiv (F.totalDegreeEqAeval (co M) c₀) T (distBound_6 g ((Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 S))) k =
      ((submoduleMatrixProjectiveVarieties S k - submoduleMatrixProjectiveVarieties S c₀ : ℚ) : ℂ) * F.totalDegreeEqAeval (co M) c₀ T k := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ (t : ℂ) k, co M (T + t • distBound_6 g ((Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 S))) k = co M T k * cexp (submoduleMatrixProjectiveVarieties S k * t) :=
    fun t k => by
      obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := distBoundEqMorGt l hT (S := t • (Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 S)) ((((hS.map _).map _).smul _).smul _)
      have q : (fun j => (inlIdentity k.1 j : ℂ)) ⬝ᵥ matrixInProof_12 (matrixInProof_4 S) *ᵥ (fun j => (inlIdentity k.1 j : ℂ)) = submoduleMatrixProjectiveVarieties S k := by
        simp [submoduleMatrixProjectiveVarieties, matrixInProof_12, matrixInProof_4, dotProduct, mulVec]
      rw [show t • distBound_6 g ((Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 S)) = distBound_6 g _ from ((toFunDistBound g r).map_smul t _).symm,
        (((b1Impl g r).1 _ c1).2.2.2 M k).1, (((b1Impl g r).1 _ hT).2.2.2 M k).1, c2, c3Impl, ofNatCond, add_mulVec, dotProduct_add,
        add_div, addEqMul_22, mul_assoc, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, q]
      congr 2
      rw [ex]; congr 1; simp only [smul_eq_mul]; field_simp
  have e2 : (fun t : ℂ => F.totalDegreeEqAeval (co M) c₀ (T + t • distBound_6 g ((Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 S))) k) =
      fun t => F.totalDegreeEqAeval (co M) c₀ T k * cexp (((submoduleMatrixProjectiveVarieties S k - submoduleMatrixProjectiveVarieties S c₀ : ℚ) : ℂ) * t) := by
    ext t; simp only [F.totalDegreeEqAeval, e]; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]
  rw [differentiableOnGtFderiv, e2, ((((hasDerivAt_id' (0 : ℂ)).const_mul _).cexp).const_mul _).deriv]
  simp [mul_comm]

end OptimalSubvarieties
