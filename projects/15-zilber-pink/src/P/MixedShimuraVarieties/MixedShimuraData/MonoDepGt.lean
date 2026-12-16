import P.MixedShimuraVarieties.MixedShimuraData.Loc
import P.MixedShimuraVarieties.ThetaFormComparison.ComapIdentityOfRealCondition
import P.MixedShimuraVarieties.MixedShimuraData.ExistsAddSubgroup
import P.MixedShimuraVarieties.MixedShimuraData.MulVecAddMulVecMulVec
import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix Complex PureShimura Filter Topology SubmoduleFinAttributeCandData MixedShimura.L
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open OptimalSubvarieties (co matrixInProof_12 ssImpl detEqUniv)
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2)
variable {n g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {𝔲 : OptimalSubvarieties.Sub r}

theorem mvPolynomialMemEval (a : SubmoduleFrameSubalgebraEmbGraphData) {𝒯} (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒯) : ∃ E, 0 < E ∧ ∀ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∀ T ∈ detEqUniv g r, ∀ k,
    co M (SiegelModularVarieties.arithmeticActionImpl β.1 T) k ^ (2 * E) = (SiegelModularVarieties.den β.1 T).det ^ E * co M T k ^ (2 * E) := by
  classical
  obtain ⟨e, e0, h⟩ := submoduleInProof_8.mono
  refine ⟨e * (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial, by positivity, fun β u T m k => ?_⟩
  obtain ⟨π, ζ, z, -, h⟩ := h β (OptimalSubvarieties.baseVarInProof_2 a.l u)
  obtain ⟨s, s1, s2⟩ := h T m
  obtain ⟨t, -, t1⟩ := ((submoduleInProof_8.mem β).1 u).2 T m
  have i : ∀ j : ℕ, (t ^ e) ^ j * co M T (k.1, (π k.1 ^ j) k.2) ^ e = (s ^ e) ^ j * co M T k ^ e := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := congrArg (· ^ e) (s2 (k.1, (π k.1 ^ j) k.2))
      simp only [t1, Pi.smul_apply, smul_eq_mul, mul_pow, z, mul_one] at this
      rw [pow_succ' (π k.1), Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih]
      ring
  replace i := i (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial
  rw [← Fintype.card_perm, pow_card_eq_one, Fintype.card_perm] at i
  by_cases c : co M T k = 0
  · simp [t1, c, e0.ne', Nat.factorial_ne_zero]
  rw [t1, Pi.smul_apply, smul_eq_mul, mul_pow, pow_mul _ e, ← s1, mul_comm 2 (e * _), pow_mul t, pow_mul t,
    mul_right_cancel₀ (pow_ne_zero e c) i]
  ring
theorem castInProof_14 {γ : memPts n} (h : ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast)) {μ F} (m : μ ∈ hermitianDomain D μ₀) : γ.1.map Int.cast *ᵥ μ ∈ hermitianDomain D μ₀ ∧
    (IsFrame D μ₀ (γ.1.map Int.cast *ᵥ μ) F → IsFrame D μ₀ μ ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :)) := by
  have e : matrixInProof_12 (γ.1.map Int.cast) = γ.1.map Int.cast := Matrix.ext fun _ _ => ofReal_intCast _
  refine ⟨e ▸ S.matrixMembership_13 h m, fun f => ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_transpose _
    (isUnit_det_of_right_inverse (PureShimura.L.idealIdentityIdentity γ).1))).trans f.2.2⟩⟩
  change _ * ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) = -((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, ← e, S.matrixIff_19.1 h.2.1, e, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem rankEqN_4 {N : ℕ} {T : Type} [TopologicalSpace T] {F : T → Fin n → Fin N → ℂ} {v : T} (c : ContinuousAt F v) (h : (of (F v)).rank = N) :
    ∀ᶠ w in 𝓝 v, (of (F w)).rank = N := by
  obtain ⟨l, e⟩ := (of (F v)).mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := (of (F v)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, h, Module.finrank_fin_fun] at this
    omega))
  replace e : LinearMap.toMatrix' l * of (F v) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (of (F v)), ← LinearMap.toMatrix'_comp, toLin'_apply', e, LinearMap.toMatrix'_id]
  exact (((continuous_const.matrix_mul continuous_id).matrix_det.continuousAt.comp c).eventually_ne
    ((congrArg det e).trans_ne (by simp))).mono fun w i => le_antisymm (rank_le_width _)
      ((((rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit i))).trans (Fintype.card_fin N)).ge).trans (rank_mul_le_right _ _))

section
variable (fx : CharZeroIntermediateFieldCondition_7) (h₀ : μ₀ ∈ pts D) {e : RankMatrixCondition D μ₀ r B 𝔲} {Λ : Subgroup (memPts n)} {k q : ℕ} {s : Finset (MatrixMvPolynomialCondition n ℚ)} {f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ}
  (hf : ∀ χ ∈ s, IsForm D μ₀ Λ k χ (f χ)) {σ} {ψ : B.P r → ℂ}
  (p : ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * mvPolynomialInProof_9 σ (of F) ^ k)
include fx h₀ hf p
theorem analyticAtGt_18 {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → B.P r} {v} (h : AnalyticAt ℂ (fun v => contDiffAtEqFderiv (Φ v)) v)
    (w : ∀ᶠ v in 𝓝 v, Φ v ∈ e.σ '' hermitianDomain D μ₀) : AnalyticAt ℂ (fun v => ψ (Φ v)) v := by
  obtain ⟨μ, m, e1⟩ := w.self_of_nhds
  obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
  let F := fun w i j => MvPolynomial.eval (contDiffAtEqFderiv (Φ w)) (L i j)
  have analyticAtGtPolynomial : AnalyticAt ℂ F v := analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => OptimalSubvarieties.UniformizingMaps.P.analyticAtGtMvPolynomial_2 h _
  rw [e1] at f1
  have ev : {w | ∃ μ, e.σ μ = Φ w ∧ IsFrame D μ₀ μ (F w)} ∈ 𝓝 v := (w.and (rankEqN_4 analyticAtGtPolynomial.continuousAt f1.2.2)).mono
    fun w ⟨⟨μ, m, e1⟩, t⟩ => ⟨μ, e1, m, by have := f2 μ m; rwa [e1] at this, t⟩
  have a1 : ∀ χ ∈ s, AnalyticAt ℂ (fun w => f χ (F w)) v := fun χ t => analyticWithinAt_univ.1 ((((hf χ t).holo (F v) ⟨_, f1⟩).comp
    (analyticAtGtPolynomial.analyticWithinAt (s := {w | ∃ μ, e.σ μ = Φ w ∧ IsFrame D μ₀ μ (F w)})) fun w t => t.imp fun _ => And.right).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ev))
  have a2 : AnalyticAt ℂ (fun w => mvPolynomialInProof_9 σ (of (F w))) v := OptimalSubvarieties.UniformizingMaps.P.analyticAtGtMvPolynomial_2 (ξ := fun w (x : _ × _) => F w x.1 x.2)
    (analyticAt_pi_iff.2 fun x => OptimalSubvarieties.UniformizingMaps.P.analyticAtGtMvPolynomial_2 h _) σ
  exact (((Finset.analyticAt_fun_sum s a1).fun_pow q).fun_mul (a2.fun_pow k)).congr
    (mem_of_superset ev fun w ⟨μ, e1, t⟩ => (p _ _ t).symm.trans (congrArg ψ e1))
theorem memConnectedComponentInAckBoundMem (auImpl : SubfieldCountableCondition) (im : ComapIdentityOfRealCondition) {z : ℂ → B.P r} (hz : ∀ u ∈ HsInProof, z u ∈ e.σ '' hermitianDomain D μ₀)
    (t1 : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => (OptimalSubvarieties.grImpl (z u).1, comapIdentity (z u).2)) (t2 : ∀ i j, (fun u => (Real.exp |(ssImpl (z u).1 i j).im| : ℂ)) ∈ ex mulEqDiagonal) :
    (fun u => ψ (z u)) ∈ ex mulEqDiagonal := by
  have m₀ : μ₀ ∈ hermitianDomain D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsFrame D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! ν n1 n2Impl using hz
  choose! A t a1 a2 a3 a4Impl ackBound_2 using fun u (m : u ∈ HsInProof) => (hi _ (n1 u m)).2
  obtain ⟨g1, g2, -⟩ := auImpl n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ HsInProof, ‖φ u‖ ≤ Real.exp (c * ‖t u‖)) → φ ∈ ex mulEqDiagonal := fun c φ h => by
    refine sumLeCard (pow_mem ((ex mulEqDiagonal).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← n2Impl u m]
    exact ((mul_le_mul (le_abs_self c) (a4Impl u m) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have x2Impl : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => I • comapIdentity (t u) := .smul (.productSubmodules fun i => .subringLinearMap (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t u‖)]))) I
  have powBoundInProof_2 : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => (A u).map ofReal *ᵥ μ₀ := ((t1.natDegreeNeEval l).intermediateFieldGt x2Impl).evalInProof_2 fun u m => by
    rw [← n2Impl u m, ← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 u m).symm
  replace powBoundInProof_2 : (fun u => (‖(A u).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex mulEqDiagonal := normIff_6.2 fun i => powBoundInProof_2 (LinearMap.proj i)
  replace powBoundInProof_2 : (fun u => ((C' * (1 + ‖(A u).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex mulEqDiagonal := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex mulEqDiagonal).smul_mem (pow_mem (add_mem (one_mem _) powBoundInProof_2) N) (C' : ℂ)
  have powBoundInProof_8 : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => (A u)⁻¹.map ofReal := .algebraMapLeMul fun i j => fMembership_9 powBoundInProof_2 fun u _ m =>
    (norm_real ((A u)⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 u m) i j))
  have valuePos_6 : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => ad D.L ℂ (-(I • comapIdentity (t u))) := x2Impl.natDegreeNeEval (PureShimura.L.matrixInProof_14 D.L ℂ ∘ₗ (-LinearMap.id))
  obtain ⟨F', e', powBoundAddBoundLe⟩ : ∃ F' : ℂ → FrameMatrix D μ₀, (∀ u, F' u = ((1 + ad D.L ℂ (-(I • comapIdentity (t u))))ᵀ * (((A u)⁻¹.map ofReal)ᵀ * of F) :)) ∧
      ∀ i j, (fun u => F' u i j) ∈ ex mulEqDiagonal := ⟨_, fun _ => rfl, (((ConstAlgebraMapMemCondition.const 1).add valuePos_6).algebraicIndependentEqZero.mul (powBoundInProof_8.algebraicIndependentEqZero.mul (.const (of F)))).existsNeZeroInjective⟩
  have mulLePow_7 : (fun u => mvPolynomialInProof_9 σ (of (F' u))) ∈ ex mulEqDiagonal := evalIffArithmeticAction (a := fun u (x : _ × _) => F' u x.1 x.2) (fun x => powBoundAddBoundLe x.1 x.2) σ
  have powBoundInProof_43 : ∀ χ, (fun u => OptimalSubvarieties.eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ -(I • comapIdentity (t u)))) ∈ ex mulEqDiagonal := fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖ofRealIdentity_3 ℂ χ i‖) _ fun u _ => by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [comapIdentity] using norm_le_pi_norm (t u) i) (norm_nonneg _)
  have powBoundInProof_63 : ∀ χ ∈ s, (fun u => f χ (F' u)) ∈ ex mulEqDiagonal := fun χ c => by
    obtain ⟨c', b'⟩ := (hf χ c).bdd _ _ f1
    refine sumLeCard ((ex mulEqDiagonal).smul_mem (powBoundInProof_43 χ) (c' : ℂ)) fun u _ m => ?_
    rw [e', Pi.smul_apply, norm_smul, mul_comm]
    exact ((congrArg norm ((hf χ c).index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.mvPolynomialDistBound (a2 u m)))) _ _ (ackBound_2 u m _ f1).1)).trans
      (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left ((b' _ (g1 _ _ (a1 u m) (a1 u m)).2).trans
        ((le_abs_self _).trans_eq (norm_real _).symm)) (norm_nonneg _))
  refine sumLeCard (mul_mem (pow_mem (sum_mem powBoundInProof_63) q) (pow_mem mulLePow_7 k)) fun u _ m => ?_
  rw [← n2Impl u m, p _ (F' u) (e' u ▸ (ackBound_2 u m _ f1).2), Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]
end
theorem castGtNeSec {A S d J c c' t : ℂ} {q k E j : ℕ} (d0 : d ≠ 0) (J0Impl : J ≠ 0) (h : c' ^ (2 * E) = d ^ E * c ^ (2 * E)) :
    (A ^ q * (S * d * J ^ q) ^ k) ^ (E * j) * (c'⁻¹ ^ (2 * E * (k * j)) * (J ^ (j * 1) * t)⁻¹ ^ (q * k * E)) =
      (A ^ q * S ^ k) ^ (E * j) * (c⁻¹ ^ (2 * E * (k * j)) * t⁻¹ ^ (q * k * E)) := by
  rw [pow_mul c'⁻¹, pow_mul c⁻¹, inv_pow c', inv_pow c, h, mul_inv, mul_inv]
  generalize (c ^ (2 * E))⁻¹ = x, t⁻¹ = y
  simp only [mul_pow, inv_pow]
  field_simp
  ring
theorem existsMatrixTrace (a : SubmoduleFrameSubalgebraEmbGraphData) (auImpl : SubfieldCountableCondition) (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) (h₀ : μ₀ ∈ pts D) (e : RankMatrixCondition D μ₀ r B 𝔲) {Γ Λ} (gp : e.SubgroupSubMembershipCondition M Γ) (le : Λ ≤ Γ)
    (lv : F.CanonicalHeightsImpl) {hMinpolyIdentityPar hBaseInProof_4} (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M hMinpolyIdentityPar) (b : B.D.Base M θ hBaseInProof_4) {k : ℕ} {s : Finset (MatrixMvPolynomialCondition n ℚ)} {f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ}
    (hf : ∀ χ ∈ s, IsForm D μ₀ Λ k χ (f χ)) (c₀ : OptimalSubvarieties.elimAddCases g r M × κ) : ∃ φ : B.P r → ℂ,
    (∀ μ F, IsFrame D μ₀ μ F → intermediateFieldIdentity (co M) θ (e.σ μ) c₀ ≠ 0 → (φ (e.σ μ) = 0 ↔ ∑ χ ∈ s, f χ F = 0)) ∧
    (∃ q N i j σ, (∀ F (u : FlipCondition (complexDimension D μ₀) ℂ), mvPolynomialInProof_9 σ (F * u) = u.det ^ q * mvPolynomialInProof_9 σ F) ∧ ∀ μ F, IsFrame D μ₀ μ F → mvPolynomialInProof_9 σ (of F) ≠ 0 ∧ φ (e.σ μ) =
      ((∑ χ ∈ s, f χ F) ^ q * mvPolynomialInProof_9 σ (of F) ^ k) ^ (N : ℕ) * ((co M (e.σ μ).1 c₀.1)⁻¹ ^ (i : ℕ) * (θ (e.σ μ).2 c₀.2)⁻¹ ^ (j : ℕ))) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ hermitianDomain D μ₀, φ (e.σ (γ.1.map Int.cast *ᵥ μ)) = φ (e.σ μ)) ∧ ∀ W G Φ π 𝒰 U, W ⊆ e.σ '' hermitianDomain D μ₀ → subalgebraInProof_8 M W G Φ π →
      c₀ ∈ 𝒰 → Loc θ Φ c₀ 𝒰 U → AnalyticOnNhd ℂ (fun v => φ (Φ v)) U.Ω ∧ MonodromyFramework.lamInProof U fun v => φ (Φ v) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := totalDegreeIffEval n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, subalgebraInProof_4, hE⟩ := mvPolynomialMemEval a submoduleInProof_8
  obtain ⟨j, j0Impl, hj⟩ := b.full
  choose! F₁ f1 using fun μ m => show ∃ F, IsFrame D μ₀ μ F from let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2; ⟨_, l⟩
  have X : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * mvPolynomialInProof_9 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (OptimalSubvarieties.grImpl z.1, comapIdentity z.2)))) ^ q * mvPolynomialInProof_9 σ (of (F₁ (l (OptimalSubvarieties.grImpl z.1, comapIdentity z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  refine ⟨fun z => ψ z ^ (E * j) * ((co M z.1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ z.2 c₀.2)⁻¹ ^ (q * k * E)), fun μ F h c => ?_,
    ⟨q, _, _, _, σ, d1, fun μ F h => ⟨(d2 μ F h).1, by rw [← p μ F h]⟩⟩, fun γ u μ m => ?_, fun W G Φ π 𝒰 U w h c o => ?_⟩
  · simp [p μ F h, (d2 μ F h).1, left_ne_zero_of_mul c, right_ne_zero_of_mul c, q0.ne', subalgebraInProof_4.ne', j0Impl.ne']
  · obtain ⟨β, u1, δ, primrecGtUnpair, wittVector, u4⟩ := gp.2.1 γ (le u)
    have m' := (castInProof_14 (F := 0) (gp.1.1 γ (le u)) m).1
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m')
    obtain ⟨v1, v2⟩ := v γ β δ (OptimalSubvarieties.baseVarInProof_2 a.l u1) (((lv _ M).1 δ).1 primrecGtUnpair).1 wittVector u4 μ m rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ primrecGtUnpair _ (X μ m).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [p _ _ (f1 _ m'), p _ _ ((castInProof_14 (gp.1.1 γ (le u)) m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m'), ← v2, v1, show θ (valuationStrictBound β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact castGtNeSec v0.1.2 v0.2 (hE β u1 _ (X μ m).1 _)
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' hermitianDomain D μ₀ := fun v m => w (h.im.1.le ⟨v, (o.om.le m).1, rfl⟩)
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v m => (AnalyticAt.pow ?_ _).mul (((((o.analyticAtGtPolynomial v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul
    ((((o.analyticAtGtPolynomial v (o.om.le m).1).2 _).inv (c' v m).2).pow _)), fun β xl => ?_⟩
  · exact analyticAtGt_18 fx h₀ hf p (h.analyticAtGtPolynomial v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := o.canonicalHeights_11 β xl
  exact expConditionIff.1 (mul_mem (pow_mem (memConnectedComponentInAckBoundMem fx h₀ hf p auImpl im (fun u m => w' _ (xl.2.1 m)) t1 t2) _) (mul_mem (pow_mem t3Impl _) (pow_mem univPiFinset _)))

theorem invNeZeroInvSmulSmul {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem mulNeZeroMulSmul {κ : Type} {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem monoDepGt_8 (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (subringInProof_19 : subringInProof_16) (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (finsuppAntidiagIffDegree : ModelSubmoduleSubmoduleCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) (zilberPinkConjectureEqToL : IsAlgClosedDenCondition) (auImpl : SubfieldCountableCondition)
    (psImpl : ClosedFormsCondition) (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) : InfinitePlaceClosedCondition := fun g => OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (finsuppAntidiagIffDegree g))
      (OptimalSubvarieties.PrimesPminLogPminData.depGt (fderivGt g) (OptimalSubvarieties.PrimesPminLogPminData.depGt (al g) (aevalEqZero_6 a d fderivGt al g)))) fun M M0 ⟨⟨⟨c, hMinpolyIdentityPar, valuationLtOne⟩, finsuppAntidiagIffDegree⟩, fderivGt, al, a0⟩ r 𝔲 𝒟 M3Impl B κ _ θ hBaseInProof_4 b
        n D μ₀ e Γ h₀ gp W cl => by
  have submoduleInProof_8 := a.b.extInProof_2 g r M c hMinpolyIdentityPar valuationLtOne
  obtain ⟨-, finsuppAntidiagIffDegree⟩ := finsuppAntidiagIffDegree r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b
  obtain ⟨⟨𝒯, minpolyIdentity⟩, fderivGt, -⟩ := fderivGt r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b
  have top : existsSurjectiveMapRingHom D μ₀ ⊤ = hermitianDomain D μ₀ := Set.ext fun μ => and_iff_left (PureShimura.L.submoduleIff_3.2 fun _ => trivial)
  obtain ⟨ad, un, vAddRingChar⟩ := (zilberPinkConjectureEqToL n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have finrankEqProd : SubSubmoduleCondition (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀) := ⟨ad.1.inlEqMvPolynomial a.l, PureShimura.L.submoduleSpanInduction ad.2⟩
  obtain ⟨G, Φ, π, idealIdentity⟩ := aMemIntermediateField a y d t lc subringInProof_19.j2Impl M0 M3Impl finrankEqProd
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b _ _ finrankEqProd (un le_top)).1
  have mvPolynomialInProof_9 := (a0 r 𝔲 𝒟 M3Impl B κ θ hBaseInProof_4 b _ _ finrankEqProd).1
  rw [vAddRingChar, top] at idealIdentity z₁ mvPolynomialInProof_9
  have X := fun μ m => idealIdentity.im.2 ⟨μ, m, rfl⟩
  have st := (((psImpl n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ hermitianDomain D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ fixedFieldMemIcc M {x} → IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ x) (intermediateFieldIdentity 𝒟.θ θ z) := fun x m z m' i => (finsuppAntidiagIffDegree x m z m').2
    (lieSubset (W' := submoduleSubmodule _ x) (Set.singleton_subset_iff.2 ⟨OptimalSubvarieties.yMemSubmoduleSubmodule _ m.1, filterMembership m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ hermitianDomain D μ₀, IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ (e.σ μ)) (intermediateFieldIdentity 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((finsuppAntidiagIffDegree _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ (e.σ μ)) (intermediateFieldIdentity 𝒟.θ θ z)}
  have p3Impl : ∀ z ∈ V, ∃ μ ∈ W, z ∈ fixedFieldMemIcc M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (OptimalSubvarieties.evalIff_2 (s₁ k) j).2 ((z₁.le (xMembership ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (mulNeZeroMulSmul j (invNeZeroInvSmulSmul (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ isHomogeneousIdentity (intermediateFieldIdentity (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((fderivGt ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨zMembership_8 k, μ, i, mulNeZeroMulSmul j ((finsuppAntidiagIffDegree x m z (zMembership_8 k)).2 (xMembership k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := mvPolynomialInProof_9.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := p3Impl z j
    (z₀.le (lieSubset (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ fixedFieldMemIcc M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F fractionRingMvPolynomial_13 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s fractionRingMvPolynomial_13
  obtain ⟨c₀, 𝒰, c0, evalIdentity_4, un⟩ := valuationIdentity_2 a y subringInProof_19 M0 valuationLtOne b minpolyIdentity (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π idealIdentity mvPolynomialInProof_9
  obtain ⟨φ, g1, -, g2, continuousLinearMapInProof⟩ := existsMatrixTrace a auImpl totalDegreeIffEval fx im h₀ e gp le_rfl y.lv submoduleInProof_8 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := idealIdentity.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := idealIdentity.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := idealIdentity.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.xEqZero_5 fun φ => (Submodule.mem_bot ℚ).1 (PureShimura.L.submoduleIff_3.1 s0 φ)
    rw [← e1, ← e2, PureShimura.L.valueEqZero, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' evalIdentity_4
  obtain ⟨P, zc⟩ := o.evalIdentity_18 ⟨v, m₁⟩
  obtain ⟨continuousLinearMapInProof, subgroupInProof_2⟩ := continuousLinearMapInProof _ G Φ π 𝒰 U subset_rfl idealIdentity c0 o
  obtain ⟨U', -, u1, primrecGtUnpair, P', -, wittVector⟩ := MonodromyFramework.P.existsAddSubgroup a.G.f.conjInProof_12 G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    continuousLinearMapInProof (fun γ u v m => g2 v m _ (U.intermediateFieldAlgebraicNumbers γ u v m).1 (U.intermediateFieldAlgebraicNumbers γ u v m).2.symm) subgroupInProof_2
  rw [u1, primrecGtUnpair] at wittVector
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 wittVector fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (OptimalSubvarieties.evalIdentity_8 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (OptimalSubvarieties.UniformizingMaps.elimMvPolynomial_2 _ _ (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨evalIdentity_4, by rw [← e1, ← show U.x v = elimCard_2 _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((OptimalSubvarieties.evalIff_2 l (memSep y submoduleInProof_8 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := p3Impl z j
    refine (OptimalSubvarieties.evalIff_2 l (memSep y submoduleInProof_8 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 wittVector _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F fractionRingMvPolynomial_13))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end MixedShimura.ModelSequenceOfBlowupsCondition
