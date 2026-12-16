import P.SpecialClosureComplexity.AuxiliaryModularForms.EqvAsymptotics
import P.PureShimuraVarieties.HermitianSymmetricDomains.AlgebraicIndependentIffTranscendentalMemSpanFiniteOfMemSpan
import P.SpecialClosureComplexity.AuxiliaryModularForms.EvalRenameAlgebraicClosure
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex Filter Topology Asymptotics Metric
open SubgroupZModCondition (ValuationLamCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction (pderivDivisibility expSym_2 isSymmInProof expSym_3 expSym_5)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt)
open HeckeWronskians.P (elimEqCard matrixEqCard_2 subringPderivDivisibility subringGt matrixEqMul_12)
open SiegelModularVarieties (IdealIndRenameBindData)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem subInProof_5 {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def subringAlgebraicNumbers (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem subringAlgebraicNumbers.mul (h : subringAlgebraicNumbers φ v m) (c : ContinuousAt ψ v) : subringAlgebraicNumbers (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem subringAlgebraicNumbers.evalLePow (h : subringAlgebraicNumbers (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : subringAlgebraicNumbers φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem subringAlgebraicNumbers.succAevalIff (h : subringAlgebraicNumbers φ v (m + 1)) : subringAlgebraicNumbers φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem normLePow_27 (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, tendstoGtAtTop, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, tendstoGtAtTop, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem addIffFderiv (a : AnalyticAt ℂ φ v) :
    subringAlgebraicNumbers φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, subringAlgebraicNumbers (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, tendstoGtAtTop, C0, b⟩ := normLePow_27 a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos tendstoGtAtTop)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have ackBound_4 := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self ackBound_4)).2 _
        (s w (mem_ball_self ackBound_4))))) ackBound_4).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (subInProof_5 fun i => (h i).norm_left)
    obtain ⟨r, C, tendstoGtAtTop, C0, b⟩ := normLePow_27 a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v tendstoGtAtTop) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem valuationIff_37 (h : v ∈ c.Ω) : ValuationLamCondition D f (c.pt v) m ↔ subringAlgebraicNumbers (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.analyticAtGtPolynomial.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.analyticAtGtPolynomial.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  have d := ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (F.restrictScalars ℝ) _).comp (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.analyticAtGtSym_2 hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.analyticAtGtPolynomial.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
theorem valuationIff_74 (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) : AnalyticAtFderivCondition_6 := ⟨fun _ c _ _ h _ => valuationIff_37 c hc ce h, fun _ _ _ _ => addIffFderiv⟩

def evalInProof (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (w : Fin c.N → ℂ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f (c.pt w)) fun p => fderiv ℂ (fun v => f (c.pt v)) w (Pi.single p 1)
variable {c} {G : Fin (c.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ}
theorem continuousAtGtEval (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : Fin (c.N + 1)) : ContinuousAt (fun w => evalInProof c f w b) v :=
  Fin.cases a.continuousAt (fun _ => a.fderiv.continuousAt.clm_apply continuousAt_const) b
theorem pderivDivisibilityEqEval_2 (h : v ∈ c.Ω) : pderivDivisibility c G (c.pt v) = (of fun i => evalInProof c (G i) v).det := by
  rw [pderivDivisibility, (c.bij.1 v h).2]; rfl
theorem pderivDivisibilityEqEval (h : v ∈ c.Ω) (a : Fin (c.N + 1)) :
    pderivDivisibility c (Function.update G a f) (c.pt v) = (of fun i => evalInProof c (G i) v)ᵀ.cramer (evalInProof c f v) a := by
  rw [pderivDivisibilityEqEval_2 h, cramer_transpose_apply]
  exact congrArg det (Function.comp_update (evalInProof c · v) G a f)
variable (h : v ∈ c.Ω) (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : ∀ i, AnalyticAt ℂ (fun v => G i (c.pt v)) v)
include h a b
theorem pderivDivisibilityGt_2 (o : subringAlgebraicNumbers (fun w => f (c.pt w)) v (m + 1)) (i : Fin (c.N + 1)) :
    subringAlgebraicNumbers (fun w => pderivDivisibility c (Function.update G i f) (c.pt w)) v m := by
  have k : ContinuousAt (fun w => (of fun i => evalInProof c (G i) w)ᵀ.adjugate) v := (continuous_id.matrix_adjugate).continuousAt.comp
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuousAtGtEval (b i) j)
  exact (subInProof_5 fun j => subringAlgebraicNumbers.mul (φ := fun w => evalInProof c f w j) (Fin.cases o.succAevalIff ((addIffFderiv a).1 o).2 j)
    (continuousAt_pi.1 (continuousAt_pi.1 k i) j)).congr' ((c.op.1.eventually_mem h).mono fun w q =>
      ((pderivDivisibilityEqEval q i).trans (congrFun (cramer_eq_adjugate_mulVec _ _) i)).symm) .rfl
theorem addGt_136 (z : f (c.pt v) = 0) (n : pderivDivisibility c G (c.pt v) ≠ 0) (o : ∀ i, subringAlgebraicNumbers (fun w => pderivDivisibility c (Function.update G i f) (c.pt w)) v m) :
    subringAlgebraicNumbers (fun w => f (c.pt w)) v (m + 1) := (addIffFderiv a).2 ⟨z, fun p => subringAlgebraicNumbers.evalLePow (ψ := fun w => (of fun i => evalInProof c (G i) w)ᵀ.det)
  ((subInProof_5 fun i => (o i).mul (continuousAtGtEval (b i) p.succ)).congr' ((c.op.1.eventually_mem h).mono
    fun w q => (Finset.sum_congr rfl fun i _ => congrArg (evalInProof c (G i) w p.succ * ·) (pderivDivisibilityEqEval q i)).trans
      (congrFun (mulVec_cramer (of fun i => evalInProof c (G i) w)ᵀ (evalInProof c f w)) p.succ)) .rfl)
  ((continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuousAtGtEval (b i) j))
  (((det_transpose _).trans (pderivDivisibilityEqEval_2 h).symm).trans_ne n)⟩

omit h a b in
theorem addBoundMinpolyIdentity (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (wo : MonodromyFramework.SubringMatrixCondition) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility)
    (disjointCen : AdelicGaloisAction.SubringPderivDivisibilityCondition) : submoduleDep_5 := by
  intro D C σ y y' u N m w ι F F' p d powMemAddSubmonoid mk
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, wt⟩ := B.full
  have aevalMemSubmodule_2 : ∀ i, D.subringInProof_4 N k fun x => C.θ 3 x i := fun i => ⟨B.differentiableAtGtTop i, fun γ g => (subringGt wt i).2 γ (AdelicGaloisAction.subMembershipLePow d g)⟩
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ mk
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  obtain ⟨v', h', rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y' := ⟨_, (c.bij.2 y' hy').1, (c.bij.2 y' hy').2.1⟩
  induction m generalizing w ι with
  | zero => exact fun isHomogeneousIdentity _ _ i _ => (valuationIff_37 c hc ce h').2 ((((differentiableAtGtTop _).1 (isHomogeneousIdentity i).2.1.1 _ h').continuousAt.tendsto.isBigO_one
      ℝ).congr_right fun _ => (pow_zero _).symm)
  | succ m ih =>
    intro isHomogeneousIdentity ne par i o
    let G : (ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) → ι × Fin (C.r 3) → MatrixMvPolynomialCondition D.n ℝ → ℂ := fun F q x => F q.1 x * C.θ 3 x q.2
    have subInProof_11 : ∀ q, D.subringInProof_4 N (w + k) (G F q) ∧ D.subringInProof_4 N (w + k) (G F' q) := fun q =>
      ⟨Z.subringInProof.subringGtMul (isHomogeneousIdentity _).1 (aevalMemSubmodule_2 _), Z.subringInProof.subringGtMul (isHomogeneousIdentity _).2 (aevalMemSubmodule_2 _)⟩
    have nz : ∀ F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ i, D.subringInProof_4 N w (F i)) → ∀ x ∈ D.X, ∀ j, F j x ≠ 0 → ∃ J, pderivDivisibility c (G F ∘ J) x ≠ 0 :=
      fun F a x hx j n => let ⟨I, e⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c x hx).2
        ⟨fun l => (j, I l), (matrixEqCard_2 c hc ce cn hx (a j).1.1 fun l => (B.differentiableAtGtTop (I l)).1).trans_ne
          (mul_ne_zero (pow_ne_zero _ n) e)⟩
    have gp : ∀ x x', C.CoreConditionGeneralPosition σ u N x x' → IdealIndRenameBindData (fun J => σ (pderivDivisibility c (G F ∘ J) x)) fun J => pderivDivisibility c (G F' ∘ J) x' := by
      rintro x x' ⟨u', q, g⟩
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ q
      obtain ⟨j, n⟩ := ne x hx
      obtain ⟨s, s0, e⟩ := par x x' ⟨u', q, g⟩
      obtain ⟨I, hI⟩ := nz F (fun i => (isHomogeneousIdentity i).1) x hx j n
      obtain ⟨I', hI'⟩ := nz F' (fun i => (isHomogeneousIdentity i).2) x' hx' j ((congrFun e j).trans_ne
        (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
      have := matrixEqMul_12 (disjointCen D C c σ x x' u' N _ _ _ _ p d q subInProof_11 fun z z' ⟨t, a, b⟩ => by
        obtain ⟨s, s0, e⟩ := par z z' ⟨t, a, expSym_2 b g⟩
        obtain ⟨-, -, s', s1, e'⟩ := (C.ex 3 σ three_pos dvd_rfl powMemAddSubmonoid).2 z z' t a (C.wf _ _ _ _ a).2.2.1
        exact ⟨s * s', mul_ne_zero s0 s1, funext fun l => (congrArg₂ (· * ·) (congrFun e l.1) (congrFun e' l.2)).trans
          ((mul_mul_mul_comm _ _ _ _).trans (congrArg _ (map_mul σ _ _).symm))⟩) hI
        (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
      exact ⟨_, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), funext this⟩
    obtain ⟨s, s0, e⟩ := par _ _ ⟨u, mk, expSym_3⟩
    obtain ⟨j, n⟩ := ne _ hy
    obtain ⟨J, hJImpl⟩ := nz F' (fun i => (isHomogeneousIdentity i).2) _ hy' j ((congrFun e j).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
    obtain ⟨l, nlImpl⟩ := Function.ne_iff.1 (B.model.ne _ hy')
    have t := fun l => (differentiableAtGtTop _).1 (B.differentiableAtGtTop l).1
    rw [valuationIff_37 c hc ce h] at o
    refine (valuationIff_37 c hc ce h').2 (subringAlgebraicNumbers.evalLePow (((addGt_136 (f := G F' (i, l)) (G := G F' ∘ J) h' ((differentiableAtGtTop _).1 (subInProof_11 _).2.1.1 _ h')
      (fun _ => (differentiableAtGtTop _).1 (subInProof_11 _).2.1.1 _ h') (mul_eq_zero_of_left ((congrFun e i).trans (mul_eq_zero_of_right s
        ((map_eq_zero σ).2 (o.eq_zero_imp.self_of_nhds (by simp))))) _) hJImpl fun a => ?_).congr_left
          fun _ => mul_comm _ _)) (t l _ h').continuousAt nlImpl)
    rw [← Function.comp_update, ← valuationIff_37 c hc ce h']
    refine ih _ _ (fun J => pderivDivisibility c (G F ∘ J)) (fun J => pderivDivisibility c (G F' ∘ J)) (fun J => ⟨subringPderivDivisibility c wo fun _ => (subInProof_11 _).1,
      subringPderivDivisibility c wo fun _ => (subInProof_11 _).2⟩) (fun x hx => (ne x hx).elim (nz F (fun i => (isHomogeneousIdentity i).1) x hx)) gp _ ?_
    beta_reduce
    rw [valuationIff_37 c hc ce h, Function.comp_update]
    exact pderivDivisibilityGt_2 (G := G F ∘ J) h ((differentiableAtGtTop _).1 (subInProof_11 _).1.1.1 _ h) (fun _ => (differentiableAtGtTop _).1 (subInProof_11 _).1.1.1 _ h)
      ((o.mul (t l _ h).continuousAt).congr_left fun _ => mul_comm _ _) a

end PureShimura.IsAlgebraicSubringCondition_2.Q
