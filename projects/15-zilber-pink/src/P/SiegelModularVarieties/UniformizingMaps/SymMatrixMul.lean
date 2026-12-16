import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.CastAddSym
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.submoduleInProof_31
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
variable {G g r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def subalgebraInProof_19 (f : E → Matrix m n ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem subalgebraInProof_19.mul [Fintype m] {f : E → Matrix l m ℂ} {k : E → Matrix m n ℂ} (h : subalgebraInProof_19 f x) (h' : subalgebraInProof_19 k x) :
    subalgebraInProof_19 (fun y => f y * k y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ => (h i a).mul (h' a j)
variable [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ}
theorem subalgebraInProof_19.det (h : subalgebraInProof_19 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem subalgebraInProof_19.fderivIdentity (h : subalgebraInProof_19 f x) (h0 : (f x).det ≠ 0) : subalgebraInProof_19 (fun y => (f y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine (h.det.inv h0).mul (subalgebraInProof_19.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]
theorem subalgebraInProof_19.natDegreeNeEval (h : subalgebraInProof_19 f x) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (c : Matrix n n ℂ) : AnalyticAt ℝ (fun y => φ (f y - c)) x :=
  (((LinearMap.toContinuousLinearMap (φ ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).restrictScalars ℝ).analyticAt _).comp
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (h i j).sub (analyticAt_const (v := c i j)))
end

theorem subalgebraGtMatrix_2 (x : submoduleInProof_9 G) : subalgebraInProof_19 (fun y => matrixInProof_37 (sym y)) x := by
  rintro (i | i) j
  · simp only [matrixInProof_37, fromRows_apply_inl, symIdentity_31]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : matrixInProof_34 G => ℂ) _).analyticAt x
  · exact analyticAt_const (v := (1 : Pt G) i j)
theorem subalgebraGtSym (modelInProof : DetMatrixCondition) {x : submoduleInProof_9 (g + r)} (hx : sym x ∈ detEqUniv g r) : subalgebraInProof_19 (fun y => grImpl (sym y)) x := by
  have h : subalgebraInProof_19 (fun y : submoduleInProof_9 (g + r) => vEqZero (sym y)) x := by
    rintro i (j | j)
    · exact subalgebraGtMatrix_2 x i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [vEqZero, fromCols_apply_inr, of_apply, Fin.addCases_left, Fin.addCases_right]
      · exact AnalyticAt.comp (g := conjCLE) (conjCLE.analyticAt _) (subalgebraGtMatrix_2 x i (Fin.castAdd r j))
      · exact analyticAt_const
  have h' : subalgebraInProof_19 (fun _ : submoduleInProof_9 (g + r) => (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ)) x := fun _ _ => analyticAt_const
  unfold grImpl
  exact subalgebraInProof_19.mul (subalgebraInProof_19.mul h h') (subalgebraInProof_19.fderivIdentity h (modelInProof g r _ hx).1)

theorem subspaceForallMemDualAnnihilator : IdealConditionLieCondition := by
  intro _ c2 modelInProof _ g r 𝔩 T
  have k := Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (OptimalSubvarieties.integralBound 𝔩)
  refine ⟨fun d e _ _ h S Γ H ⟨finsuppStrictBound, σ, h1, h2⟩ q hq => ⟨H.mem q hq, (k _).1 fun φ hφ => ?_⟩,
    fun α Δ h1 h2 h3 u hu h4 t ht => ⟨h3 t ht, (k _).1 fun φ hφ => ?_⟩⟩
  · exact c2 _ d e h S Γ H.evalEqFderiv H.conn.2 (fun p => φ (grImpl (sym p.2.1) - grImpl T)) (fun p hp =>
      AnalyticAt.comp (f := fun p : inrIdentitySubmodule (g + r) d e => p.2.1) ((subalgebraGtSym modelInProof (H.mem p hp)).natDegreeNeEval φ _)
        (analyticAt_fst.comp analyticAt_snd)) ⟨finsuppStrictBound, σ, h1, h2.mono fun w hw => ⟨hw.1, (k _).2 hw.2.2 φ hφ⟩⟩ q hq
  · exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (grImpl (sym (α t)) - grImpl T))
      (fun s hs => ((subalgebraGtSym modelInProof (h3 s hs)).natDegreeNeEval φ _).comp (h2 s hs).restrictScalars) h1 hu
      (h4.mono fun s hs => (k _).2 hs.2 φ hφ) ht

theorem subringIdentity (T T' : Pt G) : matrixInProof_36 T * matrixInProof_37 T' = T' - T := by
  rw [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
theorem matrixIdentity_997 {T : Pt (g + r)} (h : (vEqZero T).det ≠ 0) : matrixInProof_36 T * grImpl T = -I • matrixInProof_36 T := by
  have e : matrixInProof_36 T * vEqZero T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) = -I • (matrixInProof_36 T * vEqZero T) := by
    rw [vEqZero, mul_fromCols, subringIdentity, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [grImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ h.isUnit]

theorem selfOfNhdsContinuous : IdealConditionCoreConditionCondition := by
  intro _ modelInProof _ g r 𝔩 α hα h
  have h0 := h.self_of_nhds.1
  have hs : Continuous (sym : submoduleInProof_9 (g + r) → _) := continuous_matrix fun i j => by
    simp only [symIdentity_31]; exact continuous_apply _
  have t1 := (hs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hα.differentiableAt.hasDerivAt)
  have t2 : Tendsto (fun t => grImpl (sym (α t))) (𝓝[≠] 0) (𝓝 (grImpl (sym (α 0)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (subalgebraGtSym modelInProof h0 i j).continuousAt.tendsto.comp hα.continuousAt)
  have hc : Continuous fun p : matrixSymplecticGroup (g + r) ℂ × Pt (g + r) => (2 * I) • p.2 -
      matrixInProof_36 (sym (α 0)) * (p.1 - grImpl (sym (α 0))) * (fromRows (1 : Pt (g + r)) (0 : Pt (g + r)) * p.2) := by
    have c1 : Continuous fun p : matrixSymplecticGroup (g + r) ℂ × Pt (g + r) => (2 * I) • p.2 := continuous_snd.const_smul (2 * I)
    have c2 : Continuous fun p : matrixSymplecticGroup (g + r) ℂ × Pt (g + r) => p.1 - grImpl (sym (α 0)) := continuous_fst.sub continuous_const
    exact c1.sub (((continuous_const (y := matrixInProof_36 (sym (α 0)))).matrix_mul c2).matrix_mul
      ((continuous_const (y := fromRows (1 : Pt (g + r)) (0 : Pt (g + r)))).matrix_mul continuous_snd))
  have := (evalEqCoeff 𝔩 (sym (α 0))).closed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp (t2.prodMk_nhds t1)) (by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    have a1 : matrixInProof_36 (sym (α 0)) * (grImpl (sym (α t)) - grImpl (sym (α 0))) * matrixInProof_37 (sym (α 0)) ∈ evalEqCoeff 𝔩 (sym (α 0)) := by
      refine Submodule.span_induction (p := fun A _ => matrixInProof_36 (sym (α 0)) * A * matrixInProof_37 (sym (α 0)) ∈ evalEqCoeff 𝔩 (sym (α 0)))
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht.2
      · rintro _ ⟨A, hA, rfl⟩; exact Submodule.subset_span ⟨A, hA, rfl⟩
      · rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ha hb
      · rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    have a2 : grImpl (sym (α t)) * matrixInProof_37 (sym (α t)) = I • matrixInProof_37 (sym (α t)) := (((modelInProof g r _ ht.1).2.1 _).2 rfl).1
    have a3 : sym (t⁻¹ • (α (0 + t) - α 0)) = t⁻¹ • (sym (α t) - sym (α 0)) := by ext i j; simp [symIdentity_31]
    have a4Impl : fromRows (1 : Pt (g + r)) (0 : Pt (g + r)) * (sym (α t) - sym (α 0)) = matrixInProof_37 (sym (α t)) - matrixInProof_37 (sym (α 0)) := by
      rw [fromRows_mul]; ext (i | i) j <;> simp [matrixInProof_37]
    have ackBound_2 : matrixInProof_36 (sym (α 0)) * (grImpl (sym (α t)) - grImpl (sym (α 0))) * matrixInProof_37 (sym (α t)) = (2 * I) • (sym (α t) - sym (α 0)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, matrixIdentity_997 (modelInProof g r _ h0).1, Matrix.mul_smul, Matrix.smul_mul, subringIdentity]
      module
    simp only [Function.comp_apply]
    rw [a3, Matrix.mul_smul, Matrix.mul_smul, a4Impl, Matrix.mul_sub _ (matrixInProof_37 _), ackBound_2, smul_comm (2 * I), ← smul_sub, sub_sub_cancel]
    exact Submodule.smul_mem _ _ a1)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)).1 this

end OptimalSubvarieties.UniformizingMaps.submoduleInProof_31
