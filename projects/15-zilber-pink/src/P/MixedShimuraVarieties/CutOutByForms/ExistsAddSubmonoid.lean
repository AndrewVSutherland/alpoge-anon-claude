import P.PureShimuraBounds.ZariskiClosureBounds.FromBlocksApplyDim

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.E
open Matrix PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory Filter
open MixedShimura.S hiding vEqZero_6 addSubmonoidInProof
open PureShimuraBounds (ContainsSpecialLinearImpl A IsAlgebraicSubringCondition MvPolynomialMatrixCondition LstSubgroupCondition contDiffAtEqFderiv intermediateFieldInProof_9)
variable {s : Sc} {n m g r i j l R : ℕ} {D : Datum n}

theorem existsSubmodule_37 [u : submoduleInProof_25 s D.L 0] [CsImpl ℚ s D.w 0] : ∃ (m : ℕ) (L' : LieLattice m), ∃ α β, InrInlCondition_2 D L' α β ∧ submoduleInProof_25 s L' 60 ∧ CsImpl ℚ s α 60 := by
  have := u.dim
  obtain ⟨M, _, hM⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℚ, CsImpl ℚ s M 11 ∧ ∀ x, M *ᵥ x = 0 ↔ subgroupEquiv_4 D ℚ * ad D.L ℚ x = 0 :=
    ⟨of fun p k => (subgroupEquiv_4 D ℚ * (D.L.c k).map (Int.cast : ℤ → ℚ)) p.1 p.2, ⟨integralBound s _⟩, fun x => by
      simp [funext_iff, ← Matrix.ext_iff, ad, Matrix.mul_sum, Matrix.sum_apply, mulVec, dotProduct, mul_comm (x _)]⟩
  obtain ⟨m, l, p, d, a⟩ := mvPolynomialIffEval M
  have : mulIdentity s m 0 := ⟨l.trans (subgroupEquivEval s _ 0)⟩
  have : CsImpl ℚ s (M.submatrix p id) 11 := ⟨integralBound s _⟩
  replace a := fun x => (a x).trans (hM x)
  generalize M.submatrix p id = α at *
  obtain ⟨β, _, b⟩ : ∃ β : Matrix (Fin n) (Fin m) ℚ, CsImpl ℚ s β 22 ∧ α * β = 1 :=
    have : CsImpl ℚ s (α * αᵀ) 13 := ⟨integralBound s _⟩
    ⟨αᵀ * (α * αᵀ)⁻¹, ⟨integralBound s _⟩, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩
  choose c hc using fun i j k => den ForAllDataInProof.denIsIntegral (coeffGt s 31 (q := (α * ad D.L ℚ (β *ᵥ Pi.single i 1) * β) j k))
  have inlInr_2 : ((s.mvPolynomialInProof_3 31).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : CsImpl ℚ s ((s.mvPolynomialInProof_3 31).factorial : ℚ) 33 := inferInstance
  generalize ((s.mvPolynomialInProof_3 31).factorial : ℚ) = N at *
  have b' : (N⁻¹ • α) * (N • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ inlInr_2, b]
  have a' : ∀ x, (N⁻¹ • α) *ᵥ x = 0 ↔ _ := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero inlInr_2), a]
  obtain ⟨L', q⟩ := algebraMapIdentity_117 (L := D.L) b' (fun x y h => by
    rw [a'] at h ⊢
    rw [mulIdentity_3, mul_sub, ← mul_assoc, ← mul_assoc, h, ← subgroupEquivIdentity_6, mul_assoc _ _ (ad _ _ y), h]; simp) (fun i => of (c i)) fun i => by
      rw [smul_mulVec, matrixMapSmulEq, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ inlInr_2, Matrix.mul_smul]
      exact Matrix.ext (hc i)
  refine ⟨m, L', _, subgroupEquiv_4 D ℚ * (N • β), ⟨by rw [← Matrix.mul_assoc, aevalEqCoeff fun x => (a' x).2, b'], by rw [← Matrix.mul_assoc, subgroupEquivIdentity_3], a', q⟩,
    ⟨subgroupEquivEval s _ _, fun i j k => rBound_16 ForAllDataInProof.denIsIntegral ?_⟩, ⟨integralBound s _⟩⟩
  have := coeffGt s 60 (q := (N⁻¹ • α * ad D.L ℚ ((N • β) *ᵥ Pi.single i 1) * N • β) j k)
  rw [q, mulVec_mulVec, Matrix.mul_assoc, b', one_mulVec, Matrix.mul_one] at this
  simpa [ad, Pi.single_apply] using this
variable (B : ContainsSpecialLinearImpl R) [u : submoduleInProof_25 (sAImpl B) D.L 0] [CsImpl ℚ (sAImpl B) D.w 0] {y : MatrixMvPolynomialCondition n ℝ} (h : SubRelCondition D y)
include h
theorem dimForAllData {L' : LieLattice m} {α β} (a : InrInlCondition_2 D L' α β) [CsImpl ℚ (sAImpl B) α 0] [CsImpl ℝ (sAImpl B) (mvPolynomialInProof_5 ℝ α *ᵥ y) 0] : MvPolynomialMatrixCondition ℝ (A 60 R) y := by
  have := u.dim
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl B
  have d : ∃ k ≤ 50, logDet intermediateFieldInProof_9 (sAImpl B) (fun _ (p : MatrixMvPolynomialCondition n ℝ × Unit) => SubRelCondition D p.1 ∧ mvPolynomialInProof_5 ℝ α *ᵥ p.1 = mvPolynomialInProof_5 ℝ α *ᵥ y) k := by
    unfold MixedShimura.SubRelCondition
    refine ⟨_, ?_, inferInstance⟩
    decide
  obtain ⟨k, l, d⟩ := d
  have : mulIdentity (sAImpl B) (contDiffAtEqFderiv ℝ (MatrixMvPolynomialCondition n ℝ)) 55 := ⟨subgroupEquivEval _ _ _⟩
  refine (elimBound ForAllDataInProof.intermediateFieldSubalgebraGt_3 ForAllDataInProof.algebraicIndependentAlgebraic_2 B (d.comp _ _ _ (h' := detNeAlgebraMap d.c)).up ⟨h, rfl⟩ ?_).al
  have f : ∀ x, Continuous fun z => (1 + ad D.L ℝ (z - x) ^ 2).det := fun x => (continuous_const.add
    (((matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_sub_right x)).pow 2)).matrix_det
  obtain ⟨t, -, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => {x})
    (s := {z | SubRelCondition D z ∧ mvPolynomialInProof_5 ℝ α *ᵥ z = mvPolynomialInProof_5 ℝ α *ᵥ y}) fun x m => eventually_nhdsWithin_iff.2
      (((f x).continuousAt.eventually_ne (y := 0) (by simp [valueEqZero])).mono fun z o m' => by
      have q : mvPolynomialInProof_5 ℝ α *ᵥ (z - x) = 0 := by rw [mulVec_sub, m.2, m'.2, sub_self]
      have e : ad D.L ℝ (z - x) = 0 := ((isUnit_iff_isUnit_det _).2 o.isUnit).mul_left_eq_zero.1 (by
        linear_combination (norm := noncomm_ring) a.expIdentity m'.1 m.1 q)
      exact sub_eq_zero.1 (a.zeroLocusGt h (sub_mem (S := Submodule ℝ _) m'.1.1 m.1.1) q (by simp [traceIdentity, e]) (by simp [traceIdentity, e])))
  exact c.mono (e.trans (Set.biUnion_of_singleton t).le)
theorem existsAddSubmonoid_2 [CsImpl ℝ (sAImpl B) y 0] : ∃ r ≤ n + 1, ∃ χ : Fin r → MatrixMvPolynomialCondition n ℚ, (∀ j, S.addSubmonoidInProof D y (ofRealIdentity_3 ℝ (χ j))) ∧ SubmoduleLiftCondition D χ ∧ MvPolynomialMatrixCondition ℚ (A 45 R) χ := by
  have := u.dim
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl B
  obtain w | w := minAnalyticAt h
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩, fun j => j.1.elim0⟩
  obtain ⟨χ, c, p⟩ := ForAllDataInProof.idealMembership_2 (Fin n) _ (S.addSubmonoidInProof D y) ((sAImpl B).factorialBoundIdentity 30) (subgroupEquivEval _ _ _) (mvPolynomialValuationSubring (sAImpl B) 30 (S := fun _ χ =>
    ∀ v ∈ grImpl D.L D.w ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v))
    ⟨_, mem_interior_iff_mem_nhds.2 (addSubmonoidInProof_5 fun u q => (h.2.2.1.choose_spec u q).2)⟩
  rw [show A 5 ((sAImpl B).mvPolynomialInProof_3 30) = (sAImpl B).mvPolynomialInProof_3 35 from addIdentity_4 5 30 R] at c p
  have : CsImpl ℚ (sAImpl B) χ 35 := ⟨fun y => c y.1⟩
  have inlInr_2 : 0 < (sAImpl B).mvPolynomialInProof_3 35 := P.starIdentity ((sAImpl B).factorialBoundIdentity _)
  have : mulIdentity (sAImpl B) ((sAImpl B).mvPolynomialInProof_3 35) 35 := inferInstance
  generalize (sAImpl B).mvPolynomialInProof_3 35 = N at *
  refine ⟨n + 1, le_rfl, Fin.cons χ fun i => χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1, Fin.cases (p _ ((dist_self _).trans_le (by positivity)))
    fun i => p _ ((dist_pi_le_iff (by positivity)).2 fun j => ?a), .inr ⟨n.succ_ne_zero, w, N, fun i => ⟨i.succ, 0, fun x => ?b⟩⟩,
    fun ⟨j, z⟩ => Fin.cases (coeffGt (sAImpl B) 45 (q := χ z.1)) (fun i => coeffGt (sAImpl B) 45 (q := (χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1 : MatrixMvPolynomialCondition n ℚ) z.1)) j⟩
  case a =>
    by_cases e : j = i <;> simp [MixedShimura.ofRealIdentity_3, e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp; ring
end MixedShimuraBounds.E
