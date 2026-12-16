import P.TranscendenceValuations.AckermannDegreeBounds.IsHomogeneousXAevalX
import P.TranscendenceValuations.AckermannDegreeBounds.DenseSnoc
import P.TranscendenceValuations.AckermannDegreeBounds.BindPre
set_option autoImplicit false

namespace SmallPointsDescent.G
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination UniformBoundedness.ModelEmbZetaZetaData Matrix
open UniformBoundedness.mvPolynomialMatrix (elimEqMonomial isHomogeneousInProof_25 mvPolynomialIdentity_62)
attribute [local irreducible] iteratedTower
variable {M κ δ k G : ℕ} {D : IsSymmSubCondition M κ δ}
def SubmoduleMatrixCondition (x : SubmoduleSubringCarrier M) : Prop := ∀ j, ∃ q : ℚ, x j = q

theorem natDegreeNeEval (ok : D.SubringLamCondition k G) (valuationBound : D.PrimrecConstCondition) {a b : Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier} (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (differentiableOnIdentity : ∀ j, bind₁ b (a j) = X j) (boundedDegreePolynomial : ∀ j, bind₁ a (b j) = X j) (aevalMemSubmodule : ∀ x, SubmoduleMatrixCondition x → SubmoduleMatrixCondition (matrixInProof_44 a x)) (normLeC : ∀ x, SubmoduleMatrixCondition x → SubmoduleMatrixCondition (matrixInProof_44 b x)) :
    ∃ D' : IsSymmSubCondition M κ δ, D'.SubringLamCondition k G ∧ D'.PrimrecConstCondition ∧ ∀ y ∈ D'.P 1, matrixInProof_44 a y ∈ D.P 1 := by
  obtain ⟨F, hF⟩ : ∃ F : Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier, ∀ j, F j = bind₁ a (bind₁ D.F (b j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = D.I.comap (bind₁ b) := ⟨_, rfl⟩
  have iffIdealMemSpanSingleton : ∀ P, P ∈ I ↔ bind₁ b P ∈ D.I := fun P => by rw [hI, Ideal.mem_comap]
  have iooCarrier : ∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L] (y : Fin (M + 1) → L), matrixInProof_44 a (eNNRealIdentity F y) = eNNRealIdentity D.F (matrixInProof_44 a y) := fun L _ _ y => by
    rw [show eNNRealIdentity F y = matrixInProof_44 b (eNNRealIdentity D.F (matrixInProof_44 a y)) from funext fun j => by
      rw [eNNRealIdentity, hF, ← aevalIdentity_116, ← aevalIdentity_116]; rfl, matrixEqX_5 differentiableOnIdentity]
  have eVImpl : ∀ y : SubmoduleSubringCarrier M, I ≤ colLeSpan AlgebraicClosureCarrier y ↔ D.I ≤ colLeSpan AlgebraicClosureCarrier (matrixInProof_44 a y) := fun y => ⟨fun h P p => (aevalIdentity_116 a y P).trans (h ((iffIdealMemSpanSingleton _).2 (by
    rwa [bindEqG differentiableOnIdentity]))), fun h P p => (congrArg (aeval · P) (matrixEqX_5 boundedDegreePolynomial y)).symm.trans ((aevalIdentity_116 b _ P).trans (h ((iffIdealMemSpanSingleton P).1 p)))⟩
  have e0 : ∀ y : SubmoduleSubringCarrier M, matrixInProof_44 a y = 0 → y = 0 := fun y h => by rw [← matrixEqX_5 boundedDegreePolynomial y, h, matrixEqZero_19 hb]
  have := D.prime
  let D' : IsSymmSubCondition M κ δ := ⟨D.two, D.pos, I, hI ▸ Ideal.IsPrime.comap _, fun P p m => by
      rw [iffIdealMemSpanSingleton, ← homogeneousComponentEqBind_2 hb]; exact D.hom _ ((iffIdealMemSpanSingleton P).1 p) m,
    ((Ideal.quotientEquivAlgOfEq AlgebraicClosureCarrier (Ideal.ext fun P => (iffIdealMemSpanSingleton P).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ AlgebraicClosureCarrier D.I).comp (bind₁ b))
        ((Ideal.Quotient.mkₐ_surjective AlgebraicClosureCarrier D.I).comp fun P => ⟨_, bindEqG differentiableOnIdentity P⟩))).trdeg_eq.trans D.dim,
    F, fun j => by
      have := (hb j).aeval D.F D.isHomogeneousInProof
      rw [mul_one] at this
      rw [hF]
      exact bindIsHomogeneous ha this, fun P p => by
      rw [iffIdealMemSpanSingleton, bind₁_bind₁, show (fun j => bind₁ b (F j)) = fun j => bind₁ D.F (b j) from funext fun j => by rw [hF, bindEqG differentiableOnIdentity],
        ← bind₁_bind₁]
      exact D.maps _ ((iffIdealMemSpanSingleton P).1 p),
    fun y h z => e0 y (D.nd _ ((eVImpl y).1 h) (by rw [← iooCarrier, z, matrixEqZero_19 ha]))⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v : SubmoduleSubringCarrier M, affineHeightImpl (matrixInProof_44 a v) ≤ affineHeightImpl v + C := hupImpl a ha
  obtain ⟨C', hC'⟩ : ∃ C : ℝ, ∀ v : SubmoduleSubringCarrier M, affineHeightImpl (matrixInProof_44 b v) ≤ affineHeightImpl v + C := hupImpl b hb
  have ePImpl : ∀ l y, y ∈ D'.P l ↔ matrixInProof_44 a y ∈ D.P l := fun l y => ⟨fun h => ⟨mt (e0 y) h.1, (eVImpl y).1 h.2.1, aevalMemSubmodule y h.2.2.1,
      h.2.2.2.map (Z := fun v w => matrixInProof_44 a v = w) (C := C) (fun v w e => (iooCarrier _ v).trans (congrArg _ e)) (fun v w e => by rw [← e]; exact hC v) rfl⟩,
    fun h => ⟨fun z => h.1 (by rw [z, matrixEqZero_19 ha]), (eVImpl y).2 h.2.1, (congrArg SubmoduleMatrixCondition (matrixEqX_5 boundedDegreePolynomial y)).mp (normLeC _ h.2.2.1),
      h.2.2.2.map (Z := fun w v => matrixInProof_44 a v = w) (C := C') (fun w v e => (iooCarrier _ v).trans (congrArg _ e))
        (fun w v e => by rw [← matrixEqX_5 boundedDegreePolynomial v, e]; exact hC' w) rfl⟩⟩
  refine ⟨D', ⟨ok.le, fun y h => (eVImpl y).2 (ok.cut _ fun P p d => ?_), fun y h => (ok.adjoinLeSubmodule _ ((ePImpl _ y).1 h)).imp fun c u => (ePImpl _ _).2 (by
      rwa [matrixIdentity_71 ha, pow_one, show D'.F = F from rfl, iooCarrier]), fun H ⟨u, e, l, v⟩ => ?_⟩, ⟨fun P p l => ?_, fun L _ _ x φ V e t hφ v w => ?_⟩,
    fun y => (ePImpl 1 y).1⟩
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m u => (aevalIdentity_116 a y _).trans (h _ ((iffIdealMemSpanSingleton _).2 (by rw [bindEqG differentiableOnIdentity]; exact D.hom P p m))
      ((bindIsHomogeneous ha (homogeneousComponent_isHomogeneous m P)).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 u).trans d)))
  · obtain ⟨x, p, q⟩ := ok.dense (bind₁ b H) ⟨mt (iffIdealMemSpanSingleton H).2 u, e, l, bindIsHomogeneous hb v⟩
    exact ⟨matrixInProof_44 b x, (ePImpl _ _).2 (by rwa [matrixEqX_5 differentiableOnIdentity]), (aevalIdentity_116 b x H).trans_ne q⟩
  · rw [← bindEqG boundedDegreePolynomial P, valuationBound.1 _ ((iffIdealMemSpanSingleton P).1 p) (bindIsHomogeneous hb l), map_zero]
  have s : ∀ j, x j ∈ Submodule.span AlgebraicClosureCarrier (Set.range (matrixInProof_44 a x)) := fun j => congrFun (matrixEqX_5 boundedDegreePolynomial x) j ▸ aevalMemSubmodule_4 (hb j) (matrixInProof_44 a x)
  refine (valuationBound.2 L (matrixInProof_44 a x) φ V (Ideal.ext fun P => (Eq.congr_left (aevalIdentity_116 a x P)).trans ((Ideal.ext_iff.1 e _).trans ((iffIdealMemSpanSingleton _).trans (by
      rw [bindEqG differentiableOnIdentity])))) (eq_top_iff.2 (t.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun j =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (matrixInProof_44 a x))).toSubalgebra)).2
      (IntermediateField.subset_adjoin _ _) (s j))))) ?_ (fun c u O o => (v c u O o).trans (Finset.sup_le fun j _ => submoduleMembership_66 o (s j))) w).trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aevalMemSubmodule_4 (ha j) x))
  rw [← iooCarrier, ← show φ ∘ x = eNNRealIdentity F x from hφ]
  exact funext fun j => by rw [Function.comp_apply, matrixInProof_44, comp_aeval_apply]; rfl

theorem totalDegreeEqAeval (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ) (x : SubmoduleSubringCarrier M) (h : SubmoduleMatrixCondition x) : SubmoduleMatrixCondition (A.map (algebraMap ℚ AlgebraicClosureCarrier) *ᵥ x) := fun j => by
  choose q hq using h
  exact ⟨(A *ᵥ q) j, by rw [show x = algebraMap ℚ AlgebraicClosureCarrier ∘ q from funext hq, ← RingHom.map_mulVec]; rfl⟩

theorem differentiableAtEqToP (det : CardFiniteDimensionalCondition) : DetCondition_2 := fun M κ δ D k G ok g U valuationBound coverInProof_2 g0Impl U1Impl low => by
  have := ok.le
  have := D.two
  have li : ∀ c : Fin (M + 1) → AlgebraicClosureCarrier, ∑ l, C (c l) * X l ∈ D.I → c = 0 := fun c h => funext fun i => by
    simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) (valuationBound.1 _ h (.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _))
  obtain ⟨y, y1Impl, y2⟩ := matrixInProof_20.fieldIdentity (isHomogeneous_X AlgebraicClosureCarrier) li ok.dense (g := 0) (H := 1) ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, le_rfl,
    isHomogeneous_one _ _⟩ (by omega)
  simp only [eval_X] at y2
  obtain ⟨B, hB⟩ : ∃ B, B = (of y)ᵀ.adjugate := ⟨_, rfl⟩
  have constantZeroImpl : B.det ≠ 0 := by rw [hB, det_adjugate, det_transpose]; exact pow_ne_zero _ y2
  obtain ⟨z, z1Impl, z2Impl⟩ := ok.dense _ (matrixInProof_20.impPrime_2 (matrixInProof_20.cardInProof_66 (g := 1) (H := fun i => ∑ l, C (B i l) * X l) fun i =>
    ⟨fun q => constantZeroImpl (det_eq_zero_of_row_eq_zero i (congrFun (li _ q))), 1, le_rfl, .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _⟩)
      (by rw [Fintype.card_fin]; omega))
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at z2Impl
  replace z2Impl : ∀ i, (B *ᵥ z) i ≠ 0 := z2Impl
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℚ, A.map (algebraMap ℚ AlgebraicClosureCarrier) = diagonal (fun i => ((B *ᵥ z) i)⁻¹) * B := by
    choose q hq using fun i => (y1Impl i).1.2.2.1
    have e : B = (of q)ᵀ.adjugate.map (algebraMap ℚ AlgebraicClosureCarrier) := by
      rw [hB, show (of y)ᵀ = (algebraMap ℚ AlgebraicClosureCarrier).mapMatrix (of q)ᵀ from Matrix.ext fun i j => hq j i, ← RingHom.map_adjugate]; rfl
    choose r hr using totalDegreeEqAeval (of q)ᵀ.adjugate z z1Impl.2.2.1
    exact ⟨of fun i j => (r i)⁻¹ * (of q)ᵀ.adjugate i j, Matrix.ext fun i j => by rw [diagonal_mul, e, hr]; simp⟩
  have A0Impl : IsUnit A.det := Ne.isUnit ((map_ne_zero (algebraMap ℚ AlgebraicClosureCarrier)).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (z2Impl i)) constantZeroImpl))
  have ev : ∀ (N : Matrix (Fin (M + 1)) _ AlgebraicClosureCarrier) (x : SubmoduleSubringCarrier M), matrixInProof_44 (fun i => elimEqMonomial (N i) X) x = N *ᵥ x := fun N x => funext fun i => mvPolynomialIdentity_62 _ _
  have lieLeNorm : ∀ N N' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ, N * N' = 1 → ∀ j, bind₁ (fun i => elimEqMonomial (N'.map (algebraMap ℚ AlgebraicClosureCarrier) i) X)
      (elimEqMonomial (N.map (algebraMap ℚ AlgebraicClosureCarrier) j) X) = X j := fun N N' e j => MvPolynomial.funext fun x => by
    rw [KillingFormToSubmoduleCondition.evalIdentity_47, mvPolynomialIdentity_62, eval_X, show KillingFormToSubmoduleCondition.matrixInProof_44 (fun i => elimEqMonomial (N'.map (algebraMap ℚ AlgebraicClosureCarrier) i) X) x = N'.map (algebraMap ℚ AlgebraicClosureCarrier) *ᵥ x from
      funext fun i => mvPolynomialIdentity_62 _ _]
    exact (congrFun (mulVec_mulVec x _ _) j).trans (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  obtain ⟨D', o, m, p⟩ := natDegreeNeEval ok valuationBound (fun j => isHomogeneousInProof_25 _ (isHomogeneous_X AlgebraicClosureCarrier)) (fun j => isHomogeneousInProof_25 _ (isHomogeneous_X AlgebraicClosureCarrier))
    (lieLeNorm _ _ (nonsing_inv_mul A A0Impl)) (lieLeNorm _ _ (mul_nonsing_inv A A0Impl)) (fun x h => by rw [ev]; exact totalDegreeEqAeval _ x h) fun x h => by rw [ev]; exact totalDegreeEqAeval _ x h
  refine ⟨D', o, m, fun v h => ?_⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ D.P 1, ∀ i, v i = ((B *ᵥ z) i)⁻¹ * (B *ᵥ x) i := ⟨_, p v h, fun i => by
    refine Eq.trans ?_ (mulVec_diagonal (fun i => ((B *ᵥ z) i)⁻¹) _ i)
    rw [mulVec_mulVec, ← hA, ev, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv A A0Impl,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]⟩
  obtain ⟨j, v0⟩ := Function.ne_iff.1 h.1
  replace v0 : v j ≠ 0 := v0
  have U0Impl := zero_le_one.trans U1Impl
  have natDegreeBound : ∀ w i, (of fun l => if l = i then w else y l).det = (B *ᵥ w) i := fun w i => by
    rw [hB, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
    exact congrArg Matrix.det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [updateRow_apply, e])
  have c : ((M + 1) * (2 * (M + 1) * (1 + (M + 1))) : ℕ) ≤ T 4 k := cMFieldProperties 3 0 ((Le.subInProof_2 (cardLeMinpoly 0)).mul
    ((Le.mul Le.ackBound (Le.subInProof_2 (cardLeMinpoly 0))).mul (Le.subInProof_2 (cardLeMinpoly 0))))
  rw [one_mulVec, ← affineHeightIdentity v (inv_ne_zero v0)]
  refine ((affineHeightBound (Fin.cons 1 ((v j)⁻¹ • v) : Fin (M + 2) → AlgebraicClosureCarrier) Fin.succ).trans ((matrixInProof_20.hv0Impl _).trans (Finset.sum_le_card_nsmul _ _
    (2 * (M + 1 : ℕ) * (U + (1 : ℕ) * (M + 1 : ℕ))) fun i _ => ?_))).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by linarith)))
  swap
  · rw [Finset.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 U1Impl) (show (0 : ℝ) ≤ (M + 1) * (M + 1) * (M + 1) by positivity)]
  by_cases i0 : v i = 0
  · refine le_trans ?_ (show (0 : ℝ) ≤ _ by positivity)
    have := affineHeightIdentity_4 ![1, (0 : AlgebraicClosureCarrier)] 2
    rw [show (fun i => ![1, (0 : AlgebraicClosureCarrier)] i ^ 2) = ![1, 0] from funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)] at this
    rw [Pi.smul_apply, i0, smul_zero]
    push_cast at this
    linarith
  have x0 : ∀ i, v i ≠ 0 → (B *ᵥ x) i ≠ 0 := fun i a => right_ne_zero_of_mul ((e i).symm.trans_ne a)
  let ν : Fin 2 × Fin (M + 1) → SubmoduleSubringCarrier M := fun u => if u = (0, j) then x else if u = (1, i) then z else y u.2
  have n : ∀ k, ν (0, k) = (if k = j then x else y k) ∧ ν (1, k) = (if k = i then z else y k) ∧
      ν (Equiv.swap (0, j) (1, i) (0, k)) = (if k = j then z else y k) ∧ ν (Equiv.swap (0, j) (1, i) (1, k)) = if k = i then x else y k :=
    fun k => ⟨by simp [ν], by simp [ν], by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have t := det _ 1 (g.submatrix (Equiv.funUnique _ _) (Equiv.funUnique _ _)) (fun _ => ν) (fun _ => Equiv.swap (0, j) (1, i)) U
    (by rwa [det_submatrix_equiv_self]) (fun l => by
      simp only [Fin.forall_fin_two, n, natDegreeBound]
      exact ⟨⟨x0 j v0, z2Impl j⟩, z2Impl i, x0 i i0⟩) (by linarith) fun u => by
      rw [submatrix_mulVec_equiv]
      refine (affineHeightBound _ _).trans (le_trans (le_of_eq ?_) (low (ν (u 0)) ?_))
      · exact congrArg (fun w => affineHeightImpl (g *ᵥ w)) (funext fun l => Fin.prod_univ_one _)
      · simp only [ν]
        split_ifs
        exacts [hx, D.normLeSingle (by omega) z1Impl, D.normLeSingle (by omega) (y1Impl _).1]
  simp only [Fin.prod_univ_two, n, natDegreeBound, Fin.sum_univ_one] at t
  refine le_trans (le_of_eq ?_) t
  rw [← affineHeightIdentity _ (mul_ne_zero (x0 j v0) (z2Impl i))]
  refine congrArg affineHeightImpl (funext (Fin.forall_fin_two.2 ⟨mul_one _, ?_⟩))
  show (B *ᵥ x) j * (B *ᵥ z) i * ((v j)⁻¹ * v i) = (B *ᵥ z) j * (B *ᵥ x) i
  rw [e i, e j, mul_inv, inv_inv, mul_mul_mul_comm, mul_left_comm ((B *ᵥ x) j), mul_inv_cancel₀ (x0 j v0), mul_one,
    mul_inv_cancel_left₀ (z2Impl i)]

end SmallPointsDescent.G
