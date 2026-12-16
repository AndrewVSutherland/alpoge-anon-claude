import P.PureShimuraVarieties.SymplecticEmbeddings.Clear
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealL
import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.PureShimuraVarieties.ProjectiveEmbeddings.ConstMulAtTopDiagPos
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SubLeftMulVecNeg

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open Filter Topology
section
variable {g : ℕ} {τ σ : Pt g}
theorem wt {A : Type} [Ring A] [Algebra ℂ A] {J N : A} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0)
    (h : J * N - N * J = (2 : ℂ) • s • N) : J * N = s • N ∧ N * N = 0 := by
  have a : N * J = -(J * N) := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 (show (2 * s) • (J * N + N * J) = 0 by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * N - N * j - J * h - h * J)).resolve_left (mul_ne_zero two_ne_zero s0))
  have c : J * N = s • N := smul_right_injective A (two_ne_zero (α := ℂ)) (show (2 : ℂ) • (J * N) = (2 : ℂ) • s • N by
    rw [← h, a, two_smul, sub_neg_eq_add])
  have d := mul_assoc N J N
  rw [a, c, neg_mul, smul_mul_assoc, mul_smul_comm, neg_eq_iff_add_eq_zero, ← add_smul] at d
  exact ⟨c, (smul_eq_zero.1 d).resolve_left (by rwa [add_self_eq_zero])⟩
theorem matrixIdentity_961 : matrixInProof_12 (J (Fin g) ℝ) = J (Fin g) ℂ := Matrix.map_J _ ofRealHom
theorem inlInr_3 (h : τ.IsSymm) : (matrixInProof_37 τ)ᴴ * J (Fin g) ℂ = matrixInProof_36 (grpOver τ) ∧ (matrixInProof_37 τ)ᵀ * J (Fin g) ℂ = matrixInProof_36 τ := by
  have : τᴴ = grpOver τ := by rw [conjTranspose, h.eq]; rfl
  rw [matrixInProof_37, conjTranspose_fromRows_eq_fromCols_conjTranspose, transpose_fromRows, J, fromCols_mul_fromBlocks,
    fromCols_mul_fromBlocks, this, h.eq]
  simp [matrixInProof_36]
theorem matrixEqZero_34 (σ τ : Pt g) : matrixInProof_36 σ * matrixInProof_37 τ = τ - σ := by rw [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
theorem mulEqDiagonal_2 (h : τ ∈ pNeEval g) : matrixInProof_12 (ofRealIdentity τ) * matrixInProof_12 (ofRealIdentity τ) = -1 ∧ matrixInProof_12 (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ ∧ matrixInProof_36 τ * matrixInProof_12 (ofRealIdentity τ) = -I • matrixInProof_36 τ ∧
    matrixInProof_36 (grpOver τ) * matrixInProof_12 (ofRealIdentity τ) = I • matrixInProof_36 (grpOver τ) := by
  obtain ⟨j1Impl, j2Impl, -, -, hValuationSubringGtPowerSeries⟩ := (coefficientNormInProof_2 g).1 τ h
  have e : matrixInProof_12 (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ := (hValuationSubringGtPowerSeries _).2 rfl
  have k : J (Fin g) ℂ * matrixInProof_12 (ofRealIdentity τ) = -((matrixInProof_12 (ofRealIdentity τ))ᵀ * J (Fin g) ℂ) := by
    rw [← matrixIdentity_961, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_500, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_right j2Impl]
  refine ⟨by rw [← map_mul, j1Impl, map_neg, map_one], e, ?_, ?_⟩
  · rw [← (inlInr_3 h.1).2, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_smul,
      Matrix.smul_mul, neg_smul]
  · rw [← (inlInr_3 h.1).1, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc,
      show (matrixInProof_12 (ofRealIdentity τ))ᵀ = (matrixInProof_12 (ofRealIdentity τ))ᴴ from Matrix.ext fun i j => (conj_ofReal _).symm, ← conjTranspose_mul, e,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
theorem aevalElim {κ : Type} {Y : Matrix κ (idealMvPowerSeries_2 g) ℂ} {J N : matrixSymplecticGroup g ℂ} {s : ℂ} (s0 : s ≠ 0) (a : Y * J = -s • Y) (b : J * N = s • N) :
    Y * N = 0 := by
  have := Matrix.mul_assoc Y J N
  rw [a, b, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (by rwa [add_self_eq_zero])
theorem yEqMatrix {κ : Type} {Y : Matrix (idealMvPowerSeries_2 g) κ ℂ} (h : matrixInProof_36 τ * Y = 0) : Y = matrixInProof_37 τ * Y.toRows₂ := by
  rw [← fromRows_toRows Y, matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [matrixInProof_37, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem yEqToCols {κ : Type} {Y : Matrix κ (idealMvPowerSeries_2 g) ℂ} (h : Y * matrixInProof_37 τ = 0) : Y = Y.toCols₁ * matrixInProof_36 τ := by
  rw [← fromCols_toCols Y, matrixInProof_37, fromCols_mul_fromRows, Matrix.mul_one, add_eq_zero_iff_neg_eq] at h
  rw [matrixInProof_36, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, h, fromCols_toCols]
theorem grpOverEqDet (τ : Pt g) : (τ - grpOver τ).det = (2 * I) ^ g * ((τ.map im).det : ℝ) := by
  rw [show τ - grpOver τ = (2 * I) • matrixInProof_12 (τ.map im) from Matrix.ext fun i j => (sub_conj _).trans (by
    simp [SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_199]; ring), det_smul, Fintype.card_fin]
  exact congrArg _ (ofRealHom.map_det _).symm
theorem grpOverNeZero_2 (h : τ ∈ pNeEval g) : (τ - grpOver τ).det ≠ 0 := by
  rw [grpOverEqDet]; simp [h.2.det_pos.ne']
theorem integralIdentity {M : matrixSymplecticGroup g ℝ} {W : Pt g} (h : matrixInProof_12 M * matrixInProof_37 τ = matrixInProof_37 σ * W) :
    M.det * (τ.map im).det = (σ.map im).det * ‖W.det‖ ^ 2 := by
  have k : ∀ τ : Pt g, (matrixInProof_37 τ).map (starRingEnd ℂ) = matrixInProof_37 (grpOver τ) := fun τ => by
    ext (i | i) j <;> simp [matrixInProof_37, grpOver, one_apply, apply_ite]
  have h' := congrArg (·.map (starRingEnd ℂ)) h
  simp only [Matrix.map_mul, k, show (matrixInProof_12 M).map (starRingEnd ℂ) = matrixInProof_12 M from Matrix.ext fun i j => conj_ofReal _] at h'
  have e : matrixInProof_12 M * fromCols (matrixInProof_37 τ) (matrixInProof_37 (grpOver τ)) = fromCols (matrixInProof_37 σ) (matrixInProof_37 (grpOver σ)) * fromBlocks W 0 0 (W.map (starRingEnd ℂ)) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, h, h']; simp
  replace e := congrArg det e
  simp only [matrixInProof_37, fromCols_fromRows_eq_fromBlocks, det_mul, det_fromBlocks_one₂₂, Matrix.mul_one, det_fromBlocks_zero₂₁,
    grpOverEqDet, show (matrixInProof_12 M).det = (M.det : ℝ) from (ofRealHom.map_det _).symm,
    show (W.map (starRingEnd ℂ)).det = starRingEnd ℂ W.det from ((starRingEnd ℂ).map_det _).symm, mul_conj'] at e
  rw [mul_left_comm, mul_assoc, mul_right_inj' (by simp)] at e
  exact_mod_cast e
theorem differentiableGtDet {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  fun_prop
end

variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x x' y v : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ}
theorem existsMatrixTrace (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ b ∈ Lie.tailGt D.L y, Lie.polynomialInProof_2 D.L y b = x ∧ D.co y x = Lie.xiImpl D.L y b := by
  obtain ⟨b, m, rfl⟩ := (lieInProof_3 _ D.L y (yMemPts hy)).1.surjOn ((connectedComponentInEqPtsEq hy).ge hx)
  exact ⟨b, m, rfl, ((lieInProof_6 D y hy).2.2 b m).1⟩
theorem xIdentity_90 (hy : y ∈ D.X) (hx : x ∈ D.X) (hx' : x' ∈ D.X) (e : D.co y x = D.co y x') : x = x' := by
  obtain ⟨b, -, rfl, h⟩ := existsMatrixTrace hy hx
  obtain ⟨b', -, rfl, h'⟩ := existsMatrixTrace hy hx'
  rw [← lieEqB y b, ← h, e, h', lieEqB]
theorem coeffEqZero (e : ad D.L ℝ x *ᵥ y = 0) : D.co y x = 0 := by
  rw [Dt.co, (addIdentity_175 (s := 0) (by rw [comapIdentityIdentity_4, e, zero_smul, continuousComapIdentity, map_zero])).1]
  simp
theorem convexOnIcc (hy : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  convert (lieInProof_3 _ D.L y (yMemPts hy)).2.1.is_linear_image (f := Lie.xiImpl D.L y) ⟨fun a b => ?_, fun c a => ?_⟩ using 1
  · refine Set.ext fun ξ => ⟨fun ⟨x, hx, e⟩ => (existsMatrixTrace hy hx).imp fun b h => ⟨h.1, h.2.2.symm.trans e⟩, ?_⟩
    rintro ⟨b, m, rfl⟩
    exact ⟨_, ((lieInProof_6 D y hy).2.2 b m).2.1, ((lieInProof_6 D y hy).2.2 b m).1⟩
  · simp only [Lie.xiImpl, Lie.colIdentity, mulVec_add, continuousComapIdentity, map_add, smul_add]
    abel
  · simp only [Lie.xiImpl, Lie.colIdentity, mulVec_smul, continuousComapIdentity, map_smul, smul_add, smul_comm c I]
theorem idealMembership_2 (hy : y ∈ D.X) (p : D.pm y *ᵥ ξ = ξ) : IsOpen {t : ℂ | t • ξ ∈ D.co y '' D.X} := isOpen_iff_mem_nhds.2 fun t ⟨x, hx, e⟩ => by
  have := (((continuousContinuous D).1 y hy).2 x hx).2.2.2 _ self_mem_nhdsWithin
  rw [e] at this
  have c : Tendsto (fun s : ℂ => s • ξ) (𝓝 t) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] (t • ξ)) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.smul continuous_const).tendsto t, .of_forall fun s => show D.pm y *ᵥ s • ξ = s • ξ by rw [mulVec_smul, p]⟩
  exact c this
theorem oneLtLog {M : FlipCondition D.n ℝ} (e : M.map ofReal *ᵥ ξ = ξ) : ∃ a b, M *ᵥ a = a ∧ M *ᵥ b = b ∧ ξ = comapIdentity a + I • comapIdentity b :=
  ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
    funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i), funext fun i => by simp [comapIdentity, mul_comm I]⟩

def zMod_7 (r : Fin D.n → matrixSymplecticGroup g ℚ) : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] matrixSymplecticGroup g ℂ := Fintype.linearCombination ℂ fun k => matrixInProof_8 (r k)
def continuousLinearMapProj_2 (r : Fin D.n → matrixSymplecticGroup g ℚ) : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
theorem castInProof_3 (x : MatrixMvPolynomialCondition D.n ℝ) : rangeInclusion D r x = continuousLinearMapProj_2 r x := rfl
theorem matrixEqZMod_3 (x : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_12 (continuousLinearMapProj_2 r x) = zMod_7 r (comapIdentity x) := by
  ext i j
  simp [continuousLinearMapProj_2, zMod_7, Fintype.linearCombination_apply, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_199, Matrix.sum_apply, toR, matrixInProof_8, comapIdentity]
theorem matrixIdentity_706 (M : matrixSymplecticGroup g ℝ) : matrixInProof_12 ((2 : ℝ) • M) = (2 : ℂ) • matrixInProof_12 M := by rw [two_smul, two_smul, map_add]
abbrev prodIdentity_3 (l : FlipCondition D.n ℚ) : FlipCondition D.n ℂ := (matrixInProof_6 l).map ofReal

variable (h : submonoidEnd_2 D l r τ B q)
include h
theorem secEqProd : A.Is D.L D.L (matrixInProof_6 l) (matrixInProof_6 l) := ⟨(mulIdentity_4 l l).symm.trans ((congrArg matrixInProof_4 h.inv.2.1).trans matrixEqOne), matrixIdentity_14 h.inv.1.2.2⟩
theorem closedConditionIdentity_3 (a : matrixInProof_6 l *ᵥ x = x) (b : matrixInProof_6 l *ᵥ v = v) : matrixInProof_6 l *ᵥ ad D.L ℝ x *ᵥ v = ad D.L ℝ x *ᵥ v := by
  rw [MvPolynomialIsHomogeneousCondition.colIdentity (secEqProd h).h, a, b]
theorem scalarColumnImage (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (x : MatrixMvPolynomialCondition D.n ℝ) : D.co y (matrixInProof_6 l *ᵥ x) = prodIdentity_3 l *ᵥ D.co y x := by
  have := (secEqProd h).co (m := D.mem) (m' := D.mem) y x
  rwa [hy.2] at this
theorem rangeIdentity_2 (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (hx : x ∈ D.X) (e : prodIdentity_3 l *ᵥ D.co y x = D.co y x) : x ∈ subgroupRingAut D (matrixInProof_6 l) :=
  ⟨hx, xIdentity_90 hy.1 (h.inv.1.2.2.2 x hx) hx ((scalarColumnImage h hy x).trans e)⟩
theorem mvPolynomialPolynomial_3 (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : τ y ∈ pNeEval g := let ⟨_, _, _, _, k⟩ := h.cenImpl; (k y hy).1
theorem mvPolynomialIdentity_40 (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (b : matrixInProof_6 l *ᵥ v = v) :
    ofRealIdentity (τ y) * continuousLinearMapProj_2 r v - continuousLinearMapProj_2 r v * ofRealIdentity (τ y) = (2 : ℝ) • continuousLinearMapProj_2 r (ad D.L ℝ y *ᵥ v) := by
  obtain ⟨ζ, Z, z1Impl, z2Impl, k⟩ := h.cenImpl
  have c : ζ * continuousLinearMapProj_2 r v = continuousLinearMapProj_2 r v * ζ := (Commute.span_left (by rintro _ ⟨A, a, rfl⟩; exact (z2Impl A a).2.2.2 v b) ζ z1Impl).eq
  rw [(k y hy).2, ← castInProof_3 (_ *ᵥ _), ← (h.lie y v hy.2 b).2, add_mul, mul_add, c, smul_mul_assoc, mul_smul_comm, smul_sub, castInProof_3 v]
  abel
theorem aevalDistinct (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : ofRealIdentity (τ x) - ofRealIdentity (τ y) = (2 : ℝ) • continuousLinearMapProj_2 r (x - y) := by
  obtain ⟨ζ, Z, -, -, k⟩ := h.cenImpl
  rw [(k y hy).2, (k x hx).2, add_sub_add_right_eq_sub, map_sub, smul_sub, castInProof_3, castInProof_3]
theorem matrixEqZMod_5 (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (b : prodIdentity_3 l *ᵥ ξ = ξ) {s : ℂ} (s0 : s ≠ 0) (e : D.ofRealIdentity_2 y *ᵥ ξ = s • ξ) :
    matrixInProof_12 (ofRealIdentity (τ y)) * zMod_7 r ξ = s • zMod_7 r ξ ∧ zMod_7 r ξ * zMod_7 r ξ = 0 := by
  refine wt (mulEqDiagonal_2 (mvPolynomialPolynomial_3 h hy)).1 s0 ?_
  rw [← map_smul, ← e]
  obtain ⟨u, v, a, b', rfl⟩ := oneLtLog b
  have k : ∀ v, matrixInProof_6 l *ᵥ v = v → matrixInProof_12 (ofRealIdentity (τ y)) * zMod_7 r (comapIdentity v) - zMod_7 r (comapIdentity v) * matrixInProof_12 (ofRealIdentity (τ y)) = (2 : ℂ) • zMod_7 r (D.ofRealIdentity_2 y *ᵥ comapIdentity v) :=
    fun v b => by rw [comapIdentityIdentity_4, ← matrixEqZMod_3, ← matrixEqZMod_3, ← map_mul, ← map_mul, ← map_sub, mvPolynomialIdentity_40 h hy b, matrixIdentity_706]
  simp only [mulVec_add, mulVec_smul, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  linear_combination (norm := module) k u a + I • k v b'
theorem low (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (b : prodIdentity_3 l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) :
    matrixInProof_36 (grpOver (τ y)) * zMod_7 r ξ = 0 ∧ (1 - zMod_7 r ξ) * (1 + zMod_7 r ξ) = 1 := by
  obtain ⟨k1Impl, k2Impl⟩ := matrixEqZMod_5 h hy b (neg_ne_zero.2 I_ne_zero) ((mvPolynomialInProof_2.iffLinearMapRange (yMemPts hy.1)).1.1 ⟨ξ, p⟩)
  exact ⟨aevalElim (neg_ne_zero.2 I_ne_zero) (by rw [neg_neg]; exact (mulEqDiagonal_2 (mvPolynomialPolynomial_3 h hy)).2.2.2) k1Impl, by
    linear_combination (norm := noncomm_ring) -k2Impl⟩
theorem rNeAlgebraMap (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : prodIdentity_3 l *ᵥ D.co y x = D.co y x ∧ D.pm y *ᵥ D.co y x = D.co y x :=
  ⟨(scalarColumnImage h hy x).symm.trans (congrArg _ hx.2), (((continuousContinuous D).1 y hy.1).2 x hx.1).1⟩
theorem matrixEqZero_63 (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : matrixInProof_36 (τ x) * ((1 + zMod_7 r (D.co y x)) * matrixInProof_37 (τ y)) = 0 := by
  obtain ⟨b, p⟩ := rNeAlgebraMap h hx hy
  have t := (((continuousContinuous D).1 y hy.1).2 x hx.1).2.1.2
  rw [continuousInProof_5 ((mvPolynomialInProof_2.iffLinearMapRange (yMemPts hy.1)).1.1 ⟨_, p⟩)] at t
  have k := aevalElim I_ne_zero (mulEqDiagonal_2 (mvPolynomialPolynomial_3 h hx)).2.2.1 (matrixEqZMod_5 h hx (ξ := comapIdentity x - (comapIdentity y + I • D.co y x)) (by
    rw [mulVec_sub, mulVec_add, mulVec_smul, b, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, hx.2, hy.2]) I_ne_zero (by
      rw [← t, mulVec_mulVec, AutomorphicForms.P.mulIdentity_232 hx.1, smul_mulVec])).1
  have d := congrArg (fun M => matrixInProof_36 (τ x) * matrixInProof_12 M * matrixInProof_37 (τ y)) (aevalDistinct h hx hy)
  rw [← sub_sub, map_sub, map_smul, Matrix.mul_sub, sub_eq_zero] at k
  simp only [map_sub matrixInProof_12, matrixIdentity_706, matrixEqZMod_3, continuousComapIdentity, map_sub (ofRealAmToLinearMap _), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    (mulEqDiagonal_2 (mvPolynomialPolynomial_3 h hx)).2.2.1, Matrix.mul_assoc _ (matrixInProof_12 (ofRealIdentity (τ y))), (mulEqDiagonal_2 (mvPolynomialPolynomial_3 h hy)).2.1] at d k
  rw [k, Matrix.smul_mul] at d
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc]
  refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination (norm := module) -d
theorem matrixEqExp (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : ∃ W : Pt g, (1 + zMod_7 r (D.co y x)) * matrixInProof_37 (τ y) = matrixInProof_37 (τ x) * W ∧
    (τ x - grpOver (τ y)) * W = τ y - grpOver (τ y) := by
  refine ⟨_, yEqMatrix (matrixEqZero_63 h hx hy), ?_⟩
  rw [← matrixEqZero_34, Matrix.mul_assoc, ← yEqMatrix (matrixEqZero_63 h hx hy), ← Matrix.mul_assoc, Matrix.mul_add, (low h hy (rNeAlgebraMap h hx hy).1 (rNeAlgebraMap h hx hy).2).1,
    add_zero, Matrix.mul_one, matrixEqZero_34]
theorem grpOverNeZero (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : (τ x - grpOver (τ y)).det ≠ 0 :=
  let ⟨_, _, e⟩ := matrixEqExp h hx hy; left_ne_zero_of_mul (by rw [← det_mul, e]; exact grpOverNeZero_2 (mvPolynomialPolynomial_3 h hy))
theorem differentiableAtGtTop (k : ModelClosedConditionCondition) (i j : Fin g) : ∃ f, D.OpensDifferentiableAtToMulData f ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ y i j = f y := by
  obtain e | ⟨y, hy⟩ := (subgroupRingAut D (matrixInProof_6 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (mvPolynomialInProof_2.differentiableAtGtTop D), by simp [e]⟩
  let W : MatrixMvPolynomialCondition D.n ℂ → Pt g := fun ξ => ((1 + zMod_7 r ((2 : ℂ)⁻¹ • (ξ + prodIdentity_3 l *ᵥ ξ))) * matrixInProof_37 (τ y)).toRows₂
  have weierstrassCurve_3 : ∀ a b, Differentiable ℂ fun ξ => W ξ a b := fun a b => by
    simp only [W, toRows₂_apply, mul_apply, Matrix.add_apply, zMod_7, Fintype.linearCombination_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul]
    fun_prop
  have k1Impl : ∀ ξ, ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), D.co y x = (2 : ℂ)⁻¹ • (ξ + prodIdentity_3 l *ᵥ ξ) → (τ x - grpOver (τ y)) * W ξ = τ y - grpOver (τ y) :=
    fun ξ x hx e => by
      obtain ⟨V, v1, v2⟩ := matrixEqExp h hx hy
      simp only [W, ← e, v1]
      rwa [matrixInProof_37, fromRows_mul, toRows₂_fromRows, Matrix.one_mul]
  have k2Impl : ∀ x ∈ D.X, (W (D.co y x)).det ≠ 0 := fun x hx => by
    obtain ⟨z, hz, e⟩ := convexOnIcc hy.1 ⟨x, hx, rfl⟩ ⟨_, h.inv.1.2.2.2 x hx, scalarColumnImage h hy x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
      (by norm_num)
    replace e : D.co y z = (2 : ℂ)⁻¹ • (D.co y x + prodIdentity_3 l *ᵥ D.co y x) := e.trans (funext fun i => by simp [mul_add])
    refine right_ne_zero_of_mul (a := (τ z - grpOver (τ y)).det) ?_
    rw [← det_mul, k1Impl _ z (rangeIdentity_2 h hy hz (by rw [e, mulVec_smul, mulVec_add, mulVec_mulVec, (secEqProd h).polynomialEqMvPolynomial, one_mulVec, add_comm])) e]
    exact grpOverNeZero_2 (mvPolynomialPolynomial_3 h hy)
  refine ⟨_, ((k D y hy.1).1 _).2 ⟨fun ξ => grpOver (τ y) i j + ((τ y - grpOver (τ y)) * (W ξ).adjugate) i j * (W ξ).det⁻¹,
    (DifferentiableOn.mul (Differentiable.differentiableOn ?_) ((differentiableGtDet weierstrassCurve_3).differentiableOn.inv
      (Set.forall_mem_image (p := fun ξ => (W ξ).det ≠ 0).2 k2Impl))).const_add _,
      fun _ _ => rfl⟩, fun x hx => ?_⟩
  · simp only [mul_apply, adjugate_apply]
    refine Differentiable.fun_sum fun a _ => Differentiable.const_mul (differentiableGtDet fun b c => ?_) _
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, weierstrassCurve_3 _ _]
  · have := congrArg (· * (W (D.co y x)).adjugate) (k1Impl (D.co y x) x hx (by rw [(rNeAlgebraMap h hx hy).1]; module))
    simp only [mul_assoc, mul_adjugate] at this
    simp only [← this]
    rw [mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm (det _), mul_inv_cancel_right₀ (k2Impl x hx.1),
      Matrix.sub_apply, add_sub_cancel]
theorem coeffEqSupport (k : ModelClosedConditionCondition) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : D.OpensDifferentiableAtToMulData f) (a' : D.OpensDifferentiableAtToMulData f')
    (b : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), f' x ≠ 0 ∧ ‖f x / f' x‖ ≤ ‖f y / f' y‖) (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) : f x / f' x = f y / f' y := by
  obtain ⟨φ, p1, p2⟩ := ((k D y hy.1).1 f).1 a
  obtain ⟨φ', q1Impl, q2Impl⟩ := ((k D y hy.1).1 f').1 a'
  obtain ⟨c1, c2⟩ := rNeAlgebraMap h hx hy
  have m : ∀ t : ℂ, t • D.co y x ∈ D.co y '' D.X → ∃ z ∈ subgroupRingAut D (matrixInProof_6 l), φ (t • D.co y x) = f z ∧ φ' (t • D.co y x) = f' z :=
    fun t ⟨z, hz, e⟩ => ⟨z, rangeIdentity_2 h hy hz (by rw [e, mulVec_smul, c1]), e ▸ (p2 z hz).symm, e ▸ (q2Impl z hz).symm⟩
  have z0 : (0 : ℂ) • D.co y x = D.co y y := (zero_smul _ _).trans (coeffEqZero (valueEqZero_5 y)).symm
  have ddImpl : Differentiable ℂ fun t : ℂ => t • D.co y x := by fun_prop
  have := eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun t : ℂ => φ (t • D.co y x) / φ' (t • D.co y x)) (c := 0)
    ((convexOnIcc hy.1).is_linear_preimage ⟨fun a b => add_smul _ _ _, fun a b => smul_assoc _ _ _⟩).isPreconnected (idealMembership_2 hy.1 c2)
    ((p1.comp ddImpl.differentiableOn fun _ => id).div (q1Impl.comp ddImpl.differentiableOn fun _ => id) fun t ht => by
      obtain ⟨z, hz, -, e⟩ := m t ht
      exact e.trans_ne (b z hz).1) ⟨y, hy.1, z0.symm⟩ (fun t ht => by
      obtain ⟨z, hz, e, e'⟩ := m t ht
      simpa only [Set.mem_setOf, Function.comp, e, e', z0, ← p2 y hy.1, ← q2Impl y hy.1] using (b z hz).2)
    (x := 1) ⟨x, hx.1, (one_smul _ _).symm⟩
  simpa only [Function.const, one_smul, z0, ← p2 y hy.1, ← q2Impl y hy.1, ← p2 x hx.1, ← q2Impl x hx.1] using this
theorem ext1 (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (b : prodIdentity_3 l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) {F G : MatrixMvPolynomialCondition D.n ℂ → ℂ} (a : Differentiable ℂ F)
    (a' : Differentiable ℂ G) (e : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), F (D.co y x) = G (D.co y x)) : F ξ = G ξ := by
  have ddImpl : Differentiable ℂ fun t : ℂ => t • ξ := by fun_prop
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => (a.comp ddImpl).analyticAt z) (fun z _ => (a'.comp ddImpl).analyticAt z) (z₀ := 0)
    (mem_of_superset ((idealMembership_2 hy.1 p).mem_nhds ⟨y, hy.1, (coeffEqZero (valueEqZero_5 y)).trans (zero_smul _ _).symm⟩) fun t ⟨z, hz, k⟩ =>
      show F (t • ξ) = G (t • ξ) from k ▸ e z (rangeIdentity_2 h hy hz (by rw [k, mulVec_smul, b])))
  simpa using congrFun this 1

end PureShimura.InvariantKernel.R
