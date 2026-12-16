import P.SiegelModularVarieties.AnalyticDiscs.FromBlocksApplyFunSum
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G

def subringInProof_18 (T : Pt (g + r)) : OptimalSubvarieties.subringInProof_9 g r ℂ := fromRows (zzImpl T) 0
def hcoordEach (P : Fin r → Fin r → matrixSymplecticGroup g ℂ) (b : OptimalSubvarieties.subringInProof_9 g r ℂ) (T : Pt (g + r)) : Matrix (Fin g) (Fin r) ℂ :=
  matrixInProof_36 (rankLeMinpoly T) * (subringInProof_18 T - b - matrixInProof_44 P (subringInProof_18 T - b))
def NumberFieldLamCondition (P : Fin r → Fin r → matrixSymplecticGroup g ℂ) (b : OptimalSubvarieties.subringInProof_9 g r ℂ) (c : subalgebraInProof_3 r ℂ) (T : Pt (g + r)) : subalgebraInProof_3 r ℂ :=
  T.submatrix (Fin.natAdd g) (Fin.natAdd g) - c + (2 : ℂ)⁻¹ • bkImpl (subringInProof_18 T - b) (matrixInProof_44 P (subringInProof_18 T - b) + b)

theorem sqrtIdentity_5 (τ : Pt g) (v : OptimalSubvarieties.subringInProof_9 g r ℝ) (s : Pt r) : zzImpl (mvPolynomialEqAeval τ v s) = matrixInProof_36 τ * matrixInProof_12 v := by
  ext i j
  simp [zzImpl, mvPolynomialEqAeval]
theorem matrixEqFromRows_2 (v : OptimalSubvarieties.subringInProof_9 g r ℝ) : matrixInProof_12 v = fromRows (matrixInProof_12 v.toRows₁) (matrixInProof_12 v.toRows₂) := by ext (i | i) j <;> rfl
theorem matrixIdentity_295 {τ : Pt g} (h : τ.IsSymm) : matrixInProof_36 τ = (matrixInProof_37 τ)ᵀ * J (Fin g) ℂ := by
  rw [matrixInProof_37, transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, h.eq, matrixInProof_36]
  simp
theorem matrixEqZero_23 (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) {x : matrixSymplecticGroup g ℝ} (hx : ofRealIdentity τ * x = x * ofRealIdentity τ) :
    matrixInProof_36 τ * matrixInProof_12 x * matrixInProof_37 τ = 0 := by
  obtain ⟨-, h2, -, -, h5⟩ := (l1 g).1 τ h
  have e1 : matrixInProof_12 (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ := (h5 _).2 rfl
  have e2 : (matrixInProof_12 (ofRealIdentity τ))ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * matrixInProof_12 (ofRealIdentity τ)) := by
    have := congrArg matrixInProof_12 h2
    rw [addGt_13, matrixIdentity_25, matrixIdentity_25, show matrixInProof_12 (J (Fin g) ℝ) = J (Fin g) ℂ from castInProof_5 ofRealHom,
      show matrixInProof_12 (0 : matrixSymplecticGroup g ℝ) = 0 by ext; simp [matrixInProof_12]] at this
    exact eq_neg_of_add_eq_zero_left this
  have e3Impl : matrixInProof_36 τ * matrixInProof_12 (ofRealIdentity τ) = -(I • matrixInProof_36 τ) := by
    rw [matrixIdentity_295 h.1, ← Matrix.smul_mul, ← transpose_smul, ← e1, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      Matrix.mul_neg, neg_neg]
  have e4 := congrArg (fun y => matrixInProof_36 τ * matrixInProof_12 y * matrixInProof_37 τ) hx
  simp only [matrixIdentity_25] at e4
  rw [← Matrix.mul_assoc, e3Impl, ← Matrix.mul_assoc, Matrix.mul_assoc _ (matrixInProof_12 (ofRealIdentity τ)), e1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at e4
  exact (smul_eq_zero.1 e4).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem aMemIntermediateField (l1 : coefficientNormImpl) (maxLeMaxRightMap : MorGtIsSymmCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (P : Fin r → Fin r → matrixSymplecticGroup g ℚ)
    (hP : ∀ j k, ofRealIdentity (rankLeMinpoly T) * matrixInProof_4 (P j k) = matrixInProof_4 (P j k) * ofRealIdentity (rankLeMinpoly T)) (b : OptimalSubvarieties.subringInProof_9 g r ℂ) (c : subalgebraInProof_3 r ℂ) :
    hcoordEach (fun j k => idealEqFinrank (P j k)) b T = matrixInProof_36 (rankLeMinpoly T) * (matrixInProof_12 (morGt T) - b - subringInProof_161 (fun j k => idealEqFinrank (P j k)) (matrixInProof_12 (morGt T) - b)) ∧
    (subringInProof_161 (fun j k => idealEqFinrank (P j k)) (matrixInProof_12 (morGt T) - b) = matrixInProof_12 (morGt T) - b → ∃ f, NumberFieldLamCondition (fun j k => idealEqFinrank (P j k)) b c T =
      ssImpl T - (c + (2 : ℂ)⁻¹ • subringSubalgebra ℂ b (matrixInProof_12 (morGt T))) -
        (2 : ℂ)⁻¹ • subringSubalgebra ℂ (matrixInProof_12 (morGt T) - b) (subringInProof_161 (fun j k => idealEqFinrank (P j k)) f)) := by
  have hτ : rankLeMinpoly T ∈ pNeEval g := hT.2
  have hz : zzImpl T = matrixInProof_36 (rankLeMinpoly T) * matrixInProof_12 (morGt T) := by
    conv_lhs => rw [← ((maxLeMaxRightMap g r).1 T hT).1]
    exact sqrtIdentity_5 _ _ _
  have h1 : subringInProof_18 T = matrixInProof_12 (morGt T) - matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂ := by
    rw [subringInProof_18, hz, matrixInProof_36, matrixInProof_37, fromRows_mul]
    conv_lhs => rw [matrixEqFromRows_2, fromCols_mul_fromRows]
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_apply, ← sub_eq_add_neg]; rfl
    · simp only [fromRows_apply_inr, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply]; exact (sub_self _).symm
  have h2 : matrixInProof_36 (rankLeMinpoly T) * (matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂) = 0 := by
    rw [← Matrix.mul_assoc, matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]
    simp
  have h3 : matrixInProof_36 (rankLeMinpoly T) * subringInProof_161 (fun j k => idealEqFinrank (P j k)) (matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂) = 0 := by
    change matrixInProof_36 (rankLeMinpoly T) * matrixInProof_44 _ _ = 0
    simp only [matrixInProof_44, Matrix.mul_sum, ← Matrix.mul_assoc, ← matrixCast_2, matrixEqZero_23 l1 hτ (hP _ _), Matrix.zero_mul,
      Finset.sum_const_zero]
  have h4 : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = ssImpl T - (2 : ℂ)⁻¹ • subringSubalgebra ℂ (subringInProof_18 T) (matrixInProof_12 (morGt T)) := by
    rw [← reindexIdentity, bkImpl, subringInProof_18, matrixEqFromRows_2, fromRowsEqMul_2, fromRowsEqMul_2, ssImpl]
    simp
  have h5 : subringSubalgebra ℂ (matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂)
      (subringInProof_161 (fun j k => idealEqFinrank (P j k)) (matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂)) = 0 :=
    valueEqZero_73 (by rw [transpose_mul, Matrix.mul_assoc _ (matrixInProof_37 _)ᵀ, ← matrixIdentity_295 hτ.1, Matrix.mul_assoc, h3, Matrix.mul_zero])
  have h6Impl : subringInProof_18 T - b = matrixInProof_12 (morGt T) - b - matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂ := by rw [h1]; abel
  refine ⟨?_, fun h => ⟨matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂, ?_⟩⟩
  · change matrixInProof_36 _ * (_ - subringInProof_161 _ _) = _
    rw [h6Impl, map_sub _ (matrixInProof_12 (morGt T) - b)]
    simp only [Matrix.mul_sub, h2, h3, sub_zero]
  · change _ - c + _ • subringSubalgebra ℂ _ (subringInProof_161 _ _ + b) = _
    rw [h4, h6Impl, map_sub (subringInProof_161 _) (matrixInProof_12 (morGt T) - b), h, h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, valueEqZero_72, h5]
    module

theorem matrixInProof_501 (maxLeMaxRightMap : MorGtIsSymmCondition) {τ : Pt g} (h : τ ∈ pNeEval g) (x : OptimalSubvarieties.subringInProof_9 g r ℝ) {X η : ℝ} (hX : 2 ≤ X) (hg : (g : ℝ) ≤ X)
    (hη : 0 ≤ η) (hc : Bd X (ofRealIdentity τ)) (hz : Bd η (matrixInProof_36 τ * matrixInProof_12 x)) : Bd (X ^ 3 * η) (matrixInProof_12 x) := by
  obtain ⟨-, h1, h2, -⟩ := (maxLeMaxRightMap g r).2.1 τ h x 0 isSymm_zero
  rw [morGt, h1, sqrtIdentity_5, ← Matrix.mul_assoc] at h2
  have a1 : Bd η ((matrixInProof_36 τ * matrixInProof_12 x).map re) := fun i j => (abs_re_le_norm _).trans (hz i j)
  have a2 : Bd η ((matrixInProof_36 τ * matrixInProof_12 x).map im) := fun i j => (abs_im_le_norm _).trans (hz i j)
  have a3 : Fintype.card (Fin g) * (X * η) ≤ X * (X * η) :=
    mul_le_mul_of_nonneg_right (by simpa using hg) (by positivity)
  have a4Impl : η + X * (X * η) ≤ X ^ 3 * η := by
    have : 1 + X * X ≤ X ^ 3 := by nlinarith
    nlinarith
  refine ofRealIff.2 ?_
  rw [← h2]
  rintro (i | i) j
  · exact (normSubLeAddLeAdd a1 (cardInProof_3 (x := τ.map re * (τ.map im)⁻¹) (fun a b => hc (.inl a) (.inl b)) a2) i j).trans
      (by linarith)
  · exact (matrixNormOneClass (cardInProof_3 (x := (τ.map im)⁻¹) (fun a b => hc (.inr a) (.inl b)) a2) i j).trans (by linarith)

theorem hcoordEach_8 {X : ℝ} (hX : 2 ≤ X) (hg : (Fintype.card (idealMvPowerSeries_2 g) : ℝ) ≤ X) (hr : (Fintype.card (Fin r) : ℝ) ≤ X)
    {P : Fin r → Fin r → matrixSymplecticGroup g ℂ} {b : OptimalSubvarieties.subringInProof_9 g r ℂ} {c : subalgebraInProof_3 r ℂ} {T : Pt (g + r)} (hP : ∀ j k, Bd (X ^ 1) (P j k))
    (hb : Bd (X ^ 1) b) (hc : Bd (X ^ 1) c) (hT : Bd (X ^ 1) T) : Bd (X ^ 10) (hcoordEach P b T) ∧ Bd (X ^ 14) (NumberFieldLamCondition P b c T) := by
  have h0 : (1 : ℝ) ≤ X ^ 1 := by linarith [pow_one X]
  have hz : Bd (X ^ 1) (subringInProof_18 T) := by
    rintro (i | i) j
    · exact hT _ _
    · exact norm_zero.le.trans (by linarith)
  have hy : Bd (X ^ 2) (subringInProof_18 T - b) := xLePow (normSubLeAddLeAdd hz hb) (powBoundInProof_238 hX 1)
  have hs : ∀ j k : Fin r, Bd (X ^ 0) (single k j (1 : ℂ)) := fun j k a b => by
    simp only [single, Matrix.of_apply]
    split_ifs <;> simp
  have ha : Bd (X ^ 7) (matrixInProof_44 P (subringInProof_18 T - b)) :=
    matrixSumApply_4 hX hr fun j => matrixSumApply_4 hX hr fun k => mulGt_23 hX hr (mulGt_23 hX hg (hP j k) hy) (hs j k)
  have ho : Bd (X ^ 1) (matrixInProof_36 (rankLeMinpoly T)) := by
    rintro i (j | j)
    · exact (matrixInProof_122 i j).trans h0
    · exact (norm_neg _).le.trans (hT _ _)
  have hJImpl : Bd (X ^ 0) (J (Fin g) ℂ) := by
    rw [pow_zero]
    rintro (i | i) (j | j)
    · exact norm_zero.le.trans zero_le_one
    · exact matrixNormOneClass matrixInProof_122 i j
    · exact matrixInProof_122 i j
    · exact norm_zero.le.trans zero_le_one
  have hq : Bd (X ^ 8) (matrixInProof_44 P (subringInProof_18 T - b) + b) := xLePow (powBoundInProof_75 ha (powLePowRightTwoMul hX hb (by norm_num))) (powBoundInProof_238 hX 7)
  have hk : Bd (X ^ 13) (bkImpl (subringInProof_18 T - b) (matrixInProof_44 P (subringInProof_18 T - b) + b)) :=
    xLePow (normSubLeAddLeAdd (mulGt_23 hX hg (mulGt_23 hX hg (normOneClassMatrix hq) hJImpl) hy) (mulGt_23 hX hg (mulGt_23 hX hg (normOneClassMatrix hy) hJImpl) hq))
      (powBoundInProof_238 hX 12)
  refine ⟨mulGt_23 hX hg ho (xLePow (normSubLeAddLeAdd (powLePowRightTwoMul hX hy (by norm_num)) ha) (powBoundInProof_238 hX 7)),
    xLePow (powBoundInProof_75 (powLePowRightTwoMul hX (xLePow (normSubLeAddLeAdd (fun i j => hT _ _) hc) (powBoundInProof_238 hX 1)) (by norm_num))
      fun i j => le_trans ?_ (hk i j)) (powBoundInProof_238 hX 13)⟩
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem hcoordEach_9 (P : Fin r → Fin r → matrixSymplecticGroup g ℂ) (b : OptimalSubvarieties.subringInProof_9 g r ℂ) (c : subalgebraInProof_3 r ℂ) : SubfieldAlgebraicIndependent (hcoordEach P b) ∧ SubfieldAlgebraicIndependent (NumberFieldLamCondition P b c) := by
  have hz : SubfieldAlgebraicIndependent (subringInProof_18 : Pt (g + r) → _) := by
    rintro (i | i) j
    · exact fun _ h => h _ _
    · exact fun _ _ => differentiable_const _
  have hy := hz.intermediateFieldGt (SubfieldAlgebraicIndependent.const b)
  have ha : SubfieldAlgebraicIndependent fun T : Pt (g + r) => matrixInProof_44 P (subringInProof_18 T - b) :=
    SubfieldAlgebraicIndependent.mprInProof fun j => SubfieldAlgebraicIndependent.mprInProof fun k => ((SubfieldAlgebraicIndependent.const (P j k)).mul hy).mul (SubfieldAlgebraicIndependent.const _)
  have ho : SubfieldAlgebraicIndependent fun T : Pt (g + r) => matrixInProof_36 (rankLeMinpoly T) := by
    rintro i (j | j)
    · exact fun _ _ => differentiable_const _
    · exact fun _ h => (h _ _).neg
  have hq := ha.add (SubfieldAlgebraicIndependent.const b)
  exact ⟨ho.mul (hy.intermediateFieldGt ha), ((SubfieldAlgebraicIndependent.sub' _ _).intermediateFieldGt (SubfieldAlgebraicIndependent.const c)).add
    ((((hq.algebraicIndependentEqZero.mul (SubfieldAlgebraicIndependent.const _)).mul hy).intermediateFieldGt ((hy.algebraicIndependentEqZero.mul (SubfieldAlgebraicIndependent.const _)).mul hq)).smul _)⟩

theorem subIff_2 (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) : SubringSubalgebraCondition_7 := by
  intro g r b c 𝔥 B L 𝔮 hc ht hj T hT
  obtain ⟨e0, hs, -⟩ := (maxLeMaxRightMap g r).1 T hT
  have hα : mapMatrixIdentity_2 (mulMembership 1 b c) := (((prodEqMul g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have hs' : (ssImpl T - matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (morGt T))).IsSymm := by
    refine hs.sub (IsSymm.map ((hc.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, bkImpl, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T - matrixInProof_4 b) _ hs'
  have e1 := ackBound_2 1 (one_mem _) b c hc
  have t1 : toR (1 : matrixSymplecticGroup g ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  rw [((l2Impl g).2.2.1 _).1, t1, Matrix.one_mul, sub_add_cancel, reindexIdentity _ (morGt T - matrixInProof_4 b), map_sub, valueEqZero_72, sub_zero, ← reindexIdentity,
    sub_add_cancel, e0] at e1
  have e2 := (((lieInProof_5 g r _ a1).2.1 𝔥 B L ht).1)
  rw [a2, a3, a4Impl] at e2
  rw [← e2]
  have hu : IsUnit (mulMembership 1 b c).det := SymplecticGroup.symplectic_det hα.1
  constructor
  · intro h
    have hi := (modelInProof_3 g r _ hα).1
    have := (((modelInProof_3 g r _ hi).2.2.2 𝔮 (mk true 𝔥 B L) fun A => by
      rw [hj, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T hT).2.1 h
    rw [← congrArg (castToBlocks (mulMembership 1 b c)⁻¹) e1, ← ((modelInProof g r _ a1).2.2.2 _ hα).2.2 _ hi, nonsing_inv_mul _ hu,
      ((l2Impl (g + r)).2.2.1 _).1] at this
    exact this
  · intro h
    have := (((modelInProof_3 g r _ hα).2.2.2 _ _ hj).2.2 _ a1).2.1 h
    rwa [e1] at this

end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
