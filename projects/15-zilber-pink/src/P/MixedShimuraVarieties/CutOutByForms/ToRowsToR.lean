import P.MixedShimuraVarieties.LieAlgebraLifts.PolynomialMvPolynomial

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.ModelSequenceOfBlowupsCondition
open Matrix Complex SiegelModularVarieties Module OptimalSubvarieties.subringConditionYPairCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R n : Type} [Field R]
def matrixInProof_924 (p : Matrix (idealMvPowerSeries_2 g) n R) (q t : Matrix (Fin r) n R) : Matrix (idealMvPowerSeries_2 (g + r)) n R :=
  (fromRows p (fromRows q t)).submatrix (e3Impl g r).symm id

omit [Field R] in
theorem matrixEqFromRows_7 (p : Matrix (idealMvPowerSeries_2 g) n R) (q t : Matrix (Fin r) n R) (x y) :
    matrixInProof_924 p q t (e3Impl g r x) y = fromRows p (fromRows q t) x y := by simp [matrixInProof_924]

omit [Field R] in
theorem aEqB_137 {A B : Matrix (idealMvPowerSeries_2 (g + r)) n R} (h : ∀ x y, A (e3Impl g r x) y = B (e3Impl g r x) y) : A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  exact h i j

omit [Field R] in
theorem pIdentity_81 {p p' : Matrix (idealMvPowerSeries_2 g) n R} {q t q' t' : Matrix (Fin r) n R} (h : matrixInProof_924 p q t = matrixInProof_924 p' q' t') :
    p = p' ∧ q = q' ∧ t = t' := by
  have k := fun x y => (matrixEqFromRows_7 p q t x y).symm.trans
    ((congrFun (congrFun h (e3Impl g r x)) y).trans (matrixEqFromRows_7 p' q' t' x y))
  exact ⟨Matrix.ext fun x y => k (.inl x) y, Matrix.ext fun x y => k (.inr (.inl x)) y,
    Matrix.ext fun x y => k (.inr (.inr x)) y⟩

theorem matrixIdentity_1003 (s : R) (p : Matrix (idealMvPowerSeries_2 g) n R) (q t : Matrix (Fin r) n R) :
    s • matrixInProof_924 p q t = matrixInProof_924 (s • p) (s • q) (s • t) := aEqB_137 fun x y => by
  rw [Matrix.smul_apply, matrixEqFromRows_7, matrixEqFromRows_7]
  rcases x with x | x | x <;> rfl

theorem matrixIdentity_1048 (p p' : Matrix (idealMvPowerSeries_2 g) n R) (q t q' t' : Matrix (Fin r) n R) :
    matrixInProof_924 p q t + matrixInProof_924 p' q' t' = matrixInProof_924 (p + p') (q + q') (t + t') := aEqB_137 fun x y => by
  rw [Matrix.add_apply, matrixEqFromRows_7, matrixEqFromRows_7, matrixEqFromRows_7]
  rcases x with x | x | x <;> rfl

theorem matrixIdentity_1101 (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (v' : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (S c d : OptimalSubvarieties.subalgebraInProof_3 r R)
    (p : Matrix (idealMvPowerSeries_2 g) n R) (q t : Matrix (Fin r) n R) :
    detEqFromCols a v v' S c d * matrixInProof_924 p q t = matrixInProof_924 (a * p + v * t) (v' * p + (c * q + S * t)) (d * t) := by
  rw [detEqFromCols, matrixInProof_924, reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, fromRows_mul, matrixInProof_924]
  congr 1
  ext (x | x | x) y <;> simp

theorem matrixIdentity_928 (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : OptimalSubvarieties.subalgebraInProof_3 r R) (p : Matrix (idealMvPowerSeries_2 g) n R) (q t : Matrix (Fin r) n R) :
    analyticAtIdentity c a v S * matrixInProof_924 p q t = matrixInProof_924 (a * p + v * t) (-(vᵀ * J (Fin g) R * p) - c • q + S * t) (c • t) := by
  rw [analyticAtIdentity, matrixIdentity_1101]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

theorem mulMembershipEqMatrix (γ : matrixSymplecticGroup g R) (b : subringInProof_9 g r R) (c : OptimalSubvarieties.subalgebraInProof_3 r R) (p : Matrix (idealMvPowerSeries_2 g) n R) (q t : Matrix (Fin r) n R) :
    mulMembership γ b c * matrixInProof_924 p q t = matrixInProof_924 (γ * p + b * t)
      (-(bᵀ * J (Fin g) R * γ * p) + (q + (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) * t)) t := by
  rw [mulMembership, matrixIdentity_1101]
  simp only [Matrix.one_mul, Matrix.neg_mul]

theorem valueEqZero_104 (p : subringInProof_9 g r R) : bkImpl p 0 = 0 := map_zero (subringSubalgebra g r R p)
theorem valueEqZero_1139 (p : subringInProof_9 g r R) : bkImpl 0 p = 0 := by simp [bkImpl]

theorem mulMembershipIdentity_4 {S : Type} [Field S] (f : R →+* S) (γ : matrixSymplecticGroup g R) (b : subringInProof_9 g r R) (c : OptimalSubvarieties.subalgebraInProof_3 r R) :
    (mulMembership γ b c).map f = mulMembership (γ.map f) (b.map f) (c.map f) := by
  refine aEqB_43 fun x y => ?_
  simp only [mulMembership, detEqFromCols, Matrix.map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← castInProof_5 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) R * γ = w
  generalize bᵀ * J (Fin g) R * b = w'
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f, map_ofNat]

theorem symplecticGroupMembership_15 {S : Type} [Field S] (f : R →+* S) {γ : matrixSymplecticGroup g R} (h : γ ∈ symplecticGroup (Fin g) R) :
    γ.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  rw [← castInProof_5 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
end

theorem castAddNeNatAdd_6 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem matrixIdentity_937 {T : Pt (g + r)} (h : T.IsSymm) :
    (matrixInProof_37 T).submatrix id (Fin.castAdd r) = matrixInProof_924 (matrixInProof_37 (rankLeMinpoly T)) (zzImpl T)ᵀ 0 := aEqB_137 fun x y => by
  rw [matrixEqFromRows_7]
  rcases x with (x | x) | x | x <;> simp [matrixInProof_37, e3Impl, rankLeMinpoly, zzImpl, one_apply, h.apply, (castAddNeNatAdd_6 _ _).symm]

theorem matrixIdentity_867 (T : Pt (g + r)) : (matrixInProof_37 T).submatrix id (Fin.natAdd g) =
    matrixInProof_924 (fromRows (zzImpl T) 0) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) 1 := aEqB_137 fun x y => by
  rw [matrixEqFromRows_7]
  rcases x with (x | x) | x | x <;> simp [matrixInProof_37, e3Impl, zzImpl, one_apply, castAddNeNatAdd_6]

theorem matrixIdentity_1213 (R : Type) [Field R] : (Matrix.of fun a j => low R g j a) = matrixInProof_924 (0 : subringInProof_9 g r R) 1 0 :=
  aEqB_137 fun x y => by
    rw [matrixEqFromRows_7]
    rcases x with (x | x) | x | x <;> simp [low, e3Impl, Pi.single_apply, one_apply, castAddNeNatAdd_6]

theorem matrixIdentity_859 {n : Type} (p : Matrix (idealMvPowerSeries_2 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    cjImpl (matrixInProof_924 p q t) = matrixInProof_924 (cjImpl p) (cjImpl q) (cjImpl t) := aEqB_137 fun x y => by
  rw [cjImpl, Matrix.map_apply, matrixEqFromRows_7, matrixEqFromRows_7]
  rcases x with x | x | x <;> rfl

theorem matrixIdentity_1294 {m n : Type} (A : Matrix m n ℝ) : cjImpl (matrixInProof_12 A) = matrixInProof_12 A := by ext; simp [cjImpl, matrixInProof_12]

theorem matrixIdentity_952 {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : zzImpl T = matrixInProof_12 (morGt T).toRows₁ - rankLeMinpoly T * matrixInProof_12 (morGt T).toRows₂ := by
  have k := mul_nonsing_inv_cancel_left ((rankLeMinpoly T).map im) ((zzImpl T).map im)
    ((isUnit_iff_isUnit_det _).1 (show ((rankLeMinpoly T).map im).PosDef from h.2.2).isUnit)
  rw [morGt, toRows₁_fromRows, toRows₂_fromRows]
  generalize ((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im = V at k
  ext a b
  have := congrFun (congrFun k a) b
  apply Complex.ext
  · simp [matrixInProof_12, Matrix.mul_apply]
  · simpa [matrixInProof_12, Matrix.mul_apply] using this.symm

theorem matrixEqFromRows_2 (v : subringInProof_9 g r ℝ) : matrixInProof_12 v = fromRows (matrixInProof_12 v.toRows₁) (matrixInProof_12 v.toRows₂) := by
  ext (i | i) j <;> rfl

theorem fromRowsEqMul {n k : Type} (p q : Matrix (Fin g) n ℂ) (x y : Matrix (Fin g) k ℂ) :
    (fromRows p q)ᵀ * J (Fin g) ℂ * fromRows x y = qᵀ * x - pᵀ * y := by
  simp only [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

theorem matrixIdentity_263 {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : (matrixInProof_12 (morGt T))ᵀ * J (Fin g) ℂ * matrixInProof_37 (rankLeMinpoly T) = -(zzImpl T)ᵀ := by
  rw [matrixIdentity_952 h, matrixEqFromRows_2 (morGt T), matrixInProof_37, fromRowsEqMul, transpose_sub, transpose_mul, (show (rankLeMinpoly T).IsSymm from h.2.1).eq,
    Matrix.mul_one, neg_sub]

def U (T : Pt (g + r)) : matrixSymplecticGroup (g + r) ℂ := mulMembership 1 (matrixInProof_12 (morGt T)) (ssImpl T)
def matrixMorGt (T : Pt (g + r)) : matrixSymplecticGroup (g + r) ℂ := analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) (I • matrixInProof_12 (morGt T) - matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * morGt T))
  ((2 * I) • ssImpl T - (2 : ℂ)⁻¹ • matrixInProof_12 (bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T)))

def J0Impl (T : Pt (g + r)) : matrixSymplecticGroup (g + r) ℂ := analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) 0 0

theorem matrixIdentity_1257 {n : Type} (T : Pt (g + r)) (p : Matrix (idealMvPowerSeries_2 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    J0Impl T * matrixInProof_924 p q t = matrixInProof_924 (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) * p) (-I • q) (I • t) := by
  rw [J0Impl, matrixIdentity_928]
  simp

theorem matrixIdentity_862 {n : Type} (T : Pt (g + r)) (p : Matrix (idealMvPowerSeries_2 g) n ℂ) (q : Matrix (Fin r) n ℂ) :
    U T * matrixInProof_924 p q 0 = matrixInProof_924 p (q - (matrixInProof_12 (morGt T))ᵀ * J (Fin g) ℂ * p) 0 := by
  rw [U, mulMembershipEqMatrix]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, neg_add_eq_sub]

theorem matrixIdentity_1022 {T : Pt (g + r)} (h : T ∈ detEqUniv g r) :
    U T * matrixInProof_924 (-(matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂) : subringInProof_9 g r ℂ) 0 (1 : OptimalSubvarieties.subalgebraInProof_3 r ℂ) =
      (matrixInProof_37 T).submatrix id (Fin.natAdd g) := by
  rw [matrixIdentity_867]
  refine (mulMembershipEqMatrix 1 (matrixInProof_12 (morGt T)) (ssImpl T) _ 0 1).trans ?_
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, ← Matrix.mul_assoc, matrixIdentity_263 h]
  congr 1
  · rw [matrixIdentity_952 h, matrixEqFromRows_2 (morGt T), matrixInProof_37, fromRows_mul]
    ext (i | i) j <;> simp [neg_add_eq_sub]
  · rw [ssImpl, matrixIdentity_952 h, matrixEqFromRows_2 (morGt T), fromRowsEqMul]
    simp only [transpose_sub, transpose_mul, (show (rankLeMinpoly T).IsSymm from h.2.1).eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
    module

theorem mulIdentity_1014 (l1 : coefficientNormImpl) (prodEqMul : CharZeroSymplecticGroupCondition) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) :
    U T * J0Impl T = matrixMorGt T * U T := by
  refine (((prodEqMul g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) 0 0
    (mapMatrixIdentity_5 ofRealHom ((l1 g).1 (rankLeMinpoly T) h.2).2.1) |>.trans ?_
  refine congrArg (· * U T) (fromRowsEq_2 (by simp) ?_ ?_)
  · simp only [matrixIdentity_25, Matrix.one_mul, inv_one, Matrix.mul_one]
    abel
  · simp only [matrixIdentity_25, matrixIdentity_452, Matrix.one_mul, inv_one, Matrix.mul_one, valueEqZero_104]
    abel

theorem matrixMatrix_17 (l1 : coefficientNormImpl) (prodEqMul : CharZeroSymplecticGroupCondition) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : FromRowsStarCondition T (matrixMorGt T) := by
  have isLocalizationAway_8 : matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) * matrixInProof_37 (rankLeMinpoly T) = I • matrixInProof_37 (rankLeMinpoly T) := (((l1 g).1 (rankLeMinpoly T) h.2).2.2.2.2 _).2 rfl
  have mulEqDiagonal_2 : ∀ {n : Type} (μ : ℂ) (X : Matrix (idealMvPowerSeries_2 (g + r)) n ℂ), J0Impl T * X = μ • X →
      matrixMorGt T * (U T * X) = μ • (U T * X) := fun μ X e => by
    rw [← Matrix.mul_assoc, ← mulIdentity_1014 l1 prodEqMul h, Matrix.mul_assoc, e, Matrix.mul_smul]
  have e1 := mulEqDiagonal_2 I (matrixInProof_924 (matrixInProof_37 (rankLeMinpoly T)) 0 0) (by rw [matrixIdentity_1257, matrixIdentity_1003]; simp [isLocalizationAway_8])
  have e2 := mulEqDiagonal_2 I (matrixInProof_924 (-(matrixInProof_37 (rankLeMinpoly T) * matrixInProof_12 (morGt T).toRows₂) : subringInProof_9 g r ℂ) 0 (1 : OptimalSubvarieties.subalgebraInProof_3 r ℂ)) (by
    rw [matrixIdentity_1257, matrixIdentity_1003]
    simp [← Matrix.mul_assoc, isLocalizationAway_8])
  have e3Impl := mulEqDiagonal_2 (-I) (matrixInProof_924 (cjImpl (matrixInProof_37 (rankLeMinpoly T))) 0 0) (by
    have := congrArg cjImpl isLocalizationAway_8
    rw [mulIdentity_51, matrixIdentity_1294, starRingEndIdentity_12, conj_I] at this
    rw [matrixIdentity_1257, matrixIdentity_1003]
    simp [this])
  have e4 := mulEqDiagonal_2 (-I) (matrixInProof_924 (0 : subringInProof_9 g r ℂ) 1 0) (by rw [matrixIdentity_1257, matrixIdentity_1003]; simp)
  have k := congrArg cjImpl (matrixIdentity_263 h)
  rw [mulIdentity_51, mulIdentity_51, show cjImpl (matrixInProof_12 (morGt T))ᵀ = (matrixInProof_12 (morGt T))ᵀ from matrixIdentity_1294 (morGt T)ᵀ,
    show cjImpl (J (Fin g) ℂ) = J (Fin g) ℂ from castInProof_5 _] at k
  rw [matrixIdentity_862, matrixIdentity_263 h, zero_sub, neg_neg, ← matrixIdentity_937 h.1] at e1
  rw [matrixIdentity_1022 h] at e2
  rw [matrixIdentity_862, k, show 0 - cjImpl (-(zzImpl T)ᵀ) = cjImpl (zzImpl T)ᵀ by ext; simp [cjImpl], ← matrixEqZero_59, ← matrixIdentity_859, ← matrixIdentity_937 h.1] at e3Impl
  rw [matrixIdentity_862, Matrix.mul_zero, sub_zero, ← matrixIdentity_1213] at e4
  refine ⟨?_, fun i => funext fun a => congrFun (congrFun e3Impl a) i, fun j => funext fun a => congrFun (congrFun e4 a) j⟩
  ext a b
  induction b using Fin.addCases with
  | left b => exact congrFun (congrFun e1 a) b
  | right b => exact congrFun (congrFun e2 a) b

def matrixInProof_2 (T : Pt (g + r)) : Matrix (idealMvPowerSeries_2 (g + r)) (Fin (g + r)) ℂ := Matrix.of fun a =>
  Fin.addCases (fun i => star (matrixInProof_37 T a (Fin.castAdd r i))) fun j => low ℂ g j a

theorem charpolyIdentity_2 (T : Pt (g + r)) : vEqZero T = fromCols (matrixInProof_37 T) (matrixInProof_2 T) := rfl

theorem matrixIff_28 (T : Pt (g + r)) (A : matrixSymplecticGroup (g + r) ℂ) :
    FromRowsStarCondition T A ↔ A * matrixInProof_37 T = I • matrixInProof_37 T ∧ A * matrixInProof_2 T = -I • matrixInProof_2 T := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun i => funext fun a => ?_, fun j => funext fun a => ?_⟩⟩
  · ext a b
    induction b using Fin.addCases with
    | left b =>
      simp only [matrixInProof_2, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left]
      exact congrFun (h.1 b) a
    | right b =>
      simp only [matrixInProof_2, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right]
      exact congrFun (h.2 b) a
  · have := congrFun (congrFun h a) (Fin.castAdd r i)
    simp only [matrixInProof_2, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left] at this
    exact this
  · have := congrFun (congrFun h a) (Fin.natAdd g j)
    simp only [matrixInProof_2, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right] at this
    exact this

theorem detNeZero_46 {T : Pt (g + r)} {A : matrixSymplecticGroup (g + r) ℂ} (h : FromRowsStarCondition T A) : (vEqZero T).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := (matrixIff_28 T A).1 h
  intro h0
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [charpolyIdentity_2, fromCols_mulVec] at hx
  have k := congrArg (A *ᵥ ·) hx
  simp only [mulVec_add, mulVec_mulVec, h1, h2, Matrix.smul_mulVec, mulVec_zero] at k
  have k1Impl : matrixInProof_37 T *ᵥ (x ∘ Sum.inl) = 0 :=
    equivEqZero (t := 2 * I) (by simp) (by linear_combination (norm := module) k + I • hx)
  rw [k1Impl, zero_add] at hx
  have k2Impl : ∀ i, x (.inr (Fin.castAdd r i)) = 0 := fun i => by
    simpa [matrixInProof_2, mulVec, dotProduct, Fin.sum_univ_add, matrixInProof_37, low, one_apply, apply_ite (starRingEnd ℂ)] using
      congrFun hx (.inr (Fin.castAdd r i))
  apply x0
  funext a
  rcases a with a | a
  · simpa [matrixInProof_37, fromRows_mulVec] using congrFun k1Impl (.inr a)
  · induction a using Fin.addCases with
    | left i => exact k2Impl i
    | right j =>
      simpa [matrixInProof_2, mulVec, dotProduct, Fin.sum_univ_add, k2Impl, low, Pi.single_apply] using
        congrFun hx (.inl (Fin.natAdd g j))

theorem finsuppIdentity_27 {T : Pt (g + r)} (d : (vEqZero T).det ≠ 0) (A : matrixSymplecticGroup (g + r) ℂ) : FromRowsStarCondition T A ↔ A = grImpl T := by
  have e : A * vEqZero T = vEqZero T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) ↔ FromRowsStarCondition T A := by
    rw [matrixIff_28, charpolyIdentity_2, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]
    simp
  rw [← e, grImpl]
  exact ⟨fun h => by rw [← h, mul_nonsing_inv_cancel_right _ _ d.isUnit],
    fun h => by rw [h, nonsing_inv_mul_cancel_right _ _ d.isUnit]⟩

theorem matrixIdentity_719 {T : Pt (g + r)} (d : (vEqZero T).det ≠ 0) : matrixInProof_36 T * grImpl T = -I • matrixInProof_36 T := by
  have : matrixInProof_36 T * vEqZero T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) = -I • (matrixInProof_36 T * vEqZero T) := by
    rw [charpolyIdentity_2, mul_fromCols, matrixEqZero_69, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [grImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ d.isUnit]

theorem RangeBoundLieSubalgebraCondition {G : ℕ} (T T' : Pt G) : matrixInProof_36 T' * matrixInProof_37 T = T - T' := by
  simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows, sub_eq_add_neg]

theorem injectiveLeCard {T T' : Pt (g + r)} (d : (vEqZero T).det ≠ 0) (d' : (vEqZero T').det ≠ 0) (e : grImpl T = grImpl T') : T = T' := by
  have h := Matrix.mul_assoc (matrixInProof_36 T') (grImpl T') (matrixInProof_37 T)
  rw [matrixIdentity_719 d', ← e, ((matrixIff_28 T _).1 ((finsuppIdentity_27 d _).2 rfl)).1, Matrix.smul_mul, Matrix.mul_smul, RangeBoundLieSubalgebraCondition] at h
  exact sub_eq_zero.1 (equivEqZero (t := 2 * I) (by simp) (by linear_combination (norm := module) -h))

theorem mulMemMulVecMulVec {α β : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) (k : mapMatrixIdentity_2 β) : mapMatrixIdentity_2 (α * β) :=
  ⟨mul_mem h.1 k.1, fun j => by rw [← mulVec_mulVec, k.2, h.2]⟩

theorem detFinsuppIdentity (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) : DetMatrixCondition := by
  intro g r
  have A : ∀ T ∈ detEqUniv g r, (vEqZero T).det ≠ 0 ∧ grImpl T = matrixMorGt T := fun T h =>
    ⟨detNeZero_46 (matrixMatrix_17 l1 prodEqMul h), ((finsuppIdentity_27 (detNeZero_46 (matrixMatrix_17 l1 prodEqMul h)) _).1 (matrixMatrix_17 l1 prodEqMul h)).symm⟩
  have B : ∀ T ∈ detEqUniv g r, ∀ α, mapMatrixIdentity_2 α → castToBlocks α T ∈ detEqUniv g r ∧ grImpl (castToBlocks α T) = OptimalSubvarieties.toC α * grImpl T * (OptimalSubvarieties.toC α)⁻¹ := by
    intro T h α hα
    obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((prodEqMul g r).1 ℚ).1 α).1 hα
    obtain ⟨t1, t2, -⟩ := (maxLeMaxRightMap g r).1 T h
    have t3Impl := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) h.2 (morGt T) (ssImpl T) t2).2.2.2.2 γ hγ b c hc
    rw [t1] at t3Impl
    obtain ⟨s1, s2, -⟩ := ((l2Impl g).2.2.2 γ hγ).2 (rankLeMinpoly T) h.2
    have bs : (bkImpl (matrixInProof_4 b) (toR γ * morGt T)).IsSymm := by
      simp only [bkImpl, Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    obtain ⟨u1, primrecGtUnpair, wittVector, u4, -⟩ := (maxLeMaxRightMap g r).2.1 _ s1 (toR γ * morGt T + matrixInProof_4 b) _
      (t2.add (((hc.map (Rat.cast : ℚ → ℝ)).add (bs.smul (2 : ℝ)⁻¹)).map ofReal))
    have ofRealInv_2 : castToBlocks (mulMembership γ b c) T ∈ detEqUniv g r := t3Impl ▸ u1
    have hDivisors : rankLeMinpoly (castToBlocks (mulMembership γ b c) T) = castToBlocks γ (rankLeMinpoly T) := t3Impl ▸ primrecGtUnpair
    have hMorGtEqToR : morGt (castToBlocks (mulMembership γ b c) T) = toR γ * morGt T + matrixInProof_4 b := t3Impl ▸ wittVector
    have hMulMembershipEqMatrix : ssImpl (castToBlocks (mulMembership γ b c) T) = ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T)) := t3Impl ▸ u4
    have hd := SymplecticGroup.symplectic_det (symplecticGroupMembership_15 (Rat.castHom ℂ) hα.1)
    have hγ' : matrixInProof_12 (toR γ) ∈ symplecticGroup (Fin g) ℂ := symplecticGroupMembership_15 (Rat.castHom ℂ) hγ
    have eα : OptimalSubvarieties.toC (mulMembership γ b c) = mulMembership (matrixInProof_12 (toR γ)) (matrixInProof_12 (matrixInProof_4 b)) (matrixInProof_12 (matrixInProof_4 c)) := mulMembershipIdentity_4 (Rat.castHom ℂ) γ b c
    generalize castToBlocks (mulMembership γ b c) T = T' at *
    obtain ⟨g0Impl, -, idealIdentity⟩ := (prodEqMul g r).1 ℂ
    have k1Impl : OptimalSubvarieties.toC (mulMembership γ b c) * U T = U T' * mulMembership (matrixInProof_12 (toR γ)) (0 : subringInProof_9 g r ℂ) 0 := by
      rw [eα, U, U, (idealIdentity _ hγ' _ _).2.1, (idealIdentity 1 (one_mem _) _ _).2.1, hMorGtEqToR, hMulMembershipEqMatrix, ← matrixIdentity_25, ← matrixIdentity_452]
      simp only [Matrix.mul_one, Matrix.one_mul, valueEqZero_104, smul_zero, add_zero]
      generalize bkImpl (matrixInProof_4 b) (toR γ * morGt T) = β
      generalize toR γ * morGt T = w
      congr 1 <;> ext <;> simp [matrixInProof_12] <;> ring
    have k2Impl : mulMembership (matrixInProof_12 (toR γ)) (0 : subringInProof_9 g r ℂ) 0 * J0Impl T = J0Impl T' * mulMembership (matrixInProof_12 (toR γ)) (0 : subringInProof_9 g r ℂ) 0 := by
      rw [J0Impl, J0Impl, (idealIdentity _ hγ' _ _).2.2 I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) 0 0 (mapMatrixIdentity_5 ofRealHom ((l1 g).1 (rankLeMinpoly T) h.2).2.1), hDivisors, s2, matrixIdentity_25,
        matrixIdentity_25, inv_eq_right_inv (B := matrixInProof_12 (toR γ)⁻¹) (by
          rw [← matrixIdentity_25, mul_nonsing_inv _ (show IsUnit (toR γ).det from
            SymplecticGroup.symplectic_det (symplecticGroupMembership_15 (Rat.castHom ℝ) hγ))]
          exact Matrix.map_one _ ofReal_zero ofReal_one)]
      simp [valueEqZero_104]
    have k3 : IsUnit (U T).det := SymplecticGroup.symplectic_det ((g0Impl _).2 ⟨1, one_mem _, _, _, t2, rfl⟩).1
    have k4 : matrixMorGt T' * OptimalSubvarieties.toC (mulMembership γ b c) * U T = OptimalSubvarieties.toC (mulMembership γ b c) * matrixMorGt T * U T := by
      rw [mul_assoc, k1Impl, ← mul_assoc, ← mulIdentity_1014 l1 prodEqMul ofRealInv_2, mul_assoc, ← k2Impl, ← mul_assoc, ← k1Impl, mul_assoc, mulIdentity_1014 l1 prodEqMul h,
        mul_assoc]
    have k5 := congrArg (· * (U T)⁻¹) k4
    simp only [mul_nonsing_inv_cancel_right _ _ k3] at k5
    refine ⟨ofRealInv_2, ?_⟩
    rw [(A T h).2, (A T' ofRealInv_2).2, ← k5]
    exact (mul_nonsing_inv_cancel_right _ _ hd).symm
  refine fun T h => ⟨(A T h).1, finsuppIdentity_27 (A T h).1, (A T h).2, fun α hα =>
    ⟨(B T h α hα).1, (B T h α hα).2, fun β hβ => ?_⟩⟩
  refine injectiveLeCard (A _ (B T h _ (mulMemMulVecMulVec hβ hα)).1).1 (A _ (B _ (B T h α hα).1 β hβ).1).1 ?_
  rw [(B T h _ (mulMemMulVecMulVec hβ hα)).2, (B _ (B T h α hα).1 β hβ).2, (B T h α hα).2, toCIdentity, Matrix.mul_inv_rev]
  simp only [mul_assoc]

end OptimalSubvarieties.ModelSequenceOfBlowupsCondition
