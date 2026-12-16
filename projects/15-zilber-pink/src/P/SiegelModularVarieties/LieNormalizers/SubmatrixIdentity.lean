import P.SiegelModularVarieties.LieNormalizers.LieNormalizer

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.GrpOverDetCondition
open Matrix Complex SiegelModularVarieties

variable {g r : ℕ}

def submatrixInProof {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) : Matrix (Fin (g + r)) (Fin (g + r)) R :=
  reindex finSumFinEquiv finSumFinEquiv A
def submatrixIdentity_2 (T : Pt (g + r)) : Pt r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)

theorem aEqB_88 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h : ∀ x y, A (finSumFinEquiv x) (finSumFinEquiv y) = B (finSumFinEquiv x) (finSumFinEquiv y)) : A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  exact h x y

theorem submatrixIdentity_49 {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) (x y : Fin g ⊕ Fin r) :
    submatrixInProof A (finSumFinEquiv x) (finSumFinEquiv y) = A x y := by simp [submatrixInProof]

theorem submatrixIdentity_53 (a : Pt g) (b : Matrix (Fin g) (Fin r) ℂ) (c : Matrix (Fin r) (Fin g) ℂ) (d : Pt r) :
    rankLeMinpoly (submatrixInProof (fromBlocks a b c d)) = a ∧ zzImpl (submatrixInProof (fromBlocks a b c d)) = b ∧ submatrixIdentity_2 (submatrixInProof (fromBlocks a b c d)) = d :=
  ⟨Matrix.ext fun i j => submatrixIdentity_49 _ (.inl i) (.inl j), Matrix.ext fun i j => submatrixIdentity_49 _ (.inl i) (.inr j),
    Matrix.ext fun i j => submatrixIdentity_49 _ (.inr i) (.inr j)⟩

theorem tEqSubmatrix_2 {T : Pt (g + r)} (hT : T.IsSymm) : T = submatrixInProof (fromBlocks (rankLeMinpoly T) (zzImpl T) (zzImpl T)ᵀ (submatrixIdentity_2 T)) :=
  aEqB_88 fun x y => by
    rw [submatrixIdentity_49]
    rcases x with i | i <;> rcases y with j | j
    exacts [rfl, rfl, hT.apply _ _, rfl]

section
variable {l m n : Type} [Fintype m]
theorem matrixIdentity_25 (A : Matrix l m ℝ) (B : Matrix m n ℝ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B := Matrix.map_mul (f := ofRealHom)
theorem matrixEqMul_64 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * matrixInProof_12 B).map re = A.map re * B := by
  ext i j; simp [matrixInProof_12, Matrix.mul_apply, re_sum]
theorem matrixEqMul_65 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * matrixInProof_12 B).map im = A.map im * B := by
  ext i j; simp [matrixInProof_12, Matrix.mul_apply, im_sum]
theorem matrixEqMul_70 (A : Matrix m l ℝ) (B : Matrix m n ℂ) : ((matrixInProof_12 A)ᵀ * B).map im = Aᵀ * B.map im := by
  ext i j; simp [matrixInProof_12, Matrix.mul_apply, im_sum]
end

theorem matrixEqToRows_4 (τ : Pt g) (v : subringInProof_9 g r ℂ) : matrixInProof_36 τ * v = v.toRows₁ - τ * v.toRows₂ := by
  conv_lhs => rw [← fromRows_toRows v]
  rw [matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem matrixEqToRows (τ : Pt g) (v : subringInProof_9 g r ℝ) : (matrixInProof_36 τ * matrixInProof_12 v).map re = v.toRows₁ - τ.map re * v.toRows₂ := by
  rw [matrixEqToRows_4, ← matrixEqMul_64]; ext i j; rfl

theorem matrixEqToRows_3 (τ : Pt g) (v : subringInProof_9 g r ℝ) : (matrixInProof_36 τ * matrixInProof_12 v).map im = -(τ.map im * v.toRows₂) := by
  rw [matrixEqToRows_4, ← matrixEqMul_65]; ext i j; exact zero_sub _

theorem matrixIdentity_1110 {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : matrixInProof_36 (rankLeMinpoly T) * matrixInProof_12 (morGt T) = zzImpl T := by
  have hu : IsUnit ((rankLeMinpoly T).map im).det := hT.2.2.det_pos.ne'.isUnit
  have h1 := matrixEqToRows (rankLeMinpoly T) (morGt T)
  have h2 := matrixEqToRows_3 (rankLeMinpoly T) (morGt T)
  conv_rhs at h1 => rw [morGt, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
  conv_rhs at h2 => rw [morGt, toRows₂_fromRows, Matrix.mul_neg, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
  exact Matrix.ext fun i j => Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem addIdentity_49 {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (S : Pt r) : T + distBound_6 g S = mvPolynomialEqAeval (rankLeMinpoly T) (morGt T) (ssImpl T + S) := by
  rw [mvPolynomialEqAeval, matrixIdentity_1110 hT, ssImpl, add_right_comm, add_sub_cancel_right]
  refine aEqB_88 fun x y => ?_
  rw [Matrix.add_apply, show distBound_6 g S = submatrixInProof _ from rfl, submatrixIdentity_49, ← submatrixInProof, submatrixIdentity_49]
  rcases x with i | i <;> rcases y with j | j
  exacts [add_zero _, add_zero _, (add_zero _).trans (hT.1.apply _ _), rfl]

theorem isSymmInProof_28 (V Z : Matrix (Fin g) (Fin r) ℂ) : ((2 : ℂ)⁻¹ • (Vᵀ * Z + Zᵀ * V)).IsSymm :=
  IsSymm.smul (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]) _

theorem morGtIdentity_20 {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : subringInProof_9 g r ℝ) {s : Pt r} (hs : s.IsSymm) :
    mvPolynomialEqAeval τ v s ∈ detEqUniv g r ∧ rankLeMinpoly (mvPolynomialEqAeval τ v s) = τ ∧ morGt (mvPolynomialEqAeval τ v s) = v ∧ ssImpl (mvPolynomialEqAeval τ v s) = s := by
  have h1 : rankLeMinpoly (mvPolynomialEqAeval τ v s) = τ := (submatrixIdentity_53 _ _ _ _).1
  have h2 : zzImpl (mvPolynomialEqAeval τ v s) = matrixInProof_36 τ * matrixInProof_12 v := (submatrixIdentity_53 _ _ _ _).2.1
  have h3 : morGt (mvPolynomialEqAeval τ v s) = v := by
    rw [morGt, h1, h2, matrixEqToRows, matrixEqToRows_3, Matrix.mul_neg, nonsing_inv_mul_cancel_left _ _ hτ.2.det_pos.ne'.isUnit,
      Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel, neg_neg, fromRows_toRows]
  refine ⟨⟨(hτ.1.fromBlocks rfl (hs.sub (isSymmInProof_28 _ _))).submatrix _, (congrArg (· ∈ pNeEval g) h1).mpr hτ⟩, h1, h3, ?_⟩
  rw [ssImpl, h2, h3, ← submatrixIdentity_2, show submatrixIdentity_2 (mvPolynomialEqAeval τ v s) = _ from (submatrixIdentity_53 _ _ _ _).2.2, sub_add_cancel]

theorem addIffPosDef {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : T ∈ pNeEval (g + r) ↔ ((ssImpl T).map im).PosDef := by
  have hY : ((rankLeMinpoly T).map im).PosDef := hT.2.2
  have e1 : T.map im = (fromBlocks ((rankLeMinpoly T).map im) ((zzImpl T).map im) ((zzImpl T).map im)ᴴ ((submatrixIdentity_2 T).map im)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    conv_lhs => rw [tEqSubmatrix_2 hT.1, submatrixInProof, reindex_apply, ← submatrix_map, fromBlocks_map]
    rfl
  have e2 : (ssImpl T).map im = (submatrixIdentity_2 T).map im - ((zzImpl T).map im)ᴴ * ((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im := by
    have h1 := matrixEqMul_70 (morGt T).toRows₂ (zzImpl T)
    have h2 := matrixEqMul_65 (zzImpl T)ᵀ (morGt T).toRows₂
    have h3 : (((rankLeMinpoly T).map im)⁻¹)ᵀ = ((rankLeMinpoly T).map im)⁻¹ := hY.inv.isHermitian
    conv_rhs at h1 => rw [morGt, toRows₂_fromRows, transpose_neg, transpose_mul, h3, Matrix.neg_mul]
    conv_rhs at h2 => rw [morGt, toRows₂_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, transpose_map]
    ext i j
    have h4 := congrFun (congrFun h1 i) j
    have h5 := congrFun (congrFun h2 i) j
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.map_apply, Matrix.neg_apply] at h4 h5
    simp only [ssImpl, submatrixIdentity_2, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_im,
      inv_mul_eq_div, div_ofNat_im, h4, h5]
    ring
  haveI := hY.isUnit.invertible
  have k : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
    fun A => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [show T ∈ pNeEval (g + r) ↔ (T.map im).PosDef from and_iff_right hT.1, k, k, e1, e2, posSemidef_submatrix_equiv,
    det_submatrix_equiv_self, hY.fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    mul_ne_zero_iff_left hY.det_pos.ne']

theorem matrixEqFromBlocks_5 (τ : Pt g) (Z : Matrix (Fin g) (Fin r) ℂ) (Z' : Matrix (Fin r) (Fin g) ℂ) (W : Pt r) :
    matrixInProof_37 (submatrixInProof (fromBlocks τ Z Z' W)) = (fromBlocks (matrixInProof_37 τ) (fromRows Z 0) (fromRows Z' 0) (fromRows W 1)).submatrix
      (e3Impl g r).symm finSumFinEquiv.symm := by
  have e : (1 : Pt (g + r)) = submatrixInProof (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, submatrixInProof, reindex_apply, submatrix_one_equiv]
  ext i j
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, matrixInProof_37, e]
  rcases x with (i | i) | i | i
  · exact (submatrixIdentity_49 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (submatrixIdentity_49 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (submatrixIdentity_49 _ (.inr i) y).trans (by cases y <;> rfl)
  · exact (submatrixIdentity_49 _ (.inr i) y).trans (by cases y <;> rfl)

theorem fieldIdentity {γ : matrixSymplecticGroup g ℂ} {τ τ' d : Pt g} (hτ : τ'.IsSymm) (h : γ * matrixInProof_37 τ = matrixInProof_37 τ' * d) (v : subringInProof_9 g r ℝ) (s : Pt r) :
    mulMembership γ (matrixInProof_12 v) s * matrixInProof_37 (submatrixInProof (r := r) (fromBlocks τ 0 0 0)) =
      matrixInProof_37 (mvPolynomialEqAeval τ' v s) * submatrixInProof (fromBlocks d (matrixInProof_12 v.toRows₂) 0 1) := by
  rw [mvPolynomialEqAeval, ← submatrixInProof, matrixEqFromBlocks_5, matrixEqFromBlocks_5, mulMembership, detEqFromCols, submatrixInProof, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, show matrixInProof_12 v.toRows₂ = (matrixInProof_12 v).toRows₂ from rfl]
  generalize matrixInProof_12 v = V
  have e1 : (matrixInProof_36 τ' * V)ᵀ = -(Vᵀ * J (Fin g) ℂ * matrixInProof_37 τ') := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_neg, matrixInProof_36, matrixInProof_37, J, transpose_fromCols, fromBlocks_mul_fromRows,
      transpose_neg, hτ.eq, fromRows_neg]
    simp
  have e2 : matrixInProof_37 τ' * V.toRows₂ + fromRows (matrixInProof_36 τ' * V) 0 = V := by
    rw [matrixEqToRows_4, matrixInProof_37, fromRows_mul, Matrix.one_mul]
    ext (i | i) j <;> simp
  have e3Impl : Vᵀ * J (Fin g) ℂ * V = V.toRows₂ᵀ * (matrixInProof_36 τ' * V) - (matrixInProof_36 τ' * V)ᵀ * V.toRows₂ := by
    have e4 : Vᵀ * J (Fin g) ℂ * (fromRows (matrixInProof_36 τ' * V) 0 : subringInProof_9 g r ℂ) = V.toRows₂ᵀ * (matrixInProof_36 τ' * V) := by
      generalize matrixInProof_36 τ' * V = Z
      conv_lhs => rw [← fromRows_toRows V]
      rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
      simp
    rw [← e4, e1, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc _ (matrixInProof_37 τ'), ← Matrix.mul_add, add_comm, e2]
  congr 2
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, h]
  · rw [fromRows_zero, Matrix.mul_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, e2, Matrix.mul_zero,
      zero_add, zero_add]
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, fromRows_mul, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
      e1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc _ γ, h, Matrix.mul_assoc _ (matrixInProof_37 τ')]
  · rw [fromRows_zero, Matrix.mul_zero, zero_add, fromBlocks_mul_fromRows, fromRows_mul, e3Impl]
    ext (i | i) j
    · simp; ring
    · simp

theorem matrixEqFromRows_3 {G : ℕ} (A : matrixSymplecticGroup G ℂ) (T : Pt G) :
    A * matrixInProof_37 T = fromRows (A.toBlocks₁₁ * T + A.toBlocks₁₂) (A.toBlocks₂₁ * T + A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [matrixInProof_37, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

theorem matrixIdentity_107 {G : ℕ} {α : matrixSymplecticGroup G ℚ} {T T' k k' : Pt G} (hk : IsUnit k.det) (hk' : IsUnit k'.det)
    (h : α.map (Rat.cast : ℚ → ℂ) * matrixInProof_37 T * k = matrixInProof_37 T' * k') : castToBlocks α T = T' := by
  rw [matrixEqFromRows_3, matrixInProof_37, fromRows_mul, fromRows_mul, Matrix.one_mul] at h
  obtain ⟨h1, h2⟩ := fromRows_inj h
  rw [← h2, det_mul] at hk'
  rw [← h2, ← Matrix.mul_assoc] at h1
  rw [castToBlocks, ((isUnit_iff_isUnit_det k).2 hk).mul_right_cancel h1,
    mul_nonsing_inv_cancel_right _ _ (isUnit_of_mul_isUnit_left hk')]

theorem castInProof_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem mulMembershipIdentity_4 (γ : matrixSymplecticGroup g ℚ) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) (f : ℚ →+* ℂ) :
    (mulMembership γ b c).map f = mulMembership (γ.map f) (b.map f) (c.map f) := by
  rw [mulMembership, mulMembership, ← castInProof_5 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) ℚ * γ = A
  generalize bᵀ * J (Fin g) ℚ * b = B
  ext i j
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective j
  rcases x with i | i | i <;> rcases y with j | j | j <;> simp [detEqFromCols, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]

theorem mulMembershipEqToR (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : subringInProof_9 g r ℝ) (s : Pt r) {γ : matrixSymplecticGroup g ℚ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) : castToBlocks (mulMembership γ b c) (mvPolynomialEqAeval τ v s) =
      mvPolynomialEqAeval (castToBlocks γ τ) (toR γ * v + matrixInProof_4 b) (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * v))) := by
  have hs := (((l2Impl g).2.2.2 γ hγ).2 τ hτ).1
  have hd : IsUnit ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂).det := by
    by_contra hc
    have h := hs.2.det_pos
    rw [castToBlocks, nonsing_inv_apply_not_isUnit _ hc, Matrix.mul_zero, Matrix.map_zero _ zero_im] at h
    rcases isEmpty_or_nonempty (Fin g) with h0 | h0
    · exact hc (by rw [det_isEmpty]; exact isUnit_one)
    · exact h.ne' det_zero
  have h1 : γ.map (Rat.castHom ℂ) * matrixInProof_37 τ = matrixInProof_37 (castToBlocks γ τ) *
      ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂) := by
    rw [matrixEqFromRows_3, matrixInProof_37, fromRows_mul, Matrix.one_mul, castToBlocks, nonsing_inv_mul_cancel_right _ _ hd]; rfl
  have h2 : γ.map (Rat.castHom ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff, ← castInProof_5 (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      SymplecticGroup.mem_iff.1 hγ]
  have hk : ∀ (d : Pt g) (u : Matrix (Fin g) (Fin r) ℂ), IsUnit d.det → IsUnit (submatrixInProof (fromBlocks d u 0 1)).det :=
    fun d u h => by rwa [submatrixInProof, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  have q : ∀ {m n : Type} (A : Matrix m n ℚ), matrixInProof_12 (matrixInProof_4 A) = A.map (Rat.castHom ℂ) := fun A => by
    ext i j; simp [matrixInProof_12, matrixInProof_4]
  have q1Impl : matrixInProof_12 (toR γ * v) = γ.map (Rat.castHom ℂ) * matrixInProof_12 v := by rw [matrixIdentity_25, ← q]; rfl
  have q2Impl : matrixInProof_12 (bkImpl (matrixInProof_4 b) (toR γ * v)) = bkImpl (b.map (Rat.castHom ℂ)) (γ.map (Rat.castHom ℂ) * matrixInProof_12 v) := by
    rw [← q1Impl, ← q, bkImpl, bkImpl, ← castInProof_5 ofRealHom]
    generalize toR γ * v = w
    refine (Matrix.map_sub _ ofReal_sub _ _).trans ?_
    rw [← matrixInProof_12, ← matrixInProof_12, matrixIdentity_25, matrixIdentity_25, matrixIdentity_25, matrixIdentity_25]
    rfl
  refine matrixIdentity_107 (hk 1 (matrixInProof_12 v.toRows₂) (by simp)) (hk _ (matrixInProof_12 (toR γ * v + matrixInProof_4 b).toRows₂) hd) ?_
  rw [Matrix.mul_assoc, ← fieldIdentity hτ.1 ((Matrix.one_mul _).trans (Matrix.mul_one _).symm), ← fieldIdentity hs.1 h1,
    ← Matrix.mul_assoc, show (mulMembership γ b c).map (Rat.cast : ℚ → ℂ) = _ from mulMembershipIdentity_4 γ b c (Rat.castHom ℂ),
    (((prodEqMul g r).1 ℂ).2.2 _ h2 _ _).2.1, Matrix.mul_one, ← q2Impl, ← q1Impl, ← q b, ← q c]
  congr 2 <;> ext i j <;> simp [matrixInProof_12] <;> ring

theorem denIdentity_18 (prodEqMul : CharZeroSymplecticGroupCondition) (γ : submoduleAddSubmonoid (g + r)) (h : baseVarInProof γ) (T : Pt (g + r)) :
    (den γ.1 T).det = (den (coeffMembership γ.1) (rankLeMinpoly T)).det := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (prodEqMul g r).2.2.1 γ h
  have k : ∀ x y, ((γ.1 (e3Impl g r x) (e3Impl g r y) : ℤ) : ℚ) = _ := fun x y => congrFun (congrFun e (e3Impl g r x)) (e3Impl g r y)
  have h1 : ∀ i j, γ.1 (.inr (Fin.castAdd r i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inl (.inr i)) (.inr (.inl j))).trans (by simp [mulMembership, detEqFromCols]))
  have h2 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inl j))).trans (by simp [mulMembership, detEqFromCols]))
  have h3 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inl j))).trans (by simp [mulMembership, detEqFromCols]))
  have h4 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inr j))).trans (by simp [mulMembership, detEqFromCols]))
  have h5 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.natAdd g j)) = if i = j then 1 else 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inr j))).trans (by simp [mulMembership, detEqFromCols, one_apply]))
  have e1 : den γ.1 T = submatrixInProof (fromBlocks (den (coeffMembership γ.1) (rankLeMinpoly T)) (zzImpl (den γ.1 T)) 0 1) := aEqB_88 fun x y => by
    rw [submatrixIdentity_49]
    rcases x with i | i <;> rcases y with j | j
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h1, coeffMembership, rankLeMinpoly]
    · rfl
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h4]
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h5, one_apply]
  rw [e1, submatrixInProof, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem mvPolynomialEqSubtype : ContinuousOn morGt (detEqUniv g r) ∧ ContinuousOn ssImpl (detEqUniv g r) := by
  have t : Continuous fun T : detEqUniv g r => rankLeMinpoly T.1 := continuous_subtype_val.matrix_submatrix _ _
  have z : Continuous fun T : detEqUniv g r => zzImpl T.1 := continuous_subtype_val.matrix_submatrix _ _
  have w : Continuous fun T : detEqUniv g r => submatrixIdentity_2 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have y := t.matrix_map continuous_im
  have y' : Continuous fun T : detEqUniv g r => ((rankLeMinpoly T.1).map im)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (y.matrix_det.inv₀ fun T => T.2.2.2.det_pos.ne').smul y.matrix_adjugate
  have u := y'.matrix_mul (z.matrix_map continuous_im)
  have v : Continuous fun T : detEqUniv g r => morGt T.1 := continuous_matrix fun i j => by
    rcases i with i | i
    · exact ((z.matrix_map continuous_re).matrix_elem i j).sub
        (((t.matrix_map continuous_re).matrix_mul u).matrix_elem i j)
    · exact (u.matrix_elem i j).neg
  have v2 : Continuous fun T : detEqUniv g r => matrixInProof_12 (morGt T.1).toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v.matrix_elem (.inr i) j)
  have s1 : Continuous fun T : detEqUniv g r => (matrixInProof_12 (morGt T.1).toRows₂)ᵀ * zzImpl T.1 + (zzImpl T.1)ᵀ * matrixInProof_12 (morGt T.1).toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  exact ⟨continuousOn_iff_continuous_restrict.2 v,
    continuousOn_iff_continuous_restrict.2 (w.add (s1.const_smul (2 : ℂ)⁻¹))⟩

theorem continuousGt_41 : Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r => mvPolynomialEqAeval p.1 p.2.1 p.2.2 := by
  have v0 : Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r => p.2.1 := continuous_snd.fst
  have v1 : Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r => (matrixInProof_12 p.2.1).toRows₁ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inl i) j)
  have v2 : Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r => matrixInProof_12 p.2.1.toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inr i) j)
  have z : Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r => matrixInProof_36 p.1 * matrixInProof_12 p.2.1 := by
    simp only [matrixEqToRows_4]
    exact v1.sub (continuous_fst.matrix_mul v2)
  have s1 : Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r =>
      (matrixInProof_12 p.2.1.toRows₂)ᵀ * (matrixInProof_36 p.1 * matrixInProof_12 p.2.1) + (matrixInProof_36 p.1 * matrixInProof_12 p.2.1)ᵀ * matrixInProof_12 p.2.1.toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  have s2 : Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r => p.2.2 - (2 : ℂ)⁻¹ •
      ((matrixInProof_12 p.2.1.toRows₂)ᵀ * (matrixInProof_36 p.1 * matrixInProof_12 p.2.1) + (matrixInProof_36 p.1 * matrixInProof_12 p.2.1)ᵀ * matrixInProof_12 p.2.1.toRows₂) :=
    continuous_snd.snd.sub (s1.const_smul (2 : ℂ)⁻¹)
  exact (continuous_fst.matrix_fromBlocks z z.matrix_transpose s2).matrix_reindex _ _

theorem morGtAddIdentity (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) : MorGtIsSymmCondition := by
  intro g r
  have h0 : ∀ T ∈ detEqUniv g r, mvPolynomialEqAeval (rankLeMinpoly T) (morGt T) (ssImpl T) = T := fun T hT => by
    have := addIdentity_49 hT 0
    rw [add_zero, distBound_6, fromBlocks_zero, reindex_apply, submatrix_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at this
    exact this.symm
  have h1 : ∀ T ∈ detEqUniv g r, (ssImpl T).IsSymm := fun T hT => (hT.1.submatrix _).add (isSymmInProof_28 _ _)
  refine ⟨fun T hT => ⟨h0 T hT, h1 T hT, addIffPosDef hT, addIdentity_49 hT⟩, fun τ hτ v s hs => ?_, denIdentity_18 prodEqMul, mvPolynomialEqSubtype.1, mvPolynomialEqSubtype.2,
    continuousGt_41, fun c hc T hT => ?_⟩
  · obtain ⟨a1, a2, a3, a4Impl⟩ := morGtIdentity_20 hτ v hs
    exact ⟨a1, a2, a3, a4Impl, fun γ hγ b c _ => mulMembershipEqToR l2Impl prodEqMul hτ v s hγ b c⟩
  obtain ⟨γ₀, hr⟩ := hc (rankLeMinpoly T) hT.2
  obtain ⟨b, hb⟩ : ∃ b : subringInProof_9 g r ℤ, ∀ i j, |(toR (derivationInProof γ₀.1) * morGt T + matrixInProof_4 (b.map Int.cast)) i j| ≤ 1 :=
    ⟨Matrix.of fun i j => -round ((toR (derivationInProof γ₀.1) * morGt T) i j), fun i j => by
      simp only [matrixInProof_4, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, Int.cast_neg, Rat.cast_neg,
        ← sub_eq_add_neg]
      exact (abs_sub_round _).trans (by norm_num)⟩
  have hk : ((2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b.map Int.cast)) (toR (derivationInProof γ₀.1) * morGt T)).IsSymm :=
    ((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _
  obtain ⟨γ, h, s, e, hx⟩ := (prodEqMul g r).2.2.2 γ₀ b _ (((h1 T hT).map re).add hk)
  have hs : s.IsSymm := by
    obtain ⟨γ', -, b', s', hs', e'⟩ := (((prodEqMul g r).1 ℚ).1 _).1 ((prodEqMul g r).2.2.1 γ h).1
    have k := fun x y => congrFun (congrFun (e.symm.trans e') (e3Impl g r x)) (e3Impl g r y)
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => by
      simpa [mulMembership, detEqFromCols] using k (.inl i) (.inr (.inr j))
    rwa [show s = s' from Matrix.ext fun i j => by simpa [mulMembership, detEqFromCols] using k (.inr (.inl i)) (.inr (.inr j))]
  have singleIdentity := mulMembershipEqToR l2Impl prodEqMul (τ := rankLeMinpoly T) hT.2 (morGt T) (ssImpl T) ((l2Impl g).2.1 γ₀).1 (b.map Int.cast) s
  rw [h0 T hT, ← e, ← (l2Impl _).1, ← (l2Impl _).1] at singleIdentity
  obtain ⟨a1, a2, a3, a4Impl⟩ := morGtIdentity_20 hr.1 (toR (derivationInProof γ₀.1) * morGt T + matrixInProof_4 (b.map Int.cast))
    (s := ssImpl T + matrixInProof_12 (matrixInProof_4 s + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b.map Int.cast)) (toR (derivationInProof γ₀.1) * morGt T)))
    ((h1 T hT).add (IsSymm.map ((hs.map _).add hk) ofReal))
  refine ⟨γ, h, ?_⟩
  rw [singleIdentity]
  refine ⟨a1, by rwa [a2], by rwa [a3], fun i j => ?_⟩
  rw [a4Impl]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((hx i j).trans (by norm_num))
  generalize (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b.map Int.cast)) (toR (derivationInProof γ₀.1) * morGt T) = B
  simp only [matrixInProof_12, matrixInProof_4, Matrix.add_apply, Matrix.map_apply, add_re, ofReal_re]
  ring

end OptimalSubvarieties.GrpOverDetCondition
