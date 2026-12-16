import P.ExplicitAbelianVarieties.ThetaHeightBounds.Tangent

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure SymMapSymSymMapData (ν : Type) [Fintype ν] where
  map : FinInProof ν ≃ₗ[ℝ] FinInProof ν
  mulMemOfReal : (ν → ℤ) × (ν → ℤ)
  hEqInProof_10 : ∀ l, ∃ l', map (explicitBounds_2 l) = explicitBounds_2 l'
  hEqInProof_8 : ∀ l, ∃ l', map.symm (explicitBounds_2 l) = explicitBounds_2 l'
  sym_map : ∀ a b, explicitBounds (map a) (map b) = explicitBounds a b

def SymMapSymSymMapData.MatrixDetCondition_2 (T : SymMapSymSymMapData ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a,
    explicitBounds_3 W (T.map a) = A *ᵥ explicitBounds_3 Ω a) ∧
    ∀ a, expInProof_6 Ω a = κ * expDifferentiable 1 (nNeValuation 2 T.mulMemOfReal) (expInProof_6 W) (T.map a)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem idealOfVarsIdentity {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ U', U * U' = 1 ∧ U' * U = 1 :=
  ⟨U⁻¹, mul_nonsing_inv U hU, nonsing_inv_mul U hU⟩

private theorem algebraMapIdentity_163 {R : Type} [CommRing R] {U U' : Matrix ν ν ℤ} (h : U * U' = 1) :
    U.map ((↑) : ℤ → R) * U'.map (↑) = 1 := by
  have h1 := map_mul (Int.castRingHom R).mapMatrix U U'
  rw [h, map_one] at h1
  exact h1.symm

omit [DecidableEq ν] in
private theorem zModGt_8 {R : Type} [CommRing R] (U : Matrix ν ν ℤ) (l : ν → ℤ) :
    (fun i => ((U *ᵥ l) i : R)) = U.map (↑) *ᵥ fun i => (l i : R) := by
  funext i
  simp [mulVec, dotProduct]

omit [DecidableEq ν] in
private theorem mulVecDotProductEq_30 (U : Matrix ν ν ℤ) (x : ν → ℝ) :
    explicitBounds_5 (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ explicitBounds_5 x := by
  funext i
  simp [explicitBounds_5, mulVec, dotProduct]

private theorem evenDiag {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 :=
    fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
  have h : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
    · have : f p.swap = f p := by
        simp only [f, Prod.fst_swap, Prod.snd_swap, hS.apply p.1 p.2]
        obtain h | h := eq_or_ne p.1 p.2
        · simp only [h]
        · rw [ite_eq_right h, ite_eq_right h.symm]
          ring
      rw [this, CharTwo.add_self_eq_zero]
    · have h : p.2 = p.1 := congrArg Prod.fst e
      simp only [f, h, ite_true]
      generalize (l p.1 : ZMod 2) = x
      generalize (S p.1 p.1 : ZMod 2) = y
      revert x y
      decide
  rw [← ZMod.intCast_eq_zero_iff_even, ← h, Fintype.sum_prod_type]
  simp [f, dotProduct, mulVec, Finset.mul_sum]

omit [Fintype ν] [DecidableEq ν] in
theorem symMap (h : IsSymmPosDefCondition Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    IsSymmPosDefCondition (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem isSymmTransposeMul (h : IsSymmPosDefCondition Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    IsSymmPosDefCondition ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := idealOfVarsIdentity hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, algebraMapIdentity_163 h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem addIdentity_148 (h : IsSymmPosDefCondition Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, IsSymmPosDefCondition W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, symMap h hS.neg, ?_⟩
  ext i j
  simp

theorem mulIdentity_178 (h : IsSymmPosDefCondition Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, IsSymmPosDefCondition W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := idealOfVarsIdentity hU
  refine ⟨_, isSymmTransposeMul h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, algebraMapIdentity_163 h2,
    transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem existsMatrix_3 {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : SymMapSymSymMapData ν, ∀ Ω : Matrix ν ν ℂ, IsSymmPosDefCondition Ω → T.MatrixDetCondition_2 Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : SymMapSymSymMapData ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by
            simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      mulMemOfReal := (0, -S.diag)
      hEqInProof_10 := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [explicitBounds_2, R, mulVec, dotProduct])⟩
      hEqInProof_8 := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (explicitBounds_2 l).2 i + (R *ᵥ (explicitBounds_2 l).1) i = _
        simp [explicitBounds_2, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [explicitBounds, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, explicitBounds_3 (Ω + S.map (↑)) (T.map a) = explicitBounds_3 Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ explicitBounds_5 a.1 + explicitBounds_5
      (a.2 - R *ᵥ a.1) = Ω *ᵥ explicitBounds_5 a.1 + explicitBounds_5 a.2
    rw [sub_eq_add_neg, explicitBoundsIdentity_6, explicitBoundsIdentity_10, mulVecDotProductEq_30, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : explicitBounds_3 (Ω + S.map (↑)) (nNeValuation 2 T.mulMemOfReal) = -d := by
    funext i
    simp [explicitBounds_3, nNeValuation, T, explicitBounds_2, explicitBounds_5, d, mulVec, dotProduct,
      div_eq_inv_mul]
  have h2 : (T.map a + nNeValuation 2 T.mulMemOfReal).1 = a.1 := by
    funext i
    simp [nNeValuation, T, explicitBounds_2]
  have h3 : ((explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map a) : ℝ) : ℂ) = explicitBounds_5 a.1 ⬝ᵥ d := by
    simp [explicitBounds, nNeValuation, T, explicitBounds_2, explicitBounds_5, d, dotProduct, div_eq_inv_mul,
      mul_comm]
  have h4 : expInProof_21 (Ω + S.map (↑)) (explicitBounds_3 Ω a + -d) = expInProof_21 Ω
    (explicitBounds_3 Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := evenDiag hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i =>
      (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have h6Impl : 2 • d = fun i => (S i i : ℂ) :=
        funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [h6Impl]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (expInProof_3 (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← expEqOne_3 k, ← expIdentity_4, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, expDifferentiable, expInProof_6, expInProof_6, addIdentity_79, hper, h1, h2, h3, h4,
    ← mul_assoc, ← expIdentity_4]
  congr 2
  simp

theorem existsMatrix_2 {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : SymMapSymSymMapData ν, ∀ Ω : Matrix ν ν ℂ, IsSymmPosDefCondition Ω →
      T.MatrixDetCondition_2 Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
  obtain ⟨U', h1, h2⟩ := idealOfVarsIdentity hU
  let R : Matrix ν ν ℝ := U.map (↑)
  let R' : Matrix ν ν ℝ := U'.map (↑)
  have h3 : R * R' = 1 := algebraMapIdentity_163 h1
  have h4 : R' * R = 1 := algebraMapIdentity_163 h2
  let T : SymMapSymSymMapData ν :=
    { map :=
        { toFun := fun a => (R' *ᵥ a.1, Rᵀ *ᵥ a.2)
          invFun := fun a => (R *ᵥ a.1, R'ᵀ *ᵥ a.2)
          map_add' := fun a b => Prod.ext (mulVec_add ..) (mulVec_add ..)
          map_smul' := fun c a => Prod.ext (mulVec_smul ..) (mulVec_smul ..)
          left_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      mulMemOfReal := 0
      hEqInProof_10 := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2),
        Prod.ext (zModGt_8 U' l.1).symm (zModGt_8 Uᵀ l.2).symm⟩
      hEqInProof_8 := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2),
        Prod.ext (zModGt_8 U l.1).symm (zModGt_8 U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, explicitBounds, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, explicitBounds_3 ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) =
    (U.map (↑))ᵀ *ᵥ explicitBounds_3 Ω a := fun a => by
    change _ *ᵥ explicitBounds_5 (R' *ᵥ a.1) + explicitBounds_5 (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [mulVecDotProductEq_30, mulVecDotProductEq_30, mulVec_mulVec, Matrix.mul_assoc, algebraMapIdentity_163 h1,
      Matrix.mul_one, explicitBounds_3, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : nNeValuation 2 T.mulMemOfReal = 0 := by
      ext i <;> simp [nNeValuation, T, explicitBounds_2]
    have h6Impl : explicitBounds_5 (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ explicitBounds_3 Ω a = explicitBounds_5 a.1 ⬝ᵥ
      explicitBounds_3 Ω a := by
      change explicitBounds_5 (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [mulVecDotProductEq_30, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, algebraMapIdentity_163 h1,
        one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : expInProof_21 ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ explicitBounds_3 Ω a) =
      expInProof_21 Ω (explicitBounds_3 Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = expInProof_3 ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [zModGt_8, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
        dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, expDifferentiable, h5, add_zero, expInProof_6, expInProof_6, hper, h6Impl, h7]
    simp [explicitBounds, expEqOne]

end ExplicitAbelianVarieties

end
