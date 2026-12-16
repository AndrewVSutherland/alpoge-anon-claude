import P.EffectiveAbelianVarieties.ThetaNullHeights.MatrixDetCondition
import P.EffectiveAbelianVarieties.ThetaNullHeights.HasDerivAtGtIntermediateField

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem idealOfVarsIdentity {U : Matrix ν ν ℤ} (hU : IsUnit U.det) : ∃ U', U * U' = 1 ∧ U' * U = 1 :=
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
private theorem mulVecDotProductEq_18 (U : Matrix ν ν ℤ) (x : ν → ℝ) : ofRealIdentity (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ ofRealIdentity x := by
  funext i
  simp [ofRealIdentity, mulVec, dotProduct]

private theorem evenDiag {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 := fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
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
theorem symMap (h : subringMvPolynomial Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) : subringMvPolynomial (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem isSymmTransposeMul (h : subringMvPolynomial Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) : subringMvPolynomial ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := idealOfVarsIdentity hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, algebraMapIdentity_163 h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem addIdentity_148 (h : subringMvPolynomial Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, subringMvPolynomial W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, symMap h hS.neg, ?_⟩
  ext i j
  simp

theorem mulIdentity_178 (h : subringMvPolynomial Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, subringMvPolynomial W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := idealOfVarsIdentity hU
  refine ⟨_, isSymmTransposeMul h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, algebraMapIdentity_163 h2, transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem existsMatrix_3 {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : SymMapSymSymMapData ν, ∀ Ω : Matrix ν ν ℂ, subringMvPolynomial Ω → T.MatrixDetCondition_2 Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : SymMapSymSymMapData ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      mulMemOfReal := (0, -S.diag)
      hEqInProof_10 := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [weierstrassPIdentity, R, mulVec, dotProduct])⟩
      hEqInProof_8 := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (weierstrassPIdentity l).2 i + (R *ᵥ (weierstrassPIdentity l).1) i = _
        simp [weierstrassPIdentity, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [sym, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, mapsToIdentity (Ω + S.map (↑)) (T.map a) = mapsToIdentity Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ ofRealIdentity a.1 + ofRealIdentity (a.2 - R *ᵥ a.1) = Ω *ᵥ ofRealIdentity a.1 + ofRealIdentity a.2
    rw [sub_eq_add_neg, addIdentity_68, symEq_4, mulVecDotProductEq_18, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : mapsToIdentity (Ω + S.map (↑)) (nNeValuation 2 T.mulMemOfReal) = -d := by
    funext i
    simp [mapsToIdentity, nNeValuation, T, weierstrassPIdentity, ofRealIdentity, d, mulVec, dotProduct, div_eq_inv_mul]
  have h2 : (T.map a + nNeValuation 2 T.mulMemOfReal).1 = a.1 := by
    funext i
    simp [nNeValuation, T, weierstrassPIdentity]
  have h3 : ((sym (nNeValuation 2 T.mulMemOfReal) (T.map a) : ℝ) : ℂ) = ofRealIdentity a.1 ⬝ᵥ d := by
    simp [sym, nNeValuation, T, weierstrassPIdentity, ofRealIdentity, d, dotProduct, div_eq_inv_mul, mul_comm]
  have h4 : aevalIdentity_4 (Ω + S.map (↑)) (mapsToIdentity Ω a + -d) = aevalIdentity_4 Ω (mapsToIdentity Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := evenDiag hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i => (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have h6Impl : 2 • d = fun i => (S i i : ℂ) := funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [h6Impl]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (ex (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← mulEqOne_10 k, ← addEqMul_2, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, algebraicIndependentEqZero, intermediateFieldInProof, intermediateFieldInProof, addIdentity_23, hper, h1, h2, h3, h4, ← mul_assoc, ← addEqMul_2]
  congr 2
  simp

theorem existsMatrix_2 {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : SymMapSymSymMapData ν, ∀ Ω : Matrix ν ν ℂ, subringMvPolynomial Ω → T.MatrixDetCondition_2 Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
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
          left_inv := fun a => by simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      mulMemOfReal := 0
      hEqInProof_10 := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2), Prod.ext (zModGt_8 U' l.1).symm (zModGt_8 Uᵀ l.2).symm⟩
      hEqInProof_8 := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2), Prod.ext (zModGt_8 U l.1).symm (zModGt_8 U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, sym, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, mapsToIdentity ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) = (U.map (↑))ᵀ *ᵥ mapsToIdentity Ω a := fun a => by
    change _ *ᵥ ofRealIdentity (R' *ᵥ a.1) + ofRealIdentity (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [mulVecDotProductEq_18, mulVecDotProductEq_18, mulVec_mulVec, Matrix.mul_assoc, algebraMapIdentity_163 h1, Matrix.mul_one, mapsToIdentity, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : nNeValuation 2 T.mulMemOfReal = 0 := by
      ext i <;> simp [nNeValuation, T, weierstrassPIdentity]
    have h6Impl : ofRealIdentity (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ mapsToIdentity Ω a = ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a := by
      change ofRealIdentity (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [mulVecDotProductEq_18, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, algebraMapIdentity_163 h1, one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : aevalIdentity_4 ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ mapsToIdentity Ω a) = aevalIdentity_4 Ω (mapsToIdentity Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = ex ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [zModGt_8, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add, dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, algebraicIndependentEqZero, h5, add_zero, intermediateFieldInProof, intermediateFieldInProof, hper, h6Impl, h7]
    simp [sym, oneIdentity_14]

end ExplicitAbelianVarieties
