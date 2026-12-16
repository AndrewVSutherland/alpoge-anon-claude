import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev matrixInProof_222 : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev matrixInProof_82 : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem mulIdentity_7 (x y : Matrix ι ι ℤ) : isAlgebraicIff (x * y) = isAlgebraicIff x * isAlgebraicIff y := matrixInProof_222.map_mul x y
theorem addIdentity_75 (x y : Matrix ι ι ℤ) : isAlgebraicIff (x + y) = isAlgebraicIff x + isAlgebraicIff y := matrixInProof_222.map_add x y
theorem matrixMapNegEq_2 (x : Matrix ι ι ℤ) : isAlgebraicIff (-x) = -isAlgebraicIff x := matrixInProof_222.map_neg x
theorem matrixEqOne_5 : isAlgebraicIff (1 : Matrix ι ι ℤ) = 1 := matrixInProof_222.map_one
theorem mulIdentity_4 (x y : Matrix ι ι ℚ) : matrixInProof_4 (x * y) = matrixInProof_4 x * matrixInProof_4 y := matrixInProof_82.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem matrixMapInjectiveEq (n : ℤ) (x : Matrix ι ι ℤ) : isAlgebraicIff (n • x) = (n : ℚ) • isAlgebraicIff x := by
  ext i j
  simp [isAlgebraicIff]
omit [Fintype ι] [DecidableEq ι] in
theorem injectiveInProof_5 {x y : Matrix ι ι ℤ} (h : isAlgebraicIff x = isAlgebraicIff y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem injectiveMatrix_3 {x y : Matrix ι ι ℚ} (h : matrixInProof_4 x = matrixInProof_4 y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem traceIdentity_6 (x : Matrix ι ι ℤ) : (isAlgebraicIff x).trace = (x.trace : ℤ) := by simp [isAlgebraicIff, Matrix.trace]
omit [DecidableEq ι] in
theorem traceIdentity_25 (x : Matrix ι ι ℚ) : (matrixInProof_4 x).trace = (x.trace : ℚ) := by simp [matrixInProof_4, Matrix.trace]
theorem mulIdentity_131 {R : Type} [CommRing R] (x y : Matrix ι ι R) : valuationLePow x *ᵥ comapIffValuation_3 y = comapIffValuation_3 (x * y) := by
  ext ⟨i, j⟩
  simp [valuationLePow, comapIffValuation_3, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem matrixTraceEq (a : Matrix ι ι ℤ) : toSubmoduleInProof (comapIffValuation_3 a) = comapIffValuation_3 (matrixInProof_4 (isAlgebraicIff a)) := by
  ext p
  simp [toSubmoduleInProof, comapIffValuation_3, matrixInProof_4, isAlgebraicIff]
theorem traceIdentity_30 (valuationIdentity_8 : MatrixSubringIdentityCondition) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    subringIdentity (valuationLePow E) (comapIffValuation_3 (matrixInProof_4 x)) (comapIffValuation_3 (matrixInProof_4 y)) = ((xᵀ * isAlgebraicIff E * y).trace : ℚ) := by
  rw [((valuationIdentity_8 ι E 0 0).1 _ _).1, ← traceIdentity_25, mulIdentity_4, mulIdentity_4]
  rfl
theorem nLePow {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem detIdentityLeCard_6 (valuationIdentity_8 : MatrixSubringIdentityCondition) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (hJImpl : ∀ i j, |J i j| ≤ X) :
    detIdentity (valuationLePow E) (valuationLePow J) (toSubmoduleInProof (comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : matrixInProof_4 (isAlgebraicIff (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change matrixInProof_82 (matrixInProof_222 _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [detIdentity, matrixTraceEq, mulIdentity_131, ((valuationIdentity_8 ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * matrixInProof_4 (isAlgebraicIff E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hJImpl _ _)
    simp only [matrixInProof_4, isAlgebraicIff, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem e3Impl (P : MatrixIntermediateFieldCondition_9) (valuationIdentity_8 : MatrixSubringIdentityCondition) : E3 := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE xNeZeroIsHomogeneousXNotMem hJImpl env inlInr_2 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hValuePos_3 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, eW⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => comapIffValuation_3 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (valuationIdentity_8 ι E J θ).2.2.2.1 T
    have ne : comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (comapIffValuation_3 (2 • 1)) W T' ((valuationIdentity_8 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨comapIffValuation_3 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N inlInr_2 => by
        obtain ⟨u, isUnitComap, hu⟩ := G σ hσ N inlInr_2
        refine ⟨_, (valuationIdentity_8 ι E J θ).2.2.2.2.2 N σ u isUnitComap, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((mulIdentity_131 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z) →
        Dual (valuationLePow E) (𝒪.map φ) (comapIffValuation_3 (matrixInProof_4 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = comapIffValuation_3 (2 • a) from rfl, matrixTraceEq, traceIdentity_30 valuationIdentity_8, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.mNePolynomial.pos (toSubmoduleInProof (comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := detIdentityLeCard_6 valuationIdentity_8 hE hJImpl
      have n2Impl := nLePow p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize detIdentity (valuationLePow E) (valuationLePow J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right n2Impl (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 xNeZeroIsHomogeneousXNotMem, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) hValuePos_3, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((eW _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((eW _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [traceIdentity_30 valuationIdentity_8] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end ThetaFunctions
