import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition2
import P.EffectiveAbelianVarieties.RiemannForms.AltPos
import P.EffectiveAbelianVarieties.RiemannForms.MulEqFactorial2

namespace RealInnerProductSpaceRealInnerSmulTheory

open RealInnerProductSpace Module Matrix

private theorem aLeB_10 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace PrimeCharPCondition_10

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : PrimeCharPCondition_10 R V} {t : ℕ}
  [FiniteDimensional ℝ V]

theorem MatrixCondition_6.adjointEqFactorial_3 (h : F.MatrixCondition_6 t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), r ≤ t ∧ (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (factorialInProof_17 t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.submoduleEqLinearMap ht M
  choose χ hχ using fun l => h.isIntegralDistinct_2 ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = factorialInProof_25 t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (factorialInProof_25 t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ factorialInProof_25 t * (factorialInProof_10 t * (t + 2) ^ t) :=
    fun l k => by
      refine aLeB_10 (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.hEmbedIdentity, mul_assoc (factorialInProof_25 t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l)) (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := mulEqFactorial_2 (G := of fun l => c (χ l • s))
    (X := factorialInProof_10 t * (t * (factorialInProof_25 t * (factorialInProof_10 t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = factorialInProof_25 t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.hEmbedIdentity (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.hEmbedIdentity, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, c1,
        dotProduct_single] at q
      simpa [factorialInProof_25, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, hr, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (factorialInProof_17 t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, factorialInProof_17]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end PrimeCharPCondition_10

end RealInnerProductSpaceRealInnerSmulTheory

namespace ExplicitAbelianVarieties

open Matrix RealInnerProductSpaceRealInnerSmulTheory ComputableAlgebraicNumbers

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {t k g : ℕ}

private theorem computableFactorial_4 : Computable factorialInProof_17 := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := affineHeightIdeal.pow (affineHeightIdeal.add .id (.const 2)) .id
  have hd : Computable factorialInProof_25 :=
    affineHeightIdeal.instFactorialMax (affineHeightIdeal.mul (affineHeightIdeal.instFactorialMax .id) (affineHeightIdeal.pow (affineHeightIdeal.add (affineHeightIdeal.mul .id .id) (.const 1)) .id))
  have hi : Computable linearIndependentFintypeCardLe := affineHeightIdeal.pow (affineHeightIdeal.add (affineHeightIdeal.mul (affineHeightIdeal.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable factorialInProof_10 := affineHeightIdeal.mul (affineHeightIdeal.mul (.const 2) hi) (affineHeightIdeal.instFactorialMax hi)
  exact affineHeightIdeal.mul (affineHeightIdeal.instFactorialMax .id)
    (affineHeightIdeal.pow (affineHeightIdeal.add (affineHeightIdeal.mul hc (affineHeightIdeal.mul .id (affineHeightIdeal.mul (affineHeightIdeal.mul hd (affineHeightIdeal.mul hc hρ)) hρ))) (.const 1)) .id)

private theorem tLeFactorial (t : ℕ) : t ≤ (factorialInProof_17 t).factorial :=
  ((Nat.self_le_factorial t).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.self_le_factorial _)

theorem MatrixSquareAlternatingBlockData.matrixEqFactorial_4 (hE : MatrixSquareAlternatingBlockData j E) (hκ : Fintype.card κ ≤ t) (hS : SubringMatrixAddSubgroupCondition j E t)
    (he : e ∈ subringMatrix j) (eeImpl : e * e = e) : ∃ r ≤ t * t, ∃ (x : Fin r → Matrix κ κ ℤ) (w : Matrix κ κ ℤ),
      (∀ i, x i ∈ subringMatrix j) ∧ (∀ i, x i * e = x i) ∧
        w * ∑ i, (x i)ᵀ * E * x i = (factorialInProof_17 (t * t)).factorial • e := by
  obtain ⟨F, adjoint, norm⟩ := hE.adjointEqAdj
  have submoduleMvPolynomial_4 : F.MatrixCondition_6 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (subringMatrix j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hr, hx, hw⟩ := submoduleMvPolynomial_4.adjointEqFactorial_3
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext eeImpl)
  refine ⟨r, hr, fun i => x i, w * E⁻¹, fun i => (x i).2, fun i => congrArg Subtype.val (hx i), ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
    using congrArg Subtype.val hw

theorem MatrixSquareAlternatingBlockData.posSemidefInProof_5 (hE : MatrixSquareAlternatingBlockData j E) {r : ℕ} {x : Fin r → Matrix κ κ ℤ}
    (hx : ∀ i, x i ∈ subringMatrix j) : (jᵀ * (∑ i, (x i)ᵀ * E * x i).map ((↑) : ℤ → ℝ)).PosSemidef := by
  change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
  rw [map_sum, Finset.mul_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have c : j * _ = _ * j := hx i j rfl
  convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x i)) using 1
  rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← transpose_mul, c, transpose_mul]
  rfl

theorem BijectiveCondition.coverIdentity {P : Matrix (Fin g) κ ℂ} (p : BijectiveCondition P j) (he : e ∈ subringMatrix j) :
    ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P * e.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    have := congrFun (hx a) b
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using this⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key : ∀ Y : Matrix (Fin g) κ ℂ, Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y →
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := fun Y hY => by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, ofRealIdentity_12, ofRealIdentity_12, ofRealIdentity_12,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.equivEqZero (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  have c : j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j := he j rfl
  refine ⟨P * e.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← altEq, Matrix.mul_assoc, ← ofRealIdentity_12, ← c, ofRealIdentity_12, ← Matrix.mul_assoc, p.1,
    Matrix.smul_mul]

theorem BijectiveCondition.mulIdentity_1421 {P : Matrix (Fin g) κ ℂ} (p : BijectiveCondition P j) (alt : Eᵀ = -E)
    (pullPosSemidef : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef) (k₀ : k ≠ 0) {S : Matrix κ κ ℤ} (hS : S * E = k • 1) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      ThetaCharacteristics.K.subringMvPolynomial Ω ∧ N.det ≠ 0 ∧ N * (matrixInProof_84 Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = k • 1 := by
  have scale : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ),
      (k • (1 : Matrix ι ι ℤ)).map ((↑) : ℤ → ℝ) *ᵥ x = k • x := fun x => by
    change (Int.castRingHom ℝ).mapMatrix _ *ᵥ x = _
    rw [map_nsmul, map_one, smul_mulVec, one_mulVec]
  obtain ⟨Ω, N, C, mvPowerSeriesPderiv, hN, hP, hE⟩ := mulIdentity_43 p alt (posDefInProof_9 p.mulEqDet_2 k₀ pullPosSemidef fun x y hy =>
    ⟨S *ᵥ y, by rw [← mulVecDotProductEq_10, ← hy, mulVec_mulVec, ← castIdentity_2, hS, scale]⟩)
  refine ⟨Ω, N, C, S * (Cᵀ * -J (Fin g) ℤ), mvPowerSeriesPderiv, hN, hP, hE, ?_⟩
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  obtain ⟨j', p', -⟩ := existsMatrixOfReal mvPowerSeriesPderiv
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (Matrix.ext_iff_mulVec.2 fun m => ?_)
  obtain ⟨x, hx⟩ := p.2.2 (N *ᵥ matrixInProof_84 Ω *ᵥ fun i => (m i : ℂ))
  have hx' : P *ᵥ (fun i => (x i : ℂ)) = N *ᵥ matrixInProof_84 Ω *ᵥ fun i => (m i : ℂ) := hx
  rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductGt_3] at hx'
  obtain rfl : C.map ((↑) : ℤ → ℝ) *ᵥ x = m := p'.2.1 (inj hx')
  change Matrix.map _ _ *ᵥ _ = Matrix.map _ _ *ᵥ _
  rw [scale, mulVec_mulVec, ← castIdentity_2, Matrix.mul_assoc C, Matrix.mul_assoc S, hE, hS, castIdentity_2,
    ← mulVec_mulVec, scale, mulVec_smul]

theorem zIdentity_65 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (hMulEqOne_4 : Q * M = 1)
    (hQ : ∀ z ∈ addSubgroupInProof_3 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ addSubgroupInProof_3 Ω) {j}
    (p : BijectiveCondition (matrixInProof_84 Ω) j) : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin h ⊕ Fin h) ℤ)
      (B : Matrix (Fin h ⊕ Fin h) (Fin r) ℤ) (P : Matrix (Fin g) (Fin r) ℂ), B * A ∈ subringMatrix j ∧ A * B = 1 ∧
        BijectiveCondition P (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) ∧
          M * P = matrixInProof_84 Ω * B.map ((↑) : ℤ → ℂ) ∧ ∀ z, z ∈ Λ ↔ ∃ m : Fin r → ℤ, P *ᵥ ((↑) ∘ m) = z := by
  obtain ⟨e, eeImpl, he⟩ := p.mulIdentity_370 (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := matrixInProof_84 Ω with hP
  have hMulIdentity_41 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMulEqOne_4, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.equivEqZero ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [altEq, altEq, castIdentity_2, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, hMulIdentity_41]
  obtain ⟨r, A, B, fMemTop, AB⟩ := mulIdentity_369 idem
  have eB : e * B = B := by rw [← fMemTop, Matrix.mul_assoc, AB, Matrix.mul_one]
  have hAlt : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← castIdentity_2, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have mapsToIdentity : BijectiveCondition (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [ofRealIdentity_12, ofRealIdentity_12, altEq, altEq, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← castIdentity_2, fMemTop, hMulIdentity_41, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← castIdentity_2, eB,
          ← mulVec_mulVec, mulVecDotProductGt_3]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← hAlt x, ← hAlt y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← mulVecDotProductGt_3, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← castIdentity_2, fMemTop, hMulIdentity_41,
        ← mulVec_mulVec, hy', mulVec_mulVec, hMulEqOne_4, one_mulVec]
  refine ⟨r, A, B, _, fMemTop ▸ eeImpl, AB, mapsToIdentity, ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← castIdentity_2, eB]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := latticeIff.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← mulVecDotProductEq_10, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← castIdentity_2, fMemTop, hMulIdentity_41,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, hMulEqOne_4, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq_10]
      exact hQ _ (latticeIff.2 ⟨_, rfl⟩)

theorem factorialComputableFactorial_2 : ComputableAddSubgroupCondition_5 := by
  refine ⟨fun t => factorialInProof_17 (t * t), computableFactorial_4.comp (affineHeightIdeal.mul .id .id),
    fun g h t Λ W j ht ⟨hW, M, Q, hMulEqOne_4, hQ, hM⟩ p hS => ?_⟩
  obtain ⟨j', p', hE⟩ := existsMatrixOfReal hW
  obtain rfl : j = j' := p.equivEqZero (p.1.trans p'.1.symm)
  obtain ⟨n, A, B, P, eeImpl, AB, mapsToIdentity, hImpRight, weierstrassPIdentity⟩ := zIdentity_65 hMulEqOne_4 hQ hM p
  obtain ⟨r, hr, x, w, hx, rangeMeasure, hw⟩ := hE.matrixEqFactorial_4 (by simpa [two_mul] using ht) hS eeImpl
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, AB, Matrix.one_mul])
  replace hr := hr.trans (tLeFactorial _)
  have pullPosSemidef := hE.posSemidefInProof_5 hx
  have k₀ := (factorialInProof_17 (t * t)).factorial_ne_zero
  generalize (factorialInProof_17 (t * t)).factorial = k at hr hw k₀ ⊢
  obtain ⟨G, hG⟩ : ∃ G, ∑ i, (x i)ᵀ * -J (Fin h) ℤ * x i = G := ⟨_, rfl⟩
  have alt : Gᵀ = -G := by simp [← hG, transpose_sum, mul_assoc]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← hG, Finset.mul_sum]
    simp only [← mul_assoc, ← transpose_mul, rangeMeasure]
  rw [hG] at hw pullPosSemidef
  obtain ⟨Ω, N, C, D, mvPowerSeriesPderiv, hN, hP, hC, InlPolynomialCondition⟩ := mapsToIdentity.mulIdentity_1421 (E := Bᵀ * G * B) (S := A * w * Aᵀ)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
    (by
      have := pullPosSemidef.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
      rw [conjTranspose_eq_transpose_of_trivial] at this
      rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
        ← castIdentity_2, AE, castIdentity_2, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]) k₀
    (by rw [Matrix.mul_assoc, AE, Matrix.mul_assoc, ← Matrix.mul_assoc w, hw, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, AB, Matrix.mul_one, AB])
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  have PD : P * D.map ((↑) : ℤ → ℂ) = k • (N * matrixInProof_84 Ω) := by
    rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← castIdentity_2, InlPolynomialCondition]
    change N * (_ * (Int.castRingHom ℂ).mapMatrix _) = _
    rw [map_nsmul, map_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  choose T hT using fun i => p.coverIdentity (hx i)
  refine ⟨Ω, N, mvPowerSeriesPderiv, hN, fun z hz => ?_, fun z hz => ?_, r, hr, fun i => k • (T i * M * N), fun i => x i * B * D,
    fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (weierstrassPIdentity _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq_10] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := latticeIff.1 hz
    refine (weierstrassPIdentity _).2 ⟨D *ᵥ m, ?_⟩
    rw [← mulVecDotProductEq_10, mulVec_mulVec, PD, mulVec_mulVec, smul_mulVec]
    rfl
  · rw [castIdentity_2, castIdentity_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc (T i) _ (B.map _),
      ← hImpRight, Matrix.mul_assoc (T i) _ (D.map _), Matrix.mul_assoc M, PD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · have sum : ∑ i, (x i * B * D)ᵀ * -J (Fin h) ℤ * (x i * B * D) = Dᵀ * (Bᵀ * G * B) * D := by
      simp only [← hG, Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
    rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, InlPolynomialCondition, transpose_smul,
      transpose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← pow_two] at sum
    refine neg_injective ?_
    simpa only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, smul_neg] using sum

end ExplicitAbelianVarieties
