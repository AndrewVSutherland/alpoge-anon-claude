module
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem tIdentity_29 (t : arithmeticAbelianHeights g → ℂ) : arithmeticAbelianHeights_19 (matrixInProof_117 t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | hNeInProof
  · simp only [arithmeticAbelianHeights_19, matrixEqAdd_10, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => hNeInProof (le_antisymm hij h)
    simp [arithmeticAbelianHeights_19, matrixEqAdd_10, hij, hji, hNeInProof]

private theorem addIdentity_1056 (x y : arithmeticAbelianHeights_4 g → ℂ) : matrixInProof_68 (x + y) = matrixInProof_68 x + matrixInProof_68 y := by
  simp only [matrixInProof_68, matrixInProof_117, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem smulApplySmulEqMulEq_11 (c : ℂ) (x : arithmeticAbelianHeights_4 g → ℂ) : matrixInProof_68 (c • x) = c • matrixInProof_68 x := by
  simp only [matrixInProof_68, matrixInProof_117, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem addIdentity_1175 (A B : Matrix (Fin g) (Fin g) ℂ) :
    arithmeticAbelianHeights_19 (A + B) = arithmeticAbelianHeights_19 A + arithmeticAbelianHeights_19 B := by
  funext p
  simp only [arithmeticAbelianHeights_19, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem matrixSmulApplyEq_3 (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    arithmeticAbelianHeights_19 (c • A) = c • arithmeticAbelianHeights_19 A := by
  funext p
  simp only [arithmeticAbelianHeights_19, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem isSymmInProof_25 (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def toFunMapAdd_36 (V : Matrix (Fin g) (Fin g) ℂ) : (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ where
  toFun := elimFactor (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [elimFactor]
    | some p =>
      simp only [elimFactor, Option.elim_some, Pi.add_apply, addIdentity_1056, Matrix.mul_add, Matrix.add_mul,
        addIdentity_1175]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [elimFactor, mul_assoc]
    | some p =>
      simp only [elimFactor, Option.elim_some, Pi.smul_apply, smulApplySmulEqMulEq_11, Matrix.mul_smul, Matrix.smul_mul,
        matrixSmulApplyEq_3, RingHom.id_apply]

private theorem linearMapIdentity_57 {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (toFunMapAdd_36 V).comp (toFunMapAdd_36 W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [toFunMapAdd_36, elimFactor]
  | some p =>
    change arithmeticAbelianHeights_19 (Vᵀ * matrixInProof_68 (elimFactor (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [matrixEqAct (fun τ hτ => isSymmInProof_25 W hτ)]
    have hc : Vᵀ * (Wᵀ * matrixInProof_68 x * W) * V = (W * V)ᵀ * matrixInProof_68 x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, matrixInProof_68, tIdentity_29]

private theorem mulEqAdd_177 (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * matrixInProof_67 ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [matrixInProof_67, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem nIdentity_51 (U : Matrix (Fin g) (Fin g) ℤ) (o q : arithmeticAbelianHeights_4 g) :
    ∃ n : ℤ, LinearMap.toMatrix' (toFunMapAdd_36 (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : matrixInProof_68 (Pi.single (none : arithmeticAbelianHeights_4 g) (1 : ℂ)) = 0 := by
      simp [matrixInProof_68, matrixInProof_117]
    cases o with
    | none => exact ⟨1, by simp [toFunMapAdd_36, elimFactor]⟩
    | some p => exact ⟨0, by simp [toFunMapAdd_36, elimFactor, hB, arithmeticAbelianHeights_19]⟩
  | some q =>
    have hB : matrixInProof_68 (Pi.single (some q) (1 : ℂ)) = matrixInProof_67 q := by
      simp [matrixInProof_68, matrixInProof_117, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [toFunMapAdd_36, elimFactor]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have hvImpl : toFunMapAdd_36 (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          arithmeticAbelianHeights_19 ((U.map ((↑) : ℤ → ℂ))ᵀ * matrixInProof_67 ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change arithmeticAbelianHeights_19 (_ * matrixInProof_68 (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [hvImpl]
      simp only [arithmeticAbelianHeights_19]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [mulEqAdd_177 _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [mulEqAdd_177 _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem nIdentity_38 (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (toFunMapAdd_36 (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using nIdentity_51 U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (toFunMapAdd_36 (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem mulEqLinearMap_2 (V : Matrix (Fin g) (Fin g) ℂ) :
    elimFactor (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (toFunMapAdd_36 V)) :=
  rfl

theorem contDiffInProof_7 (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (elimFactor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [mulEqLinearMap_2]
  exact ContinuousLinearMap.contDiff _

theorem linearMapDet_2 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : arithmeticAbelianHeights_4 g → ℂ) :
    LinearMap.det (fderiv ℂ (elimFactor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (elimFactor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ) = -1 := by
  rw [mulEqLinearMap_2, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := nIdentity_38 U
  obtain ⟨m, hm⟩ := nIdentity_38 U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, linearMapIdentity_57 hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end Arithmetic.AbelianHeights
