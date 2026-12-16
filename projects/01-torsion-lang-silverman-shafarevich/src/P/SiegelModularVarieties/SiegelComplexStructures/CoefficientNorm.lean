import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix
variable {g : ℕ}

private theorem mulEqOne_48 (c : submoduleAddSubmonoid g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem mulEqOne_111 (c : submoduleAddSubmonoid g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem toRIdentity_2 (x y : matrixSymplecticGroup g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem mulIdentity_12 (x y : matrixSymplecticGroup g ℤ) : derivationInProof (x * y) = derivationInProof x * derivationInProof y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem toRIdentity_20 (x y : matrixSymplecticGroup g ℤ) : toR (derivationInProof (x * y)) = toR (derivationInProof x) * toR (derivationInProof y) := by
  rw [mulIdentity_12, toRIdentity_2]

private theorem derivationIdentity_47 (z : matrixSymplecticGroup g ℚ) : ∃ (D : ℕ) (w : matrixSymplecticGroup g ℤ), 0 < D ∧ derivationInProof w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [derivationInProof, hw]⟩

private theorem toRBound {P : matrixSymplecticGroup g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : matrixSymplecticGroup g ℤ | (toR (derivationInProof w) * (P⁻¹ * (toR (derivationInProof w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : matrixSymplecticGroup g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : idealMvPowerSeries_2 g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have hAddGt : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : matrixSymplecticGroup g ℝ := diagonal s * Uᵀ with hR
  set carrierInProof_31 : matrixSymplecticGroup g ℝ := U * diagonal (fun i => (s i)⁻¹) with hCastSuccIdentity_2
  have hMulIdentity_281 : R * carrierInProof_31 = 1 := by
    rw [hR, hCastSuccIdentity_2, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hAddGt, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have hMulIdentity_452 : carrierInProof_31 * R = 1 := by
    rw [hR, hCastSuccIdentity_2, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have hMulIdentity_439 : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have hMulEqMatrix_3 : P⁻¹ = carrierInProof_31 * carrierInProof_31ᵀ := by
    apply inv_eq_right_inv
    rw [← hMulIdentity_439, Matrix.mul_assoc, ← Matrix.mul_assoc R, hMulIdentity_281, Matrix.one_mul, ← transpose_mul,
      hMulIdentity_452, transpose_one]
  clear_value R carrierInProof_31
  have hQ : ∀ W : matrixSymplecticGroup g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * carrierInProof_31) * (R * W * carrierInProof_31)ᵀ).trace := by
    intro W
    rw [hMulEqMatrix_3, ← hMulIdentity_439, transpose_mul, transpose_mul]
    have e1 : W * (carrierInProof_31 * carrierInProof_31ᵀ * Wᵀ * (Rᵀ * R)) = (W * (carrierInProof_31 * carrierInProof_31ᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * carrierInProof_31 * (carrierInProof_31ᵀ * (Wᵀ * Rᵀ)) = R * (W * (carrierInProof_31 * carrierInProof_31ᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : matrixSymplecticGroup g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have htrImpl : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [htrImpl]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set valuationLePow : idealMvPowerSeries_2 g → idealMvPowerSeries_2 g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |carrierInProof_31 i a| * |R b j| with hbdImpl
  refine (Set.finite_Icc (fun i j => -⌈valuationLePow i j⌉) (fun i j => ⌈valuationLePow i j⌉) :
    (Set.Icc _ _ : Set (idealMvPowerSeries_2 g → idealMvPowerSeries_2 g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (derivationInProof w) with hW
  set X := R * W * carrierInProof_31 with hX
  have indepInProof_42 : W = carrierInProof_31 * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMulIdentity_452, Matrix.one_mul, Matrix.mul_assoc,
      hMulIdentity_452, Matrix.mul_one]
  have hXc : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have hNormLeX : ∀ i j, |(w i j : ℝ)| ≤ valuationLePow i j := by
    intro i j
    have hSubEqMapMul : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [hSubEqMapMul, indepInProof_42]
    simp only [mul_apply]
    calc |∑ b, (∑ a, carrierInProof_31 i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, carrierInProof_31 i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |carrierInProof_31 i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = valuationLePow i j := by
          rw [hbdImpl]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (hNormLeX i j)).1
    have : -(⌈valuationLePow i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (hNormLeX i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem matrixDivisibility (β : submoduleAddSubmonoid g) (h : CoreCondition 4 β.1 1 ∨ CoreCondition 4 β.1 (-1)) (p q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => β.1 p.1 q.1 * (β⁻¹ : submoduleAddSubmonoid g).1 q.2 p.2) - 1) p q := by
  have hmodImpl : ∀ A B : matrixSymplecticGroup g ℤ, CoreCondition 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using hmodImpl _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [hmodImpl _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : submoduleAddSubmonoid g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (mulEqOne_111 β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : submoduleAddSubmonoid g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : submoduleAddSubmonoid g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : matrixSymplecticGroup g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : matrixSymplecticGroup g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1Impl, q2Impl⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = q1Impl <;> by_cases h2 : p2 = q2Impl
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem zMod_120 (β : submoduleAddSubmonoid g) (m : matrixSymplecticGroup g ℤ) :
    (Matrix.of fun p q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => β.1 p.1 q.1 * (β⁻¹ : submoduleAddSubmonoid g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem matrixEqPow_24 (β : submoduleAddSubmonoid g) (w : matrixSymplecticGroup g ℤ) (n : ℕ) :
    (Matrix.of fun p q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => β.1 p.1 q.1 * (β⁻¹ : submoduleAddSubmonoid g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, zMod_120, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem surjectiveEqMatrix (hL2 : TendstoFilterCondition) (β : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    matrixInProof_17 (arithmeticActionImpl β.1 τ) = (toR (derivationInProof (β⁻¹).1))ᵀ * matrixInProof_17 τ * toR (derivationInProof (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have hToRIdentity_2 : toR (derivationInProof β.1) * toR (derivationInProof (β⁻¹).1) = 1 := by
    rw [← toRIdentity_20, mulEqOne_48]; simp [toR, derivationInProof]
  have hinv : (toR (derivationInProof β.1))⁻¹ = toR (derivationInProof (β⁻¹).1) := Matrix.inv_eq_right_inv hToRIdentity_2
  have hspImpl : (toR (derivationInProof β.1))ᵀ * J (Fin g) ℝ * toR (derivationInProof β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (derivationInProof m)) (SymplecticGroup.mem_iff'.1 β.2)
    have hJImpl : toR (derivationInProof (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (derivationInProof β.1ᵀ) = (toR (derivationInProof β.1))ᵀ := by simp [toR, derivationInProof, Matrix.transpose_map]
    simpa only [toRIdentity_20, hJImpl, hT] using h'
  have hJImpl : J (Fin g) ℝ * toR (derivationInProof β.1) = (toR (derivationInProof (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (derivationInProof β.1)
        = (toR (derivationInProof β.1) * toR (derivationInProof (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (derivationInProof β.1) := by
          rw [hToRIdentity_2, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (derivationInProof (β⁻¹).1))ᵀ * ((toR (derivationInProof β.1))ᵀ * J (Fin g) ℝ * toR (derivationInProof β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (derivationInProof (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [hspImpl]
  rw [matrixInProof_17, matrixInProof_17, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (derivationInProof β.1) * ofRealIdentity τ * toR (derivationInProof (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (derivationInProof β.1) * ofRealIdentity τ * toR (derivationInProof (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJImpl]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem toRIdentity_18 {𝔩 : Lie g} {β : submoduleAddSubmonoid g} (h : numberFieldHeight (derivationInProof β.1) 𝔩 𝔩) {W : matrixSymplecticGroup g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : matrixSymplecticGroup g ℚ) (hA : A ∈ 𝔩) :
    toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1) * toR A = toR A * (toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1)) := by
  have hQ1Impl : derivationInProof β.1 * derivationInProof (β⁻¹).1 = 1 := by rw [← mulIdentity_12, mulEqOne_48]; simp [derivationInProof]
  have hA' : derivationInProof (β⁻¹).1 * A * derivationInProof β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv hQ1Impl]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ1Impl, Matrix.one_mul, Matrix.mul_assoc, hQ1Impl, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [toRIdentity_2] at hc
  have hR1 : toR (derivationInProof β.1) * toR (derivationInProof (β⁻¹).1) = 1 := by rw [← toRIdentity_2, hQ1Impl]; simp [toR]
  calc toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1) * toR A
      = toR (derivationInProof β.1) * (W * (toR (derivationInProof (β⁻¹).1) * toR A * toR (derivationInProof β.1))) * toR (derivationInProof (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (derivationInProof β.1) * (toR (derivationInProof (β⁻¹).1) * toR A * toR (derivationInProof β.1) * W) * toR (derivationInProof (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem toREqMatrix (hL1Impl : coefficientNormImpl) (hL2 : TendstoFilterCondition) (frameInProof_11 : LieToRCondition) {𝔩 : Lie g} {τ : Pt g} {β : submoduleAddSubmonoid g}
    (hN : SubSubmoduleCondition 𝔩 τ) (hArithmeticActionMemSubmodule : arithmeticActionImpl β.1 τ ∈ submoduleSubmodule 𝔩 τ) {W : matrixSymplecticGroup g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1) * toR A =
      toR A * (toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1))) :
    (toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1) * ((matrixInProof_17 τ)⁻¹ *
      (toR (derivationInProof β.1) * W * toR (derivationInProof (β⁻¹).1))ᵀ * matrixInProof_17 τ)).trace = (W * ((matrixInProof_17 τ)⁻¹ * Wᵀ * matrixInProof_17 τ)).trace := by
  have h8Impl := (frameInProof_11 g 𝔩 τ _ hN hW).2 _ hArithmeticActionMemSubmodule
  rw [surjectiveEqMatrix hL2 β hN.1] at h8Impl
  set B := toR (derivationInProof β.1) with hB
  set valuationSubringTotalDegree := toR (derivationInProof (β⁻¹).1) with hBi
  set P := matrixInProof_17 τ with hP
  have hR1 : B * valuationSubringTotalDegree = 1 := by rw [hB, hBi, ← toRIdentity_20, mulEqOne_48]; simp [toR, derivationInProof]
  have hR2Impl : valuationSubringTotalDegree * B = 1 := by rw [hB, hBi, ← toRIdentity_20, mulEqOne_111]; simp [toR, derivationInProof]
  have hT2Impl : Bᵀ * valuationSubringTotalDegreeᵀ = 1 := by rw [← Matrix.transpose_mul, hR2Impl, Matrix.transpose_one]
  have hdetImpl : IsUnit P.det := by rw [((hL1Impl g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have logHeightInProof_11 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdetImpl
  have hinv : (valuationSubringTotalDegreeᵀ * P * valuationSubringTotalDegree)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (valuationSubringTotalDegreeᵀ * P * valuationSubringTotalDegree) = B * (P⁻¹ * (Bᵀ * valuationSubringTotalDegreeᵀ) * P) * valuationSubringTotalDegree := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT2Impl, Matrix.mul_one, logHeightInProof_11, Matrix.mul_one, hR1]
  rw [hinv] at h8Impl
  rw [← h8Impl]
  have hDepthEqBy_2 : ∀ M : matrixSymplecticGroup g ℝ, valuationSubringTotalDegree * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hR2Impl, Matrix.one_mul]
  have hEquivIdentity_4 : ∀ M : matrixSymplecticGroup g ℝ, Bᵀ * (valuationSubringTotalDegreeᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hT2Impl, Matrix.one_mul]
  have key : B * W * valuationSubringTotalDegree * (B * P⁻¹ * Bᵀ * (B * W * valuationSubringTotalDegree)ᵀ * (valuationSubringTotalDegreeᵀ * P * valuationSubringTotalDegree)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * valuationSubringTotalDegree := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hDepthEqBy_2, hEquivIdentity_4]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR2Impl, Matrix.one_mul]

theorem QuotientGroupMkOutEqMulTheory.coefficientNormInProof_10 : coefficientNormImpl → TendstoFilterCondition → SubmoduleFinrankCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → SymplecticGroupSubDepCondition → LieToRCondition → MatrixIntermediateFieldCondition → C2Impl := by
  intro hL1Impl hL2 _ _ frameInProof_19 frameInProof_20 frameInProof_11 submoduleMatrix_60 g 𝔩 τ β hT hws
  have hα : derivationInProof β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ pNeEval g := hT.1.1
  have hact : arithmeticActionImpl β.1 = castToBlocks (derivationInProof β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨lieInProof_138, hSubsetAdjoinIdentity⟩ := (frameInProof_20 g _ hα).1 𝔩
  obtain ⟨-, -, hrestImpl⟩ := (frameInProof_20 g _ hα).2.2 𝔩 lieInProof_138 hSubsetAdjoinIdentity
  obtain ⟨-, hT', -, himgImpl, -⟩ := hrestImpl τ hτ
  have hT'' := hT' hT
  have hIsAdmissibleEqMemConsOfMem : submoduleSubmodule lieInProof_138 (castToBlocks (derivationInProof β.1) τ) = submoduleSubmodule 𝔩 τ := by rw [← himgImpl, ← hact, hws]
  have h1 : 𝔩 ≤ lieInProof_138 := ((frameInProof_19 g 𝔩 τ).2 hT).2.2 lieInProof_138 _ hT''.1 hIsAdmissibleEqMemConsOfMem.ge
  have h2 : lieInProof_138 ≤ 𝔩 := ((frameInProof_19 g lieInProof_138 _).2 hT'').2.2 𝔩 τ hT.1 hIsAdmissibleEqMemConsOfMem.le
  have hDerivationEqLeAntisymm : numberFieldHeight (derivationInProof β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at hSubsetAdjoinIdentity
  refine ⟨hDerivationEqLeAntisymm, fun hβ z hz => ?_⟩
  have hdiagInProof : τ ∈ submoduleSubmodule 𝔩 τ := ⟨hτ, by simp⟩
  have hArithmeticActionMemSubmodule : arithmeticActionImpl β.1 τ ∈ submoduleSubmodule 𝔩 τ := hws ▸ ⟨τ, hdiagInProof, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := derivationIdentity_47 z
  have hwc : ∀ A ∈ 𝔩, toR (derivationInProof w) * toR A = toR A * toR (derivationInProof w) := by
    intro A hA
    rw [← toRIdentity_2, ← toRIdentity_2, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : matrixSymplecticGroup g ℝ → ℝ := fun W => (W * ((matrixInProof_17 τ)⁻¹ * Wᵀ * matrixInProof_17 τ)).trace with hQ
  set f : ℕ → matrixSymplecticGroup g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have hColMembership : ∀ n, (∀ A ∈ 𝔩, toR (derivationInProof (f n)) * toR A = toR A * toR (derivationInProof (f n))) ∧
      Q (toR (derivationInProof (f n))) = Q (toR (derivationInProof w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have hfsImpl : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := toRIdentity_18 hDerivationEqLeAntisymm ih.1
      rw [hfsImpl, toRIdentity_20, toRIdentity_20]
      exact ⟨hc, (toREqMatrix hL1Impl hL2 frameInProof_11 hT.1 hArithmeticActionMemSubmodule hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : matrixSymplecticGroup g ℤ | Q (toR (derivationInProof w')) ≤ Q (toR (derivationInProof w))}) (fun n => (hColMembership n).2.le)
    (toRBound ((hL1Impl g).1 τ hτ).2.2.1 _)
  have hcancelImpl : ∀ (c : submoduleAddSubmonoid g) (x y : matrixSymplecticGroup g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, mulEqOne_111, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply hcancelImpl (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have hvImpl := matrixEqPow_24 β w (b - a)
  rw [hfix] at hvImpl
  have hAddEqOneMem := submoduleMatrix_60 (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) _ (fun p => w p.1 p.2) (b - a) (matrixDivisibility β hβ)
    (Nat.sub_pos_of_lt hab) hvImpl
  rw [← pow_one (Matrix.of _), matrixEqPow_24, pow_one] at hAddEqOneMem
  have hLogBound_62 : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun hAddEqOneMem (i, j)
  have hMulIdentity_442 : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [mulEqOne_111, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, hLogBound_62]
  have hq := congrArg derivationInProof hMulIdentity_442
  rw [mulIdentity_12, mulIdentity_12, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end SiegelModularVarieties
