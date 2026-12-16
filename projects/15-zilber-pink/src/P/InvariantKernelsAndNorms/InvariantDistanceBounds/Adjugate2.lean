import P.InvariantKernelsAndNorms.InvariantDistanceBounds.Adjugate
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix
theorem adjugateInProof_2 : MatrixSubringCondition := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with hAlgebraMapEqEval
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hNLeX : (n : ℤ) ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have derivInProof_3 : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [hAlgebraMapEqEval, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hXc : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ hClosedBallMembership derivInProof_3 _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have hFinitePlaceIdentity_4 : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := hFinitePlaceIdentity_4.to_subtype
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' ℚ (fun r : R => zeroLocusGt (r : MatrixMvPolynomialCondition n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → MatrixMvPolynomialCondition n ℤ := fun k => ((a k : R) : MatrixMvPolynomialCondition n ℤ) with hrrImpl
  have hAdjugate_3 : ∀ k, rr k ∈ R := fun k => (a k).2
  have linearIndependentInProof_54 : LinearIndependent ℚ (fun k => zeroLocusGt (rr k)) := hli
  have hCardIdentity_8 : Fintype.card κ ≤ n := by
    have := linearIndependentInProof_54.fintype_card_le_finrank
    simpa using this
  have hCardIdentity_93 : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast hCardIdentity_8 : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans hNLeX
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have hd0Impl : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← mulIdentity_545 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply yEqZero_20 rr linearIndependentInProof_54 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with hSubringGtMvPolynomial
  set v : Fin n → MatrixMvPolynomialCondition n ℤ := fun j i => Pm i j with hvImpl
  have setInProof_2 : A * Pm = 0 := matrixEqZero_114 A
  have mulLeAdd : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun setInProof_2 k) j
    simpa [Matrix.mul_apply, dotProduct, hA, hvImpl] using this
  have hValueEqZero_16 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : zeroLocusGt r ∈ Submodule.span ℚ (Set.range (fun k => zeroLocusGt (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => zeroLocusGt (r : MatrixMvPolynomialCondition n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← hspanImpl] at h
      exact h
    rw [dotProduct_comm]
    exact valueEqZero_553 rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact mulLeAdd k j)
  have hAb : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (hAdjugate_3 k) i).trans (by exact_mod_cast hBX)
  have hAdjugate_2 : ∀ i k, |Aᵀ i k| ≤ X := fun i k => hAb k i
  have boundedDegree_138 : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := cardMatrix_6 A Aᵀ X X hAb hAdjugate_2 k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have varsX : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hpowImpl : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          adjugateCard H _ varsX boundedDegree_138 k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorialLePow_17 hCardIdentity_8 hNLeX hX1
      _ ≤ X ^ (n + 3 * n) := hpowImpl n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := detLeCard_11 H _ boundedDegree_138
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorialLePow_17 hCardIdentity_8 hNLeX hX1
      _ ≤ X ^ (n + 3 * n) := hpowImpl n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          cardMatrix_6 _ _ _ _ hAdjugate_2 hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          cardMatrix_6 _ _ _ _ hM1 hAb i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [hSubringGtMvPolynomial, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg hClosedBallMembership (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => hValueEqZero_16 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (hXc (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (hAdjugate_3 k)
      simpa [Matrix.mulVec, dotProduct, hA, cardIdentityIdentity_9, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := matrixEqDet_24 A x hAx
    have hsum : ∑ j, x j • cardIdentity_2 (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, cardIdentityIdentity_9, hvImpl, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0Impl
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • cardIdentity_2 (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K aevalPderiv_5 hK hnd
    obtain ⟨N, inlInr, hMulIdentityEqSqrt, hNa⟩ := factorialEqZero R v hValueEqZero_16 K hK hnd (X ^ (4 * n + 5)) X (by positivity) hClosedBallMembership
      hvb (fun i j => (aevalPderiv_5 i j).trans hBX)
    refine ⟨N, inlInr, ?_, hNa⟩
    have hfin := factorialLePow_5 n X hX2 hNLeX
    have := (hMulIdentityEqSqrt.trans hfin).trans (hXc (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this
end PureShimura.InvariantKernel
