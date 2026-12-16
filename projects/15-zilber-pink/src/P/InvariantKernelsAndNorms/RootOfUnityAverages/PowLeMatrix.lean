import Mathlib
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.TraceOneTrace

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)

theorem ofRealEqComapIdentity_4 {n : ℕ} (A : FlipCondition n ℝ) (z : MatrixMvPolynomialCondition n ℝ) : A.map ofReal *ᵥ comapIdentity z = comapIdentity (A *ᵥ z) := by
  ext i
  simp [comapIdentity, Matrix.mulVec, dotProduct]

theorem ofRealIdentity_30 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : D.ofRealIdentity_2 y = (ad D.L ℝ y).map ofReal := by
  ext i j
  simp [Dt.ofRealIdentity_2, ad, comapIdentity, Matrix.sum_apply]

theorem valueEqZero_1087 (D : Dt) : ad D.L ℝ (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 := by
  simp [ad]

theorem vEqZero_44 (D : Dt) (t : FlipCondition D.n ℝ)
    (ht : ∀ x, t * ad D.L ℝ x = ad D.L ℝ (t *ᵥ x) * t) (intermediateFieldAdjoin_54 : t *ᵥ D.y₀ = D.y₀)
    (h0 : ∀ ξ : MatrixMvPolynomialCondition D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0)
    (v : MatrixMvPolynomialCondition D.n ℝ) (hvImpl : v ∈ D.pp D.y₀) (htv : t *ᵥ v = v) : v = 0 := by
  have h3 : ad D.L ℝ D.y₀ ^ 3 = -ad D.L ℝ D.y₀ := D.mem.1
  have hc : t * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ * t := by
    have := ht D.y₀
    rwa [intermediateFieldAdjoin_54] at this
  rw [Dt.pp, LinearMap.mem_range] at hvImpl
  obtain ⟨w, hw⟩ := hvImpl
  simp only [Matrix.mulVecLin_apply] at hw
  have hAv : ad D.L ℝ D.y₀ *ᵥ (ad D.L ℝ D.y₀ *ᵥ v) = -v := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_three', h3, Matrix.neg_mulVec]
  set u := ad D.L ℝ D.y₀ *ᵥ v with hu
  have ha1Impl : D.ofRealIdentity_2 D.y₀ *ᵥ comapIdentity v = comapIdentity u := by rw [ofRealIdentity_30, ofRealEqComapIdentity_4]
  have ha2Impl : D.ofRealIdentity_2 D.y₀ *ᵥ comapIdentity u = -comapIdentity v := by
    rw [ofRealIdentity_30, ofRealEqComapIdentity_4, hAv]
    ext i
    simp [comapIdentity]
  have htu : t *ᵥ u = u := by
    rw [hu, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, htv]
  set ξ : MatrixMvPolynomialCondition D.n ℂ := (2 : ℂ)⁻¹ • (I • comapIdentity u + comapIdentity v) with hξ
  have hComapIdentityIdentity_2 : D.ofRealIdentity_2 D.y₀ *ᵥ ξ = (2 : ℂ)⁻¹ • (-(I • comapIdentity v) + comapIdentity u) := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, ha1Impl, ha2Impl]
    simp
  have hHinv : D.ofRealIdentity_2 D.y₀ *ᵥ (D.ofRealIdentity_2 D.y₀ *ᵥ ξ) = -ξ := by
    rw [hComapIdentityIdentity_2, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, ha1Impl, ha2Impl, hξ]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hpmImpl : D.pm D.y₀ *ᵥ ξ = ξ := by
    rw [Dt.pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
      hHinv, hComapIdentityIdentity_2]
    ext i
    simp only [hξ, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * comapIdentity v i) * Complex.I_sq
  have hT : t.map ofReal *ᵥ ξ = ξ := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, ofRealEqComapIdentity_4, ofRealEqComapIdentity_4, htu, htv]
  have hz := h0 ξ hpmImpl hT
  ext i
  have hi := congrFun hz i
  simp [hξ, comapIdentity] at hi
  have hreImpl := congrArg Complex.re hi
  simpa using hreImpl

theorem mulIdentity_442 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : FlipCondition n ℝ) (w : Fin j → ℝ) :
    (B *ᵥ w) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem matrixOfReal_2 (D : Dt) (t P : FlipCondition D.n ℝ) (hI : IsAlgebraicInlIdentityCondition D t D.y₀)
    (hW : ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c : ℕ) (β : (Fin 0 → ℂ) →L[ℂ] MatrixMvPolynomialCondition D.n ℂ) (χ : (Fin 0 → ℂ) → MatrixMvPolynomialCondition D.n ℝ)
    (hch : HasDerivAtCondition c D t D.y₀ (d := 0) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * isKillingDistinct D.L ℝ * B = 0) (hA : ∃ A : FlipCondition j ℝ, P * B = B * A) : P * B = 0 := by
  have h0 : ∀ ξ : MatrixMvPolynomialCondition D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0 := by
    intro ξ h1 h2
    obtain ⟨a, rfl⟩ := (hch.mulMemLinearMap ξ).2 ⟨h1, h2⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hfix : ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → v = 0 := fun v hvImpl htv =>
    vEqZero_44 D t hI.1.1.2 hI.2.2.1 h0 v hvImpl htv
  obtain ⟨A, hA⟩ := hA
  have hsizeInProof_2 := hW (LinearMap.range (P * B).mulVecLin) (by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP]
    · rw [hA, ← Matrix.mulVec_mulVec, mulIdentity_442, hB]
      simp
    · intro v hvImpl htv
      rw [hfix v hvImpl htv, valueEqZero_1087, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  have hz : ∀ u, (P * B) *ᵥ u = 0 := fun u => by
    have hm : (P * B) *ᵥ u ∈ LinearMap.range (P * B).mulVecLin := ⟨u, rfl⟩
    rw [hsizeInProof_2] at hm
    exact (Submodule.mem_bot ℝ).1 hm
  ext i k
  have := congrFun (hz (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem matrixEqZeroOrPos (D : Dt) (t P : FlipCondition D.n ℝ) (hI : IsAlgebraicInlIdentityCondition D t D.y₀)
    (hW : ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c d : ℕ) (β : (Fin d → ℂ) →L[ℂ] MatrixMvPolynomialCondition D.n ℂ) (χ : (Fin d → ℂ) → MatrixMvPolynomialCondition D.n ℝ)
    (hch : HasDerivAtCondition c D t D.y₀ (d := d) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * isKillingDistinct D.L ℝ * B = 0) (hA : ∃ A : FlipCondition j ℝ, P * B = B * A) (logHeightInProof_8 : P * B ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (matrixOfReal_2 D t P hI hW hP c β χ hch j B hB hA) logHeightInProof_8
  · exact hd


theorem mulIdentity_605 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : FlipCondition n ℝ) (v w : Fin j → ℝ) :
    (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = v ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem traceIdentity_92 (D : Dt) (i j : Fin D.n) :
    ((D.L.c i).map (Int.cast : ℤ → ℝ) * (D.L.c j).map (Int.cast : ℤ → ℝ)).trace =
      (((D.L.c i * D.L.c j).trace : ℤ) : ℝ) := by
  have h := Matrix.map_mul (L := D.L.c i) (M := D.L.c j) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at h
  rw [← h]
  simp [Matrix.trace, Matrix.diag]

theorem traceIdentity_99 (D : Dt) (x y : MatrixMvPolynomialCondition D.n ℝ) :
    x ⬝ᵥ (isKillingDistinct D.L ℝ *ᵥ y) = (ad D.L ℝ x * ad D.L ℝ y).trace := by
  have rhs : (ad D.L ℝ x * ad D.L ℝ y).trace =
      ∑ i, ∑ j, x i * (y j * (((D.L.c i * D.L.c j).trace : ℤ) : ℝ)) := by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, traceIdentity_92]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [rhs]
  simp only [dotProduct, Matrix.mulVec, isKillingDistinct, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mulIdentity_1486 (D : Dt) (g : FlipCondition D.n ℝ) (hg : N.IsUnitCondition D g) : gᵀ * isKillingDistinct D.L ℝ * g = isKillingDistinct D.L ℝ := by
  obtain ⟨hu, hc⟩ := hg
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hinv' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have sumBound : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g⁻¹ := by
    intro x
    calc ad D.L ℝ (g *ᵥ x) = ad D.L ℝ (g *ᵥ x) * (g * g⁻¹) := by rw [hinv, mul_one]
      _ = (ad D.L ℝ (g *ᵥ x) * g) * g⁻¹ := by rw [mul_assoc]
      _ = g * ad D.L ℝ x * g⁻¹ := by rw [← hc x]
  have hform : ∀ x y, x ⬝ᵥ ((gᵀ * isKillingDistinct D.L ℝ * g) *ᵥ y) = x ⬝ᵥ (isKillingDistinct D.L ℝ *ᵥ y) := by
    intro x y
    rw [← mulIdentity_605, traceIdentity_99, traceIdentity_99, sumBound, sumBound]
    have e : g * ad D.L ℝ x * g⁻¹ * (g * ad D.L ℝ y * g⁻¹) = g * (ad D.L ℝ x * ad D.L ℝ y) * g⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹ g, hinv', one_mul]
    rw [e, Matrix.trace_mul_cycle, hinv', one_mul]
  ext a b
  have := hform (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem mulIdentity_1086 (D : Dt) (g : FlipCondition D.n ℝ) (hg : N.IsUnitCondition D g) (y : MatrixMvPolynomialCondition D.n ℝ) :
    gᵀ * D.summableGtExp (g *ᵥ y) * g = D.summableGtExp y := by
  have hk := mulIdentity_1486 D g hg
  have sumBound : ad D.L ℝ (g *ᵥ y) * g = g * ad D.L ℝ y := (hg.2 y).symm
  have hA2 : ad D.L ℝ (g *ᵥ y) ^ 2 * g = g * ad D.L ℝ y ^ 2 := by
    calc ad D.L ℝ (g *ᵥ y) ^ 2 * g = ad D.L ℝ (g *ᵥ y) * (ad D.L ℝ (g *ᵥ y) * g) := by rw [pow_two, mul_assoc]
      _ = ad D.L ℝ (g *ᵥ y) * (g * ad D.L ℝ y) := by rw [sumBound]
      _ = (ad D.L ℝ (g *ᵥ y) * g) * ad D.L ℝ y := by rw [mul_assoc]
      _ = (g * ad D.L ℝ y) * ad D.L ℝ y := by rw [sumBound]
      _ = g * ad D.L ℝ y ^ 2 := by rw [mul_assoc, pow_two]
  have h2 : (1 + (2 : ℝ) • ad D.L ℝ (g *ᵥ y) ^ 2) * g = g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA2]
  simp only [Dt.summableGtExp, mul_neg, neg_mul, neg_inj, mul_assoc]
  rw [h2]
  simp only [← mul_assoc]
  rw [hk]


theorem powLeMatrix_30 (hG : BallSubmoduleSubmoduleCondition) (D : Dt) (x : MatrixMvPolynomialCondition D.n ℝ) (hx : x ∈ D.X) (hx' : N.polynomialMvPolynomial D D.y₀ *ᵥ x ∈ D.X)
    (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ) (hB : B.rank = j) :
    valuationLtOne (D.summableGtExp D.y₀) B ^ 2 ≤ valuationLtOne (D.summableGtExp x) B * valuationLtOne (D.summableGtExp (N.polynomialMvPolynomial D D.y₀ *ᵥ x)) B ∧
    (valuationLtOne (D.summableGtExp x) B * valuationLtOne (D.summableGtExp (N.polynomialMvPolynomial D D.y₀ *ᵥ x)) B ≤ valuationLtOne (D.summableGtExp D.y₀) B ^ 2 →
      ∃ A : FlipCondition j ℝ, (L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x) * B = B * A) := by
  have hy : D.y₀ ∈ pts D.L := D.mem
  have hxp : x ∈ pts D.L := connectedComponentIn_subset _ _ hx
  have hPtsEqConnectedComponentInSubset : N.polynomialMvPolynomial D D.y₀ *ᵥ x ∈ pts D.L := connectedComponentIn_subset _ _ hx'
  have extInProof_4 : (L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x) * (L.matrixInProof_21 D.L x * L.matrixInProof_21 D.L D.y₀) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (L.matrixInProof_21 D.L x) (L.matrixInProof_21 D.L x), L.matrixEqOne_6 hxp.1, one_mul, L.matrixEqOne_6 hy.1]
  have hinv : (L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x)⁻¹ = L.matrixInProof_21 D.L x * L.matrixInProof_21 D.L D.y₀ := Matrix.inv_eq_right_inv extInProof_4
  have h1 : D.summableGtExp D.y₀ * (L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x) = D.summableGtExp x := by
    have q := GaloisActionOnPoints.PosSemidefTraceSmulTheory.atTopElim (L := D.L) (x := x) (y := D.y₀) hxp
    show L.matrixInProof_17 D.L D.y₀ * (L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x) = L.matrixInProof_17 D.L x
    rw [← q]
    simp only [mul_assoc]
    rw [← mul_assoc (L.matrixInProof_21 D.L D.y₀) (L.matrixInProof_21 D.L D.y₀), L.matrixEqOne_6 hy.1, one_mul, L.matrixEqOne_6 hxp.1, mul_one]
  have htx : L.matrixInProof_21 D.L (L.matrixInProof_21 D.L D.y₀ *ᵥ x) = L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x * L.matrixInProof_21 D.L D.y₀ :=
    L.MvPolynomialIsHomogeneousCondition.matrixInProof_21 (L.matrixInProof_71 hy.1) (L.matrixEqOne_6 hy.1)
  have h2 : D.summableGtExp D.y₀ * (L.matrixInProof_21 D.L x * L.matrixInProof_21 D.L D.y₀) = D.summableGtExp (N.polynomialMvPolynomial D D.y₀ *ᵥ x) := by
    have q := GaloisActionOnPoints.PosSemidefTraceSmulTheory.atTopElim (L := D.L) (x := N.polynomialMvPolynomial D D.y₀ *ᵥ x) (y := D.y₀) hPtsEqConnectedComponentInSubset
    show L.matrixInProof_17 D.L D.y₀ * (L.matrixInProof_21 D.L x * L.matrixInProof_21 D.L D.y₀) = L.matrixInProof_17 D.L (L.matrixInProof_21 D.L D.y₀ *ᵥ x)
    have q' : L.matrixInProof_17 D.L (L.matrixInProof_21 D.L D.y₀ *ᵥ x) * (L.matrixInProof_21 D.L (L.matrixInProof_21 D.L D.y₀ *ᵥ x) * L.matrixInProof_21 D.L D.y₀) =
      L.matrixInProof_17 D.L D.y₀ := q
    rw [← q', htx]
    simp only [mul_assoc]
    rw [← mul_assoc (L.matrixInProof_21 D.L D.y₀) (L.matrixInProof_21 D.L D.y₀), L.matrixEqOne_6 hy.1, one_mul,
      ← mul_assoc (L.matrixInProof_21 D.L x) (L.matrixInProof_21 D.L x), L.matrixEqOne_6 hxp.1, one_mul, L.matrixEqOne_6 hy.1, mul_one]
  have hQ : (D.summableGtExp D.y₀).PosDef := hy.2
  have hAddLeS : (D.summableGtExp D.y₀ * (L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x)).PosDef := by rw [h1]; exact hxp.2
  have g := hG D.n j (D.summableGtExp D.y₀) (L.matrixInProof_21 D.L D.y₀ * L.matrixInProof_21 D.L x) B hQ hAddLeS hB
  rw [hinv, h1, h2] at g
  exact g

end PureShimura.InvariantKernel
