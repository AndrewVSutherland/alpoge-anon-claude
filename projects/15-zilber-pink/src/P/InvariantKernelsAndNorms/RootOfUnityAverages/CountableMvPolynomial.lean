import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef
import P.InvariantKernelsAndNorms.RootOfUnityAverages.RedMap
import P.InvariantKernelsAndNorms.RootOfUnityAverages.ExistsMemPtsSubMembership
import P.SiegelModularVarieties.ThetaCharacteristicMaps.SubMembershipMatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W
open Matrix
open SiegelModularVarieties.N (polynomialIdentity)

def intermediateFieldMatrix (c : ℝ) (n : ℕ) : Prop := 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), SiegelModularVarieties.submoduleInProof_3 c ((SiegelModularVarieties.matrixInProof_33 P.1)ᵀ * Q * SiegelModularVarieties.matrixInProof_33 P.1) χ
open SiegelModularVarieties PureShimura.R in
theorem sumBoundFieldSimp (l2Impl : TendstoFilterCondition) {n : ℕ} {c : ℝ} (hc : 0 < c) (H : ∀ τ ∈ pNeEval n, ∃ γ : submoduleAddSubmonoid n, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)) : intermediateFieldMatrix c n := by
  refine ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := ThetaGaloisAction.sumBound_22 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have idealMvPolynomial_4 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ pNeEval n :=
    ⟨((show (t • Q).IsSymm from idealMvPolynomial_4.1).map _).smul _, im.symm ▸ idealMvPolynomial_4⟩
  obtain ⟨γ, ⟨subIsSymm, pYImpl⟩, r1, r2, addBound, -⟩ := H _ hτ
  have x := (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((arithmeticActionImpl γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := pYImpl.1
  generalize arithmeticActionImpl γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show ThetaGaloisAction.matrixInProof_6 (fromBlocks A B C D) = fromBlocks (matrixInProof_33 A) (matrixInProof_33 B) (matrixInProof_33 C) (matrixInProof_33 D) from fromBlocks_map _ _ _ _ _,
    ofRealIdentity, ofRealIdentity, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at addBound
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have setoidInProof_20 := pYImpl.det_pos.ne'.isUnit
  have s1 : matrixInProof_33 B * (matrixInProof_33 C)ᵀ + -(matrixInProof_33 A * (matrixInProof_33 D)ᵀ) = -1 := by
    have := congrArg ThetaGaloisAction.matrixInProof_6 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : matrixInProof_33 D * (matrixInProof_33 C)ᵀ + -(matrixInProof_33 C * (matrixInProof_33 D)ᵀ) = 0 := by
    have := congrArg ThetaGaloisAction.matrixInProof_6 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : matrixInProof_33 D * (t • Q)⁻¹ * (matrixInProof_33 D)ᵀ + matrixInProof_33 C * (t • Q) * (matrixInProof_33 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (matrixInProof_33 D)ᵀ - x.2.2.2 * (matrixInProof_33 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ matrixInProof_33 C i j ^ 2 := by
      simpa [matrixInProof_33] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => matrixInProof_33 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (matrixInProof_33 C i))
    have a3 : 0 ≤ (matrixInProof_33 D * (t • Q)⁻¹ * (matrixInProof_33 D)ᵀ) i i := (idealMvPolynomial_4.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have a4Impl : (matrixInProof_33 C * (t • Q) * (matrixInProof_33 C)ᵀ) i i = t * (matrixInProof_33 C i ⬝ᵥ Q *ᵥ matrixInProof_33 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have ackBound_2 := congrFun (congrFun S i) i
    have ackBound_3 := addBound (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ setoidInProof_20, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at ackBound_3
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans ackBound_3
    rw [Matrix.add_apply, a4Impl] at ackBound_2
    have ackBound_5 : t * l ≤ Y⁻¹ i i := by nlinarith
    have valuationBoundContainsSpecialLe := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left ackBound_5 (mul_nonneg (sq_nonneg c) (this.le.trans ackBound_5))]
  have z : matrixInProof_33 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have i1Impl : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have i2Impl : matrixInProof_33 D * (matrixInProof_33 A)ᵀ = 1 := (matrixIdentity_141 D Aᵀ).symm.trans (i1Impl ▸ map_one ThetaGaloisAction.matrixInProof_6)
  have y : matrixInProof_33 A * Q * (matrixInProof_33 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (matrixInProof_33 A) setoidInProof_20]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ idealMvPolynomial_4.det_pos.ne'.isUnit, mul_assoc, i2Impl, mul_one]
  have tiImpl := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 i1Impl, i1Impl⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos tiImpl (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos tiImpl, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) tiImpl.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (addBound m) tiImpl.le
theorem castRingHomIdentity (fractionRingAlgebraMap : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (n : ℕ) : intermediateFieldMatrix (1 / polynomialIdentity n) n := sumBoundFieldSimp l2Impl
  (one_div_pos.2 (Nat.cast_pos.2 (by unfold polynomialIdentity; positivity))) fun τ m => ((fractionRingAlgebraMap n).1 τ m).imp fun _ => (fractionRingAlgebraMap n).2 _
open PureShimura PureShimura.InvariantKernel in
theorem submoduleInProof_243 {n : ℕ} {c₀ : ℝ} (h : intermediateFieldMatrix c₀ n) : submoduleInProof_47.AbsNatAbsMaxNoIndexClass (((n + 1) * (c₀⁻¹ + 1)) ^ (2 * n + 1)) n := by
  obtain ⟨hc₀, hW⟩ := h
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have hInvPosIdentity_5 : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have ha1Impl : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have ha2Impl : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have ha3Impl : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (ha2Impl j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have hPowEqSubfield : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ ha1Impl hk
  have hc1 : 1 ≤ c := one_le_pow₀ ha1Impl
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ hInvPosIdentity_5.le hac j).trans (hPowEqSubfield j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (ha2Impl j hj) j).trans (hPowEqSubfield j (by omega))
  have H3Impl : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (ha3Impl j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := hPowEqSubfield _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using hPowEqSubfield 1 (by omega))
  refine ⟨hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, hYIdentity, hPolynomialGtAlgebraMap⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, hWt⟩ := existsMemPtsMonotone Q P0 hYIdentity hPolynomialGtAlgebraMap
  exact ⟨P, χ, hmono, submoduleInProof_424 (inv_nonneg.2 (by linarith)) hci hWt,
    powEqMatrix_8 hc₀ hc1 H1 H2 H3Impl Q hQ P χ hmono hWt⟩
def countableMvPolynomial (n : ℕ) : ℕ := ((n + 1) * (polynomialIdentity n + 1)) ^ (2 * n + 1)
theorem lamBinEntropy (valuationLtOne : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (n : ℕ) : submoduleInProof_47.AbsNatAbsMaxNoIndexClass (countableMvPolynomial n) n := by
  have := submoduleInProof_243 (castRingHomIdentity valuationLtOne l2Impl n)
  rw [one_div, inv_inv] at this
  exact_mod_cast this
end PureShimuraBounds.W
namespace PureShimura.NumberFieldLamCondition
open Matrix Module NumberField PureShimura.L PureShimura.E.TraceCompCommExtIffMulVecTheory
open W (IsStarProjectionCondition TrdegOverCondition_2)
theorem _root_.PureShimuraBounds.W.existsMemPtsSubMembership (n : ℕ) (D : Dt) (X : ℕ) (hn : D.n ≤ n) (s : IsStarProjectionCondition D) (hX : |(isKillingDistinct D.L ℤ).det| ≤ X) :
    PureShimuraBounds.submoduleInProof_47.ElimZeroCondition ((1 + (2 * (n * n) + 2) * (n * n)) * 2) D X := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (prodGt D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (mulIdentity_40 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := detEqMatrix_2 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : TrdegOverCondition_2 D = prodGt D.L ℚ := Set.ext fun _ => mvPolynomialIff_2.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* FlipCondition D.n ℚ), ∀ ω, ω ∈ prodGt D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨prodGt D.L ℚ, f.toField, (prodGt D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ prodGt D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : FlipCondition D.n ℤ →+* FlipCondition D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have existsEqNegOfNatSmul : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have mulLeCast : z (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (isKillingDistinct D.L ℤ).det ≠ 0 := fun q => detNeZero (R := ℚ) D.mem (by rw [← mulLeCast, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((isKillingDistinct D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (isKillingDistinct D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := isIntegralEqTrace ρ (existsEqNegOfNatSmul (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mvPolynomialIff_2.1 (m x), mul_assoc, mvPolynomialIff_2.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mvPolynomialIff_2.1 (m ξ), mul_assoc, ← polynomialEqCastHom (m ξ), ← traceIdentity, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(isKillingDistinct D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (isKillingDistinct D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have natDegreeBound := Int.natAbs_le_of_dvd_ne_zero (discrDvdFinrank _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ existsEqNegOfNatSmul A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at natDegreeBound
  obtain ⟨b, hb⟩ := AdicIndexBounds.expAevalIdentity.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (prodGt D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ prodGt D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (SubgroupZModCondition.isAlgebraicIff '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((isKillingDistinct D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ prodGt D.L ℝ := r ▸ mvPolynomialMemProdGt (m _)
  obtain ⟨P, P', d, u, q, w⟩ := mulEqDiagonal_3 (Q := D.summableGtExp y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * T := mvPolynomialIdentity_4 fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, traceIdentityMulAssocEq c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (mvPolynomialIff_2.1 c y) 2).smul_right (2 : ℝ))
    rw [Dt.summableGtExp, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [InvariantKernel.instValuationSubringMax, InvariantKernel.instValuationSubringMax, q, w, pow_mul]
  refine diagonalLePow u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := existsEmbeddingsRangeEvalEqRootSet ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast subalgebraBound rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) natDegreeBound)
end PureShimura.NumberFieldLamCondition
