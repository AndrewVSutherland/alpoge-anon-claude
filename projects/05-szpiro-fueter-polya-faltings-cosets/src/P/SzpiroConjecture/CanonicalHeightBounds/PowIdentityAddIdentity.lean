module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

@[expose] public section

namespace Corollaries

open Real Filter Topology WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G]

private noncomputable def corollariesInProof_341 (h : G → ℝ) (P : G) (m : ℕ) : ℝ :=
  h ((2 ^ m) • P) / 4 ^ m

private noncomputable def limUnderAtTop_7 (h : G → ℝ) (P : G) : ℝ :=
  limUnder atTop (corollariesInProof_341 h P)

private lemma powIdentity_323 (h : G → ℝ) (P : G) (m : ℕ) :
    corollariesInProof_341 h P m = h ((2 ^ m) • P) * (1 / 4) ^ m := by
  rw [corollariesInProof_341, one_div_pow, mul_one_div]

private lemma keySubSelf (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G) :
    |h (2 • P) - 4 * h P| ≤ C := by
  have key := hC P P
  rw [sub_self, h0, ← two_smul ℕ P] at key
  have e : h (2 • P) - 4 * h P = h (2 • P) + 0 - 2 * (h P + h P) := by ring
  rwa [e]

private lemma distLePow_53 (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G)
    (m : ℕ) : dist (corollariesInProof_341 h P m) (corollariesInProof_341 h P (m + 1)) ≤ C / 4 * (1 / 4) ^ m := by
  have key := keySubSelf h C hC h0 ((2 ^ m) • P)
  rw [← mul_smul, ← pow_succ'] at key
  rw [dist_comm, Real.dist_eq, powIdentity_323, powIdentity_323]
  have e : h ((2 ^ (m + 1)) • P) * (1 / 4) ^ (m + 1) - h ((2 ^ m) • P) * (1 / 4) ^ m
      = (h ((2 ^ (m + 1)) • P) - 4 * h ((2 ^ m) • P)) * ((1 / 4) ^ m / 4) := by
    rw [pow_succ]; ring
  rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 4) ^ m / 4 by positivity)]
  calc |h ((2 ^ (m + 1)) • P) - 4 * h ((2 ^ m) • P)| * ((1 / 4) ^ m / 4)
      ≤ C * ((1 / 4) ^ m / 4) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = C / 4 * (1 / 4) ^ m := by ring

private lemma tendstoAtTop_15 (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G) :
    Tendsto (corollariesInProof_341 h P) atTop (𝓝 (limUnderAtTop_7 h P)) := by
  have hc : CauchySeq (corollariesInProof_341 h P) :=
    cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) (distLePow_53 h C hC h0 P)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

private lemma keyDistLeOfLeGeometricOfTendsto (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G) :
    |limUnderAtTop_7 h P - h P| ≤ C / 3 := by
  have key := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C / 4) (by norm_num)
    (distLePow_53 h C hC h0 P) (tendstoAtTop_15 h C hC h0 P)
  have e0 : corollariesInProof_341 h P 0 = h P := by simp [corollariesInProof_341]
  have e1 : C / 4 / (1 - 1 / 4) = C / 3 := by ring
  rwa [e0, e1, Real.dist_eq, abs_sub_comm] at key

private lemma addIdentity_527 (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P Q : G) :
    limUnderAtTop_7 h (P + Q) + limUnderAtTop_7 h (P - Q) = 2 * limUnderAtTop_7 h P + 2 * limUnderAtTop_7 h Q := by
  have T := fun R ↦ tendstoAtTop_15 h C hC h0 R
  have hs := ((T (P + Q)).add (T (P - Q))).sub (((T P).add (T Q)).const_mul 2)
  have hz : Tendsto (fun m : ℕ ↦ (h ((2 ^ m) • P + (2 ^ m) • Q) + h ((2 ^ m) • P - (2 ^ m) • Q)
      - 2 * (h ((2 ^ m) • P) + h ((2 ^ m) • Q))) * (1 / 4) ^ m) atTop (𝓝 0) := by
    have hg : Tendsto (fun m : ℕ ↦ C * (1 / 4 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).const_mul C
    refine squeeze_zero_norm (fun m ↦ ?_) hg
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 4) ^ m by positivity)]
    exact mul_le_mul_of_nonneg_right (hC _ _) (by positivity)
  have e : (fun m : ℕ ↦ corollariesInProof_341 h (P + Q) m + corollariesInProof_341 h (P - Q) m
      - 2 * (corollariesInProof_341 h P m + corollariesInProof_341 h Q m)) = (fun m : ℕ ↦
      (h ((2 ^ m) • P + (2 ^ m) • Q) + h ((2 ^ m) • P - (2 ^ m) • Q)
      - 2 * (h ((2 ^ m) • P) + h ((2 ^ m) • Q))) * (1 / 4) ^ m) := by
    funext m
    simp only [powIdentity_323, smul_add, smul_sub]
    ring
  have hs' : Tendsto (fun m : ℕ ↦ corollariesInProof_341 h (P + Q) m + corollariesInProof_341 h (P - Q) m
      - 2 * (corollariesInProof_341 h P m + corollariesInProof_341 h Q m)) atTop
      (𝓝 (limUnderAtTop_7 h (P + Q) + limUnderAtTop_7 h (P - Q) - 2 * (limUnderAtTop_7 h P + limUnderAtTop_7 h Q))) :=
    hs
  rw [e] at hs'
  have := tendsto_nhds_unique hs' hz
  linarith

variable (H : G → ℝ)

private lemma valueEqZero_639
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) : H 0 = 0 := by
  have key := hH 0 0
  rw [add_zero, sub_zero] at key
  linarith

private lemma keyZeroAddEq
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (P : G) : H (-P) = H P := by
  have key := hH 0 P
  rw [zero_add, zero_sub, valueEqZero_639 H hH] at key
  linarith

private lemma powIdentity_212
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (P : G) (n : ℕ) :
    H (n • P) = (n : ℝ) ^ 2 * H P ∧ H ((n + 1) • P) = ((n : ℝ) + 1) ^ 2 * H P := by
  induction n with
  | zero => simp [valueEqZero_639 H hH]
  | succ k ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    have key := hH ((k + 1) • P) P
    have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
    have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
    rw [e1, e2, ih.1, ih.2] at key
    push_cast
    linear_combination key

private lemma powIdentity_388
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (P : G) (n : ℤ) :
    H (n • P) = (n : ℝ) ^ 2 * H P := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul]
    push_cast
    exact (powIdentity_212 H hH P k).1
  · rw [neg_smul, natCast_zsmul, keyZeroAddEq H hH, (powIdentity_212 H hH P k).1]
    push_cast
    ring

private lemma isOfFinAddOrderIff (h : G → ℝ) (D : ℝ)
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (aevalInProof_80 : ∀ P, |H P - h P| ≤ D)
    (hfin : ∀ B, {P | h P ≤ B}.Finite) (P : G) : H P = 0 ↔ IsOfFinAddOrder P := by
  constructor
  · intro hP
    have hmem : ∀ n : ℕ, n • P ∈ {Q | h Q ≤ D} := fun n ↦ by
      have h1 := (powIdentity_212 H hH P n).1
      rw [hP, mul_zero] at h1
      have h2 := aevalInProof_80 (n • P)
      rw [h1, zero_sub, abs_neg] at h2
      exact (le_abs_self _).trans h2
    obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem (hfin D)
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    rw [sub_nsmul _ hab.le, ← he]
    abel
  · intro hP
    obtain ⟨n, hn, hnPImpl⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hP
    have h1 := (powIdentity_212 H hH P n).1
    rw [hnPImpl, valueEqZero_639 H hH] at h1
    have hn' : (n : ℝ) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.1 h1.symm).resolve_left hn'

end Abstract

private lemma weierstrassCurveIsElliptic (A B : ℤ) (hd : negCubicDiscr A B ≠ 0) :
    (shortWeierstrass A B).IsElliptic := by
  have e : (shortWeierstrass A B).Δ = -16 * (negCubicDiscr A B : ℚ) := by
    simp only [shortWeierstrass, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    push_cast
    ring
  refine ⟨?_⟩
  rw [e, isUnit_iff_ne_zero]
  have : (negCubicDiscr A B : ℚ) ≠ 0 := by exact_mod_cast hd
  exact mul_ne_zero (by norm_num) this

private lemma naiveHeightEqZero (A B : ℤ) : (0 : ShortWeierstrassPoint A B).naiveHeight = 0 := by
  simp [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]

private lemma naiveHeightLeC (A B : ℤ) (hd : negCubicDiscr A B ≠ 0) :
    ∃ C, ∀ P Q : ShortWeierstrassPoint A B, |(P + Q).naiveHeight + (P - Q).naiveHeight
      - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  have := weierstrassCurveIsElliptic A B hd
  exact Affine.approx_parallelogram_law _

theorem powIdentityAddIdentity : CorollariesCondition_24 := by
  refine ⟨fun A B hd P ↦ ?_, fun A B hd P n ↦ ?_, fun A B hd P Q ↦ ?_, fun A B hd P ↦ ?_⟩ <;>
    obtain ⟨C, hC⟩ := naiveHeightLeC A B hd
  · exact tendstoAtTop_15 _ C hC (naiveHeightEqZero A B) P
  · exact powIdentity_388 _ (addIdentity_527 _ C hC (naiveHeightEqZero A B)) P n
  · exact addIdentity_527 _ C hC (naiveHeightEqZero A B) P Q
  · exact isOfFinAddOrderIff _ _ (C / 3)
      (addIdentity_527 _ C hC (naiveHeightEqZero A B))
      (keyDistLeOfLeGeometricOfTendsto _ C hC (naiveHeightEqZero A B))
      (Affine.finite_naiveHeight_le _) P

end Corollaries
