import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

open HahnSeries (single)

variable {R : Type} [CommRing R]

private def CoeffCondition_17 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem CoeffCondition_17.mono {N N' : ℕ} {y : R⸨X⸩} (h : CoeffCondition_17 N y) (hN : N ≤ N') :
    CoeffCondition_17 N' y := fun k hk => h k (hN.trans hk)

private theorem CoeffCondition_17.coeffEqZero_2 {N : ℕ} {y : R⸨X⸩} (h : CoeffCondition_17 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem existsCoeffCondition_9 (y : R⸨X⸩) : ∃ N, CoeffCondition_17 N y := by
  refine ⟨(-y.order).toNat + 1, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

private theorem coeffCondition_26 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : CoeffCondition_17 N y) : CoeffCondition_17 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.coeffEqZero_2 m (by omega)).1 _ (by omega)

private theorem coeffCondition_94 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : CoeffCondition_17 N (Φ y)) : CoeffCondition_17 N y := by
  intro k hk
  by_contra hNeInProof
  have hy0 : y ≠ 0 := fun h => hNeInProof (by simp [h])
  have hle := HahnSeries.order_le_of_coeff_ne_zero hNeInProof
  have h1 := (hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
  have h2 := hy.coeffEqZero_2 y.order (by omega)
  rw [h2, eq_comm, Units.mul_right_eq_zero, HahnSeries.coeff_order_eq_zero] at h1
  exact hy0 h1

private theorem countEqG {g : ℕ} {G : Finset ℕ} (hG : CardCondition_8 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem ofPredNotMemInfinite (G : Finset ℕ) : (Set.ofPred (· ∉ G)).Infinite :=
  G.finite_toSet.infinite_compl

private theorem nthNotMemG (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite (ofPredNotMemInfinite G) n

private theorem nthLtMul {g : ℕ} {G : Finset ℕ} (hG : CardCondition_8 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [countEqG hG]; exact a.2)

private theorem nthIff {g : ℕ} (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective (ofPredNotMemInfinite G)).eq_iff.trans Fin.val_inj

private theorem nthEqK {g : ℕ} {G : Finset ℕ} (hG : CardCondition_8 g G) {k : ℕ} (hk : k ∉ G)
    (hk2Impl : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, countEqG hG ▸ Nat.count_strict_mono hk hk2Impl⟩, Nat.nth_count hk⟩

variable {g : ℕ}

private theorem cardCondition_50 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) : CardCondition_8 g C.cardLeDistBound :=
  ⟨hC.card, hC.range⟩

private theorem subsetAdjoinMem (C : MvPolynomialPolynomialConstBallData R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem coeffEqOne_15 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {j : ℕ} (hj : j ∉ C.cardLeDistBound) :
    (C.f j).coeff (-(j : ℤ)) = 1 := by
  simp [hC.mvPolynomialEqCoeff j hj j hj]

private theorem coeffCondition_33 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {j N : ℕ} (hj : j ∉ C.cardLeDistBound)
    (hAddLeN : j < N) (hN : 2 * g ≤ N) : CoeffCondition_17 N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.cardLeDistBound := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.mvPolynomialEqCoeff j hj k hk', hjk]

private theorem yEqZero_11 {C : MvPolynomialPolynomialConstBallData R g} (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.cardLeDistBound, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.cardLeDistBound
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem xEqCoeff {C : MvPolynomialPolynomialConstBallData R g} (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) {x : R⸨X⸩}
    (hx : x ∈ C.ring) (hxl : CoeffCondition_17 (2 * g) x) :
    x = ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.cardLeDistBound) a : ℤ)) • C.f (Nat.nth (· ∉ C.cardLeDistBound) a) := by
  rw [← sub_eq_zero]
  refine yEqZero_11 hB hC (sub_mem hx (sum_mem fun a _ =>
    GenusImpl.aMembership_4 _ _ (subsetAdjoinMem C _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hk2Impl : k < 2 * g
  · obtain ⟨b, rfl⟩ := nthEqK (cardCondition_50 hC) hk hk2Impl
    rw [Finset.sum_eq_single b, coeffEqOne_15 hC (nthNotMemG _ _), mul_one, sub_self]
    · intro a _ hab
      rw [hC.mvPolynomialEqCoeff _ (nthNotMemG _ _) _ (nthNotMemG _ _), ite_eq_right, mul_zero]
      exact fun h => hab ((nthIff _).1 h).symm
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [not_lt] at hk2Impl
    rw [hxl k hk2Impl, Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [coeffCondition_33 hC (nthNotMemG _ _) (nthLtMul (cardCondition_50 hC) a) le_rfl k hk2Impl, mul_zero]

section PhaseMapZeroEvenPhaseData

variable {C : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {S : Finset ℕ}

private def matrixInProof_541 (C : MvPolynomialPolynomialConstBallData R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem matrixNthEqMatrix : C.matrixNth Φ S = (matrixInProof_541 C Φ S).det := rfl

private theorem coeffIdentity_325 (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) {x : R⸨X⸩} (hx : x ∈ C.ring)
    (hxl : CoeffCondition_17 (2 * g) x) (b : Fin g) :
    (Φ x).coeff (-(Nat.nth (· ∉ S) b : ℤ)) =
      ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.cardLeDistBound) a : ℤ)) * matrixInProof_541 C Φ S a b := by
  conv_lhs => rw [xEqCoeff hB hC hx hxl]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [GenusImpl.mapMulAlgEquivEq, HahnSeries.coeff_smul, smul_eq_mul, matrixInProof_541, Matrix.of_apply]

private theorem algebraMapIffProdGt {y : R⸨X⸩} :
    y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) ↔ ∃ x ∈ C.ring, Φ x = y := by
  simp [Subalgebra.mem_map]

private theorem yEqZero_32 (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 μ Φ)
    (hS : CardCondition_8 g S) (hdetImpl : IsUnit (matrixInProof_541 C Φ S).det) {y : R⸨X⸩}
    (hy : y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) (h : ∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := algebraMapIffProdGt.1 hy
  have uniformPoints_2 : CoeffCondition_17 (2 * g) (Φ x) := fun k hk =>
    h k fun hkS => by have := (hS.2 k hkS).2; omega
  have hxl := coeffCondition_94 hΦ uniformPoints_2
  set c : Fin g → R := fun a => x.coeff (-(Nat.nth (· ∉ C.cardLeDistBound) a : ℤ)) with hc
  have hcM : Matrix.vecMul c (matrixInProof_541 C Φ S) = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hc]
    rw [← coeffIdentity_325 hB hC hx hxl b]
    exact h _ (nthNotMemG _ _)
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (matrixInProof_541 C Φ S)⁻¹) hcM
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetImpl] using this
  have hca : ∀ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.cardLeDistBound) a : ℤ)) = 0 := fun a => congrFun hc0 a
  rw [xEqCoeff hB hC hx hxl]
  simp [hca]

private theorem coeffIdentity_220 (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 μ Φ)
    (hS : CardCondition_8 g S) (hdetImpl : IsUnit (matrixInProof_541 C Φ S).det) (z : R⸨X⸩) :
    ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) := by
  suffices key : ∀ d : ℕ, ∀ z : R⸨X⸩, CoeffCondition_17 (2 * g + d) z →
      ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) by
    obtain ⟨N, hN⟩ := existsCoeffCondition_9 z
    exact key N z (hN.mono (by omega))
  intro d
  induction d with
  | zero =>
    intro z hz
    set M := matrixInProof_541 C Φ S
    set c : Fin g → R := Matrix.vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ with hc
    refine ⟨∑ a, c a • Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a)), sum_mem fun a _ =>
      GenusImpl.aMembership_4 _ _ (algebraMapIffProdGt.2 ⟨_, subsetAdjoinMem C _, rfl⟩), fun k hk => ?_⟩
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hk2Impl : k < 2 * g
    · obtain ⟨b, rfl⟩ := nthEqK hS hk hk2Impl
      have := congrFun (Matrix.vecMul_vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ M) b
      rw [Matrix.nonsing_inv_mul _ hdetImpl, Matrix.vecMul_one] at this
      rw [← this, ← hc]
      rfl
    · rw [not_lt] at hk2Impl
      rw [hz k (by omega), Finset.sum_eq_zero]
      intro a _
      rw [coeffCondition_26 hΦ (coeffCondition_33 hC (nthNotMemG _ _) (nthLtMul (cardCondition_50 hC) a) le_rfl) k hk2Impl,
        mul_zero]
  | succ d ih =>
    intro z hz
    set j := 2 * g + d with hJInvEqPow
    have hj : j ∉ C.cardLeDistBound := fun h => by have := (hC.range j h).2; omega
    have hFEqMvPolynomial := coeffCondition_33 hC hj (Nat.lt_succ_self j) (by omega)
    have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = ((μ ^ (-(j : ℤ)) : Rˣ) : R) := by
      rw [(hΦ (-(j : ℤ)) (C.f j) fun m hm => hFEqMvPolynomial.coeffEqZero_2 m (by push_cast; omega)).2,
        coeffEqOne_15 hC hj, mul_one]
    set u := (z.coeff (-(j : ℤ)) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f j) with hu
    have hw : CoeffCondition_17 (2 * g + d) (z - u) := by
      intro k hk
      rw [HahnSeries.coeff_sub, hu, HahnSeries.coeff_smul, smul_eq_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, mul_one, sub_self]
      · rw [hz k (by omega), coeffCondition_26 hΦ hFEqMvPolynomial k (by omega), mul_zero, sub_zero]
    obtain ⟨y, hy, hyz⟩ := ih (z - u) hw
    refine ⟨y + u, add_mem hy (GenusImpl.aMembership_4 _ _
      (algebraMapIffProdGt.2 ⟨_, subsetAdjoinMem C _, rfl⟩)), fun k hk => ?_⟩
    rw [HahnSeries.coeff_add, hyz k hk, HahnSeries.coeff_sub, sub_add_cancel]

private theorem isAdmissibleEqSubsemiringDep (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 μ Φ)
    (hS : CardCondition_8 g S) (hdetImpl : IsUnit (matrixInProof_541 C Φ S).det) :
    ∃ C' : MvPolynomialPolynomialConstBallData R g, C'.IsAdmissibleImpl ∧ C'.cardLeDistBound = S ∧ C.subsemiringDep C' μ Φ := by
  set B := C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) with hBdefImpl
  have hex := coeffIdentity_220 hC hΦ hS hdetImpl
  have hzeroImpl : ∀ y ∈ B, (∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) → y = 0 :=
    fun y hy h => yEqZero_32 hB hC hΦ hS hdetImpl hy h
  set f' : ℕ → R⸨X⸩ := fun l => if l ∈ S then 0 else Classical.choose (hex (single (-(l : ℤ)) 1))
    with hf'
  have hmem : ∀ l, f' l ∈ B := by
    intro l
    simp only [hf']
    split_ifs
    · exact zero_mem _
    · exact (Classical.choose_spec (hex (single (-(l : ℤ)) 1))).1
  have hS0 : ∀ l ∈ S, f' l = 0 := fun l hl => by simp [hf', hl]
  have hcoeff : ∀ l ∉ S, ∀ k ∉ S, (f' l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
    intro l hl k hk
    simp only [hf', ite_eq_right hl]
    rw [(Classical.choose_spec (hex (single (-(l : ℤ)) 1))).2 k hk, HahnSeries.coeff_single]
    by_cases existsDenCast : k = l
    · subst existsDenCast; simp
    · rw [ite_eq_right existsDenCast, ite_eq_right (by omega)]
  have hHfDim : ∀ y ∈ B, ∀ N, CoeffCondition_17 N y →
      y = ∑ k ∈ Finset.range N, y.coeff (-(k : ℤ)) • f' k := by
    intro y hy N hN
    rw [← sub_eq_zero]
    refine hzeroImpl _ (sub_mem hy (sum_mem fun k _ => GenusImpl.aMembership_4 _ _ (hmem k)))
      fun k hk => ?_
    have htermImpl : ∀ l : ℕ, y.coeff (-(l : ℤ)) * (f' l).coeff (-(k : ℤ)) =
        if k = l then y.coeff (-(k : ℤ)) else 0 := by
      intro l
      by_cases hl : l ∈ S
      · rw [hS0 l hl, HahnSeries.coeff_zero, mul_zero, ite_eq_right]
        rintro rfl
        exact hk hl
      · rw [hcoeff l hl k hk]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul, htermImpl, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · exact sub_self _
    · rw [hN k (by omega), sub_zero]
  have hring : B = Algebra.adjoin R (Set.range f') := by
    refine le_antisymm (fun y hy => ?_) (Algebra.adjoin_le (Set.range_subset_iff.2 hmem))
    obtain ⟨N, hN⟩ := existsCoeffCondition_9 y
    rw [hHfDim y hy N hN]
    exact sum_mem fun k _ => GenusImpl.aMembership_4 _ _ (Algebra.subset_adjoin (Set.mem_range_self k))
  have h0 : (0 : ℕ) ∉ S := fun h => by have := (hS.2 0 h).1; omega
  refine ⟨⟨S, f'⟩, ⟨hS.1, hS.2, ?_, hS0, hcoeff, fun i j => ?_⟩, rfl, hΦ, hring⟩
  · rw [← sub_eq_zero]
    refine hzeroImpl _ (sub_mem (hmem 0) (one_mem _)) fun k hk => ?_
    rw [HahnSeries.coeff_sub, hcoeff 0 h0 k hk, HahnSeries.coeff_one]
    by_cases hk0Impl : k = 0
    · subst hk0Impl; simp
    · rw [ite_eq_right hk0Impl, ite_eq_right (by omega), sub_zero]
  · obtain ⟨N, hN⟩ := existsCoeffCondition_9 (f' i * f' j)
    rw [hHfDim _ (mul_mem (hmem i) (hmem j)) N hN]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))

private theorem isUnitMatrix_16 (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 μ Φ)
    (hS : CardCondition_8 g S) {C' : MvPolynomialPolynomialConstBallData R g} (hC' : C'.IsAdmissibleImpl) (hOrderDistinct : C'.cardLeDistBound = S)
    (hiso : C.subsemiringDep C' μ Φ) : IsUnit (matrixInProof_541 C Φ S).det := by
  have hex : ∀ b : Fin g, ∃ x ∈ C.ring, Φ x = C'.f (Nat.nth (· ∉ S) b) := fun b =>
    algebraMapIffProdGt.1 (hiso.2 ▸ subsetAdjoinMem C' _)
  choose x hx hGInProof_5 using hex
  have hnot : ∀ b : Fin g, Nat.nth (· ∉ S) b ∉ C'.cardLeDistBound := fun b => hOrderDistinct ▸ nthNotMemG S b
  have hxl : ∀ b, CoeffCondition_17 (2 * g) (x b) := fun b => coeffCondition_94 hΦ
    (hGInProof_5 b ▸ coeffCondition_33 hC' (hnot b) (nthLtMul hS b) le_rfl)
  refine Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun b a => (x b).coeff (-(Nat.nth (· ∉ C.cardLeDistBound) a : ℤ))) ?_
  ext b b'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← coeffIdentity_325 hB hC (hx b) (hxl b) b', hGInProof_5 b, hC'.mvPolynomialEqCoeff _ (hnot b) _ (hnot b'),
    Matrix.one_apply]
  by_cases hbbImpl : b = b'
  · subst hbbImpl
    simp
  · have hNeInProof : Nat.nth (· ∉ S) b' ≠ Nat.nth (· ∉ S) b := fun h => hbbImpl ((nthIff S).1 h).symm
    simp [hbbImpl, hNeInProof]

end PhaseMapZeroEvenPhaseData

theorem hCInProof_3 : LocalCondition := by
  intro _ hB R _ g C μ Φ S hC hΦ hS
  rw [matrixNthEqMatrix]
  exact ⟨isAdmissibleEqSubsemiringDep hB hC hΦ hS, fun ⟨C', hC', hOrderDistinct, hiso⟩ =>
    isUnitMatrix_16 hB hC hΦ hS hC' hOrderDistinct hiso⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
