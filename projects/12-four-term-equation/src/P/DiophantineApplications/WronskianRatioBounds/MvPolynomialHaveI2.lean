import P.DiophantineApplications.WronskianRatioBounds.MaxIdentity
import P.DiophantineApplications.WronskianRatioBounds.NormedFieldDerivationCondition
import P.DiophantineApplications.WronskianRatioBounds.IsEquivEdge

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powEqMul_95 (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem maxIdentity_170 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hmjImpl : v (b j) = max (v (b 2)) (v (b 3))) :
    univSup_11 D v b = FourTermEighthPowers.inlIdentityInr D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have hvImpl : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (le_max_left _ _))
  have hm2Impl : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 2)) (le_max_left _ _))
  have hN := maxIdentity_26 v b
  have inlInr : maxCoordinateValuation v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have hminImpl : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [FourTermEighthPowers.inlIdentityInr, univSupIdentity_5, smallerPairValuationRatio, powEqMul_95 _ _ _ hminImpl inlInr, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 hm2Impl)]

theorem mvPolynomialEqOne_26 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) {mvPolynomialInProof : K} {L : Γ} (hL : FourTermEighthPowers.inlIdentityInr D v b = L)
    (hk : v (algebraMap K F mvPolynomialInProof) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hmjImpl : v (b j) = max (v (b 2)) (v (b 3))) :
    v (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) = 1 := by
  have hvImpl : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := maxIdentity_170 D v δ s side hR hi hj hmi hmjImpl
  have htop := (maxIdentity_50 D v δ s side hR).1 i j hi hj hmi hmjImpl
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (le_max_left _ _))
  have hm2Impl : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 2)) (le_max_left _ _))
  have hE0 : univSup_11 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.atTopAlgebraMap 0 1 (by decide)))) (univSupBound D v b 0 1))
  have hSumNonnegIdentity_8 : FourTermEighthPowers.inlIdentityInr D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact hE0 hE
  rw [algebraMapMvPolynomial_3, map_div₀, map_mul, map_mul, valuationMapNegEq D v b j i, htop, hE, hmi, hmjImpl, hk, ← hL,
    mul_comm (FourTermEighthPowers.inlIdentityInr D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 hm2Impl) hSumNonnegIdentity_8)


theorem mvPolynomialLtOne_8 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) {mvPolynomialInProof : K} {L : Γ} (hL : FourTermEighthPowers.inlIdentityInr D v b = L)
    (hk : v (algebraMap K F mvPolynomialInProof) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hmjImpl : v (b j) = max (v (b 2)) (v (b 3)))
    (sideInProof_7 : v (b i') = max (v (b 0)) (v (b 1))) (sideInProof_8 : v (b j') = max (v (b 2)) (v (b 3))) :
    v (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMapMvPolynomial_3 D b mvPolynomialInProof i' j') < 1 := by
  have hvImpl : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := maxIdentity_170 D v δ s side hR hi hj hmi hmjImpl
  rw [hL] at hE
  obtain ⟨-, z1Impl, z2Impl⟩ := maxIdentity_50 D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (le_max_left _ _))
  have hm2Impl : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 2)) (le_max_left _ _))
  have hE0 : univSup_11 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.atTopAlgebraMap 0 1 (by decide)))) (univSupBound D v b 0 1))
  have hL0Impl : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact hE0 hE
  have hk0Impl : algebraMap K F mvPolynomialInProof ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact hL0Impl hk.symm
  have e : algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMapMvPolynomial_3 D b mvPolynomialInProof i' j' =
      coordinateWronskian D b i' i / (b i * b i' * algebraMap K F mvPolynomialInProof) - coordinateWronskian D b j' j / (b j * b j' * algebraMap K F mvPolynomialInProof) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [algebraMapMvPolynomial_3, coordinateWronskian]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [coordinateWronskian]
    have hp : v (coordinateWronskian D b i' i) = v (coordinateWronskian D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact valuationMapNegEq D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, sideInProof_7, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) hL0Impl))).2
    apply bLtC (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (coordinateWronskian D b 0 1) < max (v (b 0)) (v (b 1)) * univSup_11 D v b := z1Impl
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases hjj : j' = j
    · rw [hjj]; simp [coordinateWronskian]
    have hp : v (coordinateWronskian D b j' j) = v (coordinateWronskian D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl hjj
      · exact valuationMapNegEq D v b 3 2
      · rfl
      · exact absurd rfl hjj
    rw [map_div₀, map_mul, map_mul, hp, hmjImpl, sideInProof_8, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm2Impl hm2Impl) hL0Impl))).2
    apply bLtC (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (coordinateWronskian D b 2 3) < max (v (b 2)) (v (b 3)) * univSup_11 D v b := z2Impl
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem algebraMapIdentity_442 (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have n2Impl : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [multiplicativeIff n1 n2Impl]; exact Or.inr ⟨S.size d _, by rw [S.hPrimrecSuccEqZero, S.const d c]⟩
  · rw [multiplicativeIff n2Impl n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.hPrimrecSuccEqZero, S.const d c]⟩

theorem leMaxLeftLeMaxRightLe_2 (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.finsuppStrictBound (b k) ≤ S.finsuppStrictBound (b i) := by
  apply lamLeB S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem mvPolynomialHaveI_3 : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_2 := by
  intro K F _ _ _ _ _ _ D S b X L mvPolynomialInProof s hN _ hF hSt hk
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, finiteDimensionalInProof_43⟩ := hF
  obtain ⟨hL0Impl, hDifferentiableOnStrictBound, -⟩ := hSt
  have factorialInProof_2 : ∀ d, S.w d (algebraMap K F mvPolynomialInProof) = L := fun d => by rw [algebraMapIdentity_442, hk]
  obtain ⟨⟨s0, hR0Impl, -⟩, -⟩ := hF0
  have hInsertNotMem : ∀ d, ∃ sd, FourTermEighthPowers.ToMultisetCondition D (S.w d) (S.δ d) (FourTermEighthPowers.resultantIffRoots sd b) := fun d => by
    obtain ⟨⟨sd, hInsertNotMem, -⟩, -⟩ := finiteDimensionalInProof_43 d
    exact ⟨sd, hInsertNotMem⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, hmjImpl⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, hmjImpl⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.finsuppStrictBound (b i) = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ∧ S.finsuppStrictBound (b j) = max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) := by
    intro d i j hi hj hmi hmjImpl
    constructor
    · have a0 : S.finsuppStrictBound (b 0) ≤ S.finsuppStrictBound (b i) := lamLeB S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.finsuppStrictBound (b 1) ≤ S.finsuppStrictBound (b i) := lamLeB S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.finsuppStrictBound (b 2) ≤ S.finsuppStrictBound (b j) := lamLeB S d (by rw [hmjImpl]; exact le_max_left _ _)
      have a3 : S.finsuppStrictBound (b 3) ≤ S.finsuppStrictBound (b j) := lamLeB S d (by rw [hmjImpl]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, j0Impl, hi0Impl, hj0, hCoeffNeMemSupportIff, hExpBound_24⟩ := ex S.finsuppStrictBound
  have g0Impl : S.finsuppStrictBound (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) = 1 := mvPolynomialEqOne_26 D S.finsuppStrictBound S.δ0 s s0 hR0Impl hL0Impl hk hi0Impl hj0 hCoeffNeMemSupportIff hExpBound_24
  have valuationLtOne : ∀ d, S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, hmjImpl⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := hInsertNotMem d
    obtain ⟨u1, primrecGtUnpair⟩ := up d i j hi hj hmi hmjImpl
    have h1 : S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) = 1 := mvPolynomialEqOne_26 D (S.w d) (S.δ d) s sd hR (hDifferentiableOnStrictBound d) (factorialInProof_2 d) hi hj hmi hmjImpl
    have h2 : S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) < 1 :=
      oneStrictBound_2 S d (mvPolynomialLtOne_8 D S.finsuppStrictBound S.δ0 s s0 hR0Impl hL0Impl hk hi0Impl hj0 hi hj hCoeffNeMemSupportIff hExpBound_24 u1 primrecGtUnpair)
    calc S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) = S.w d ((algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) + algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMapMvPolynomial_3 D b mvPolynomialInProof i j)) (S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ valuationLtOne
  have hc1 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound (by rw [g0Impl]; exact hc), g0Impl]
  have hcnImpl : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have spanIdentity_13 : MaxMvPolynomialCondition D b mvPolynomialInProof c S.finsuppStrictBound := by
    intro i j hi hj hmi hmjImpl
    have h2 := mvPolynomialLtOne_8 D S.finsuppStrictBound S.δ0 s s0 hR0Impl hL0Impl hk hi hj hi0Impl hj0 hmi hmjImpl hCoeffNeMemSupportIff hExpBound_24
    calc S.finsuppStrictBound (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMap K F c)
        = S.finsuppStrictBound ((algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) + (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.finsuppStrictBound.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, hcnImpl, spanIdentity_13, fun d i j hi hj hmi hmjImpl => ?_⟩
  obtain ⟨u1, primrecGtUnpair⟩ := up d i j hi hj hmi hmjImpl
  exact oneStrictBound_2 S d (spanIdentity_13 i j hi hj u1 primrecGtUnpair)

end Arithmetic.TwoAdicEighthPowers
