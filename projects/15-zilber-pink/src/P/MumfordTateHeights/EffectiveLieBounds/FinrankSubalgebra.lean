import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcCardFactorial2
import P.MumfordTateHeights.EffectiveLieBounds.TupleSort
import P.MumfordTateHeights.EffectiveLieBounds.PolyToR
import P.MumfordTateHeights.EffectiveLieBounds.RedExistsPoly
import P.MumfordTateHeights.EffectiveLieBounds.ContinuousLinearMapProj
import P.MumfordTateHeights.EffectiveLieBounds.BinaryPolynomialCardFactorial
set_option autoImplicit false
noncomputable section
section
set_option linter.deprecated false
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem elimCard_7 : EffectiveLieBounds.ContainsSpecialLinearCardCondition_31 := by
  intro κ _ R₀ hR hκ
  classical
  obtain ⟨e, eRImpl, he⟩ := ((MonoPowLePowRightCondition.cardFactorial κ).add (MonoPowLePowRightCondition.cardFactorial (Option κ))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨e, eRImpl, fun ι N A b h => ?_⟩
  have h0 : (cardFactorial κ N : ℤ) + cardFactorial (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := bindEqAdd A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := bindEqAdd (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [ofRealEqOne, dotProduct, hx]) none
      simp [ofRealEqOne, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring
end OptimalSubvarieties.PolynomialBounds
end
section
set_option linter.deprecated false
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
variable {g r : ℕ}
theorem powGt_93 {c e : ℕ} {f : ℕ → ℕ} (h : MonoPowLePowRightCondition e f) (k : c + 2 ≤ e) (n : ℕ) : MonoPowLePowRightCondition (3 ^ n * e) fun N => (F c)^[n] (f N) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have := Nat.le_mul_of_pos_left e (show 0 < 3 ^ n by positivity)
    exact ((MonoPowLePowRightCondition.const (c + 2)).mul (ih.mul ih)).mono (by rw [pow_succ', mul_assoc]; omega)
theorem cardSubring : ContainsSpecialLinearSubring_2 := fun g R₀ hR hg => by
  have c1 : Fintype.card (idealMvPowerSeries_2 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, MonoPowLePowRightCondition ((3 ^ 9) ^ S.card * (g + g + 2)) f ∧ ∀ (X : ℕ) (ε : matrixSymplecticGroup g ℚ), subringInProof_5 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, subringInProof_5 (f X) α ∧ subringInProof_5 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * evalEqZero_2 ℚ (fun _ : Fin 1 => j) = t • evalEqZero_2 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, MonoPowLePowRightCondition.idImpl.mono (by simp), fun X ε a b c => ⟨1, one_mem _, ε, subringInProof_289 (PolynomialBounds.matrixInProof_270.mono a.aIdentity) a.aIdentity, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by
        rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
        exact powGt_93 hf (Nat.le_mul_of_pos_left _ (by positivity)) 9, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, h6Impl, h7⟩ := ih X ε a b c
      obtain ⟨β, β', k1Impl, k2Impl, k3, k4, ⟨t, mvPolynomialInProof, k5⟩, k6⟩ : ∃ β β' : matrixSymplecticGroup g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ subringInProof_5 ((F (g + g))^[7] (f X)) β ∧ subringInProof_5 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * evalEqZero_2 ℚ (fun _ : Fin 1 => i) = t • evalEqZero_2 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * evalEqZero_2 ℚ (fun _ : Fin 1 => j) = evalEqZero_2 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', k1Impl, k2Impl, k3, k4, k5, k6⟩ := rangeMembership_12 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((subringInProof_289 (PolynomialBounds.matrixInProof_270.mono h3.aIdentity) h3.aIdentity).intermediateFieldGt (g + g) h3)
          refine ⟨β, β', k1Impl, k2Impl, k3, k4, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 k2Impl, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at k5
            rw [k5, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact k6 j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', k1Impl, k2Impl, k3, k4, k5, k6⟩ := rangeMembership_12 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', k1Impl, k2Impl, k3, k4, ⟨1, .inr rfl, by rw [k5, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; k6 j t (fun e => hi (e ▸ hj)) ht⟩
      have hSubringIdentity_25 : ∀ A : matrixSymplecticGroup g ℚ, subringInProof_5 (f X) A → subringInProof_5 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have frameInProof_6 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose k1Impl
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have frameInProof_7 : ∀ M : matrixSymplecticGroup g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, k2Impl, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [k1Impl, mul_assoc, k2Impl, mul_one])) h1, β * η * β',
        (k3.mul c1 (hSubringIdentity_25 _ h2)).up _, (k3.mul c1 (hSubringIdentity_25 _ h3)).mul c1 (k4.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, frameInProof_7]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, k1Impl, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, frameInProof_6]
        simp only [mul_assoc]
      · simp only [mul_assoc, frameInProof_7, h6Impl]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, mvPolynomialInProof, k5⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, k6 j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← k6 j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 k2Impl, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  rw [Finset.card_univ] at hf
  obtain ⟨c, matrixInProof_11, hc⟩ := ((MonoPowLePowRightCondition.const (g + g + 2)).mul (hf.mul hf)).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  replace hc : ∀ N, F (g + g) (f N) ≤ (N + 2) ^ c := hc
  refine ⟨c, matrixInProof_11, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, h6Impl, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((mulEqSubmatrix_3 _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [evalEqZero_2, Matrix.one_apply, h] using this
    · have := congrFun₂ ((mulEqSubmatrix_3 _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [evalEqZero_2, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (evalEqZero_2 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((subringInProof_289 ((matrixSub_15 _).mono h2.aIdentity) h2.aIdentity).algebraicIndependentEqZero.mul c1 h2).mono (hc X), ?_⟩
  · rw [mulIdentity_197, transpose_transpose, mul_assoc, mulEqOne_31 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (diagonalIdentity_5 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, h6Impl, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x
end OptimalSubvarieties.EffectiveLieBounds
end
section
set_option linter.deprecated false
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem symplecticGroupMembership_17 (fr : MumfordTateBounds.Frame) (fractionRingAlgebraMap : submoduleInProof_154) (g R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg : g ≤ R₀) : ∃ f, MonoPowLePowRightCondition (SiegelOptimalBounds.E 4 R₀) f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, MvPolynomialIsHomogeneousCondition_2 D α →
    ∃ γ : submoduleAddSubmonoid g, Bd (f D) (derivationInProof γ.1 * α) := by
  obtain ⟨c₀, b0Impl, c0, red⟩ := fractionRingAlgebraMap g R₀ hR hg
  obtain ⟨c, b1Impl, hc, s4Impl⟩ := cardFactorial_3 g c₀ c0 _ (hR.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hg) b0Impl
  rw [SiegelOptimalBounds.addIdentity_3] at b1Impl
  replace b1Impl := Nat.ceil_le.2 b1Impl
  refine ⟨_, ((MonoPowLePowRightCondition.const (Fintype.card (idealMvPowerSeries_2 g))).mul (((MonoPowLePowRightCondition.const (Fintype.card (idealMvPowerSeries_2 g))).mul ((MonoPowLePowRightCondition.const 1).mul
    (MonoPowLePowRightCondition.idImpl.mul (MonoPowLePowRightCondition.const ⌈c⁻¹⌉₊)))).mul (.const 1))).mono (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : Pt g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : Pt g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : Pt g) ∈ pNeEval g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := derivationInProof_15 hD γ.1 1
  rw [oneIdentity_5, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize derivationInProof γ.1 * α = A at *
  obtain ⟨D0Impl, W, hW⟩ := derivationInProof_15 s2 (J _ ℤ) (J _ ℤ)
  rw [oneApplyCastInjectiveEq] at hW
  have tm : ∀ A B : matrixSymplecticGroup g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have e3Impl : matrixInProof_17 (castToBlocks A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [matrixInProof_17, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show ofRealIdentity (I • 1 : Pt g) = J _ ℝ by simp [ofRealIdentity, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact ThetaGaloisOrbits.G.matrixEqOne_14), fromBlocksEqNorm s1,
      ← show toR (J _ ℚ) = J _ ℝ from ThetaGaloisOrbits.G.matrixIdentity_96 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, w1Impl, w2Impl, -⟩, -⟩ := s4Impl _ hγ
  have submoduleExpSym := fun x => ((fr.hL1Impl g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [e3Impl] at w2Impl submoduleExpSym
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have finValuation := matrixSmulApply_3 (D := 1) one_pos (by simpa using matrixOneApply (g := g))
  refine (finValuation.mul fun x y => ?_).mul finValuation
  have D1 : (0 : ℝ) < D := by exact_mod_cast D0Impl
  have e4 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have b1Impl : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have e5 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [e4, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (submoduleExpSym x)
    rw [e5] at this ⊢
    exact_mod_cast this
  have b2Impl := fun x => (le_mul_of_one_le_right hc.le (b1Impl x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w2Impl x x)) (sq_nonneg _)))
  have b3Impl : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w2Impl x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (w1Impl (.inr i))).2 (b2Impl (.inr i))
    · exact (le_mul_inv_iff₀ (w1Impl (.inr i))).1 (b2Impl (.inl i))
  have b4Impl := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← e4] at b4Impl
  have pointSubmoduleLePow : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left b4Impl (sq_nonneg c)]) D1.le).2
  have phiInProof : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 pointSubmoduleLePow).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast phiInProof
theorem extInProof_103 (fractionRingAlgebraMap : submoduleInProof_154) : Ext → ContainsSpecialLinearBaseVar := by
  rintro ⟨fr, -, -, ⟨m1, prodEqMul, -⟩, -⟩ g r R₀ hR hg hr
  obtain ⟨f, hf, H⟩ := symplecticGroupMembership_17 fr fractionRingAlgebraMap g R₀ hR hg
  have b0Impl := le_refl (SiegelOptimalBounds.E 4 R₀)
  obtain ⟨e, eRImpl, he⟩ := (MonoPowLePowRightCondition.idImpl.mul ((hf.add (.const 1)).add (((MonoPowLePowRightCondition.const (Fintype.card (idealMvPowerSeries_2 g))).mul
    ((MonoPowLePowRightCondition.const (Fintype.card (idealMvPowerSeries_2 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (1 * 1) * 1)))))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨e, eRImpl, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((prodEqMul g r).1 ℚ).1 α).1 hα
  obtain ⟨D0Impl, X, x1, x2Impl⟩ := iffAndCongrRightUniv.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (iffAndCongrRightUniv.2 ⟨D0Impl, X, x1, ((iffMatrixSmul x1).1 x2Impl).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : OptimalSubvarieties.subringInProof_9 g r ℤ, Bd 1 (b'.map Int.cast + derivationInProof γ₀.1 * b) :=
    ⟨of fun i j => -round ((derivationInProof γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (prodEqMul g r).2.2.2 γ₀ b' _ ((hc.add ((PolynomialBounds.isSymmInProof_2 (m1 := m1) (v := b'.map Int.cast)
    (v' := derivationInProof γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, y0Impl, y⟩ := iffAndCongrRightUniv.1 (derivationInProof_15 hD γ.1 1)
  rw [oneIdentity_5, mul_one] at y
  rw [h3, (((prodEqMul g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨y1Impl, y2, hRLeY, maxInProof⟩ := (iffMatrixSmul y0Impl).1 y
  have finValuation := Bd.mul (A := _ᵀ) (fun i j => h2 j i) (matrixSmulApply_3 (D := 1) one_pos (by simpa using matrixOneApply (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine sMODIffPow.2 ⟨D, D0Impl, d1, (iffMatrixSmul d1).2 ⟨(matrixSmulApply_2 y1Impl h1).mono (le _ (by omega)), (matrixSmulApply_2 y2 h2).mono (le _ (by omega)),
    (matrixSmulApply_2 hRLeY fun i j => (abs_neg _).trans_le (finValuation.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (matrixSmulApply_2 maxInProof fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact addBound_376 (h4 i j) (finValuation.mul h2 i j)
theorem extInProof_106 : Ext → LieCondition → ContainsSpecialLinearBaseVar → ContainsSpecialLinearSubCondition_6 := by
  rintro ⟨fr, -, -, ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, -, modelInProof_3, -⟩, -⟩ hCardBound_3 hnfImpl g r R₀ hR hg hr
  obtain ⟨c, b0Impl, hnfImpl⟩ := hnfImpl (g + g) (r + r) _ (hR.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  rw [SiegelOptimalBounds.addIdentity_3] at b0Impl
  have k := MonoPowLePowRightCondition.const (Fintype.card (idealMvPowerSeries_2 ((g + g) + (r + r))))
  have p := (MonoPowLePowRightCondition.idImpl.add (.const 2)).pow c
  obtain ⟨e, eRImpl, he⟩ := (k.mul ((k.mul (p.mul .idImpl)).mul (k.mul ((k.mul ((MonoPowLePowRightCondition.const 1).mul p)).mul (.const 1))))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 6) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨e, eRImpl, fun α α' D 𝔲 Y T T' h h' ⟨D0Impl, Z, hZImpl⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, n2Impl, ⟨δ, hδ, toNNRealSubmodule⟩, powBoundInProof_3⟩ => ?_⟩
  have hμ := lowMulOne h h'
  have hPoly_3 := PolynomialBounds.isUnitDet_6 hμ
  have submoduleInProof_74 : ∀ {A : matrixSymplecticGroup (g + r) ℚ}, mapMatrixIdentity_2 A → OptimalSubvarieties.toC A * (OptimalSubvarieties.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (PolynomialBounds.isUnitDet_6 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r, castToBlocks (rootMultiplicityEqD α α') (boundedDegreeMembership T T') = boundedDegreeMembership (castToBlocks α T) (castToBlocks α' T') :=
    fun T a T' a' => by
      obtain ⟨b1Impl, b2Impl, -⟩ := (modelInProof g r T a).2.2.2 α h
      obtain ⟨b3Impl, b4Impl, -⟩ := (modelInProof g r T' a').2.2.2 α' h'
      have c1 := ((hCardBound_3 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((hCardBound_3 g r g r).1 _ _).1.2 ⟨b1Impl, b3Impl⟩
      obtain ⟨pointSubmoduleLePow, phiInProof, -⟩ := (modelInProof _ _ _ c1).2.2.2 _ hμ
      refine injectiveLeCard modelInProof pointSubmoduleLePow c2 ?_
      rw [phiInProof, ((hCardBound_3 g r g r).1 _ _).2.2 c1, ((hCardBound_3 g r g r).1 _ _).2.2 c2, b2Impl, b4Impl,
        show OptimalSubvarieties.toC (rootMultiplicityEqD α α') = rootMultiplicityEqD (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') from matrixMapAddEq (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := rootMultiplicityEqD (OptimalSubvarieties.toC α)⁻¹ (OptimalSubvarieties.toC α')⁻¹) (by rw [mulIdentity_378, submoduleInProof_74 h, submoduleInProof_74 h', addEqOne_11]), mulIdentity_378, mulIdentity_378]
  obtain ⟨hT, hT'⟩ := ((hCardBound_3 g r g r).1 _ _).1.1 n2Impl.1
  obtain ⟨lieInProof_139, cjImpl⟩ := PolynomialBounds.existsExistsDerivationIsUnitNonsing hPoly_3 𝔮
  have totalDegreeIffEval : MvPolynomialIsHomogeneousCondition_2 D (rootMultiplicityEqD α α') := ⟨D0Impl, rootMultiplicityEqD Z Z', (matrixMapAddEq (Int.castRingHom ℚ) _ _).trans (by
    erw [hZImpl, hZ']; rw [fromBlocksIdentity_8, fromBlocksIdentity_8, algebraMapIdentity_30, algebraMapIdentity_30, smul_add])⟩
  have hν := mulMemMulVecMulVec_2 hμ ((prodEqMul _ _).2.2.1 _ (ThetaGaloisOrbits.G.baseVarInProof_3 hδ)).1
  obtain ⟨γ, hγ, smImpl⟩ := hnfImpl _ D hν (by simpa only [oneIdentity_5, one_mul] using derivationInProof_15 totalDegreeIffEval 1 δ⁻¹.1)
  obtain ⟨E, subalgebraInProof_4, -, ib⟩ := sMODIffPow.1 (smImpl.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨lieInProof_139, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((modelInProof_3 _ _ _ hμ).2.2.2 _ _ cjImpl).2.2 _ n2Impl.1).2.1 n2Impl,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← PolynomialBounds.mulEqA hPoly_3 A] at hA ⊢
    show PolynomialBounds.lieInProof_12 (rootMultiplicityEqD α α') ((rootMultiplicityEqD α α')⁻¹ * A * rootMultiplicityEqD α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (toNNRealSubmodule ((cjImpl _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show rootMultiplicityEqD α α' * A * (rootMultiplicityEqD α α')⁻¹ ∈ Submodule.span ℚ _
    have E1Impl : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 subalgebraInProof_4.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero E1Impl E1Impl)).1 (Submodule.subset_span ⟨lieInProof_139.smul_mem _ ((cjImpl A).1 a1), ?_⟩)
    obtain ⟨B', b1Impl, b2Impl⟩ := ((ib.mul (PolynomialBounds.IBImpl.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((matrixOneApply.mul ib.algebraicIndependentEqZero).mul matrixOneApply).existsCharZeroIsAlgClosed).mono (he (D + N))
    refine ⟨B', b1Impl, b2Impl.trans ?_⟩
    have hPoly := PolynomialBounds.isUnitDet_6 ((prodEqMul _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← fromBlocksEqNorm (mulMemMulVecMulVec_2 ((prodEqMul _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, PolynomialBounds.mulEqOne_9, PolynomialBounds.mulEqOne_9, inv_inv,
      ← PolynomialBounds.mulEqOne_9 δ]
    show _ = _ * ((E * E : ℚ) • (rootMultiplicityEqD α α' * A * (rootMultiplicityEqD α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ hPoly]
  · rw [← (((modelInProof_3 _ _ _ h).2.2.2 _ _ ((modelInProof_3 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨b1Impl, -, b2Impl⟩ := (modelInProof g r T₁ h1).2.2.2 _ (modelInProof_3 _ _ _ h').1
    have b3Impl := b2Impl _ h'
    rw [mul_nonsing_inv _ (PolynomialBounds.isUnitDet_6 h'), ((fr.hL2 _).2.2.1 _).1] at b3Impl
    rw [b3Impl, ← (((modelInProof_3 _ _ _ h').2.2.2 _ _ ((modelInProof_3 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, powBoundInProof_3 T₀ h0 _ b1Impl ?_, rfl⟩
    have b4Impl := (((modelInProof_3 _ _ _ (modelInProof_3 _ _ _ hμ).1).2.2.2 _ _ (PolynomialBounds.derivationInProof_5 hPoly_3 cjImpl)).2.2 _ ad.1).2.1 ad
    rwa [b3Impl, ← act _ h0.1 _ b1Impl, ← ((modelInProof _ _ _ (((hCardBound_3 g r g r).1 _ _).1.2 ⟨h0.1, b1Impl⟩)).2.2.2 _ hμ).2.2 _ (modelInProof_3 _ _ _ hμ).1,
      nonsing_inv_mul _ hPoly_3, ((fr.hL2 _).2.2.1 _).1] at b4Impl
end OptimalSubvarieties.EffectiveLieBounds
end
section
set_option linter.deprecated false
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem toSubmoduleCard {𝔰 : Lie g} (h : ∀ A, A ∈ 𝔰 ↔ SubringIsHomogeneousOneData A) :
    MvPolynomialTotalDegreeCondition_2 𝔰.toSubmodule (Fintype.card (idealMvPowerSeries_2 g) * (1 * 1) + Fintype.card (idealMvPowerSeries_2 g) * (1 * 1)) := by
  refine ⟨{l | ∃ x y : idealMvPowerSeries_2 g, l = entryLinearMap ℚ ℚ x y ∘ₗ (LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ))}, ?_, fun A => (h A).trans ⟨?_, fun k =>
      Matrix.ext fun x y => k _ ⟨x, y, rfl⟩⟩⟩
  · rintro _ ⟨x, y, rfl⟩
    exact PolynomialBounds.iffMatrixMono.2 fun i j => PolynomialBounds.iffMatrixMono.1 (((PolynomialBounds.singleInProof_9 i j).algebraicIndependentEqZero.mul matrixOneApply).add (matrixOneApply.mul (PolynomialBounds.singleInProof_9 i j))) x y
  · rintro k _ ⟨x, y, rfl⟩
    exact congrFun (congrFun k x) y
theorem existsHcCardFactorial (fr : MumfordTateBounds.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (b0Impl : c₀⁻¹ ≤ SiegelOptimalBounds.E 1 R₀) : ∃ f, MonoPowLePowRightCondition (SiegelOptimalBounds.E 10 R₀) f ∧ ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c₀ τ →
    ∀ D P, SubalgebraEndMatrixCondition (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', b1Impl, hc', s4Impl⟩ := cardFactorial_3 g c₀ c0 _ (hR.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hg) b0Impl
  rw [SiegelOptimalBounds.addIdentity_3] at b1Impl
  have hc := lt_min hc' one_pos
  obtain ⟨C, b2Impl, cardGt⟩ := hcCardFactorial (idealMvPowerSeries_2 g × Fin r) _ (pow_pos hc 2) _ (hR.E 4) (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))) (SiegelOptimalBounds.xLeAdd (k := 3) hR
    ((SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (SiegelOptimalBounds.minLeR b1Impl (hR.E 3).rBound_11) (by positivity)).rootInvPow SiegelOptimalBounds.Le.ackBound))
  rw [SiegelOptimalBounds.addIdentity_3] at b2Impl
  replace b2Impl := Nat.ceil_le.2 b2Impl
  refine ⟨_, ((MonoPowLePowRightCondition.const ⌈C⌉₊).mul ((MonoPowLePowRightCondition.idImpl.mul (MonoPowLePowRightCondition.idImpl.mul (.const (Fintype.card (idealMvPowerSeries_2 g × Fin r))))).add (.const 1))).mono (SiegelOptimalBounds.polynomialIdentity_2 (k := 9) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.frameInProof_2 _ (Fin r) _ _ _ hc ((fr.frameInProof_2 _ (Fin r) _ _ _ hc' (s4Impl τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (matrixInProof_17 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = valuationLePow (Fin r) (matrixInProof_17 τ) from kronecker_one _] at w
  have u : IsUnit (valuationLePow (Fin r) (matrixInProof_17 τ)).det := isUnit_det_of_right_inverse (B := valuationLePow (Fin r) (matrixInProof_17 τ)⁻¹) (by
    rw [← mulIdentity_71, mul_nonsing_inv _ (by rw [((fr.hL1Impl g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), mvPolynomialIdentity_94])
  have tm : ∀ A B : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ, matrixInProof_33 (A * B) = matrixInProof_33 A * matrixInProof_33 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg matrixInProof_33 h.2.1
  have h3 := congrArg matrixInProof_33 h.2.2.1
  have h4 : valuationLePow (Fin r) (ofRealIdentity τ) * ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P) = ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P) * valuationLePow (Fin r) (ofRealIdentity τ) := h.2.2.2
  rw [show ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P) = matrixInProof_33 P by ext; simp [ThetaFunctions.matrixInProof_4, ThetaFunctions.isAlgebraicIff, matrixInProof_33]] at h4
  rw [tm, show matrixInProof_33 ((D : ℤ) • P) = (D : ℝ) • matrixInProof_33 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show matrixInProof_33 (valuationLePow (Fin r) (J (Fin g) ℤ)) = valuationLePow (Fin r) (J (Fin g) ℝ) from (mvPolynomialIdentity_43 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show matrixInProof_33 Pᵀ = (matrixInProof_33 P)ᵀ from rfl] at h3
  have h5 : (matrixInProof_33 P)ᵀ * valuationLePow (Fin r) (matrixInProof_17 τ) = valuationLePow (Fin r) (matrixInProof_17 τ) * matrixInProof_33 P := by
    rw [matrixInProof_17, blockDiagonalNegBlockDiagonalMapEq, mulIdentity_71, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have D0Impl : (0 : ℝ) < D := by exact_mod_cast h.1
  have h6Impl := finrankEqA_2 (e := (D : ℝ)⁻¹ • matrixInProof_33 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ D0Impl.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ D0Impl] at h6Impl
  have := cardGt _ _ (D * (D * Fintype.card (idealMvPowerSeries_2 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h6Impl D0Impl.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
theorem extInProof_104 (fractionRingAlgebraMap : submoduleInProof_154) : Ext → ContainsSpecialLinearMatrixCondition_2 := by
  rintro ⟨fr, -⟩ g r R₀ hR hg hr
  obtain ⟨c₀, b0Impl, c0, red⟩ := fractionRingAlgebraMap g R₀ hR hg
  obtain ⟨f, hf, H⟩ := existsHcCardFactorial fr g r c0 R₀ hR hg hr b0Impl
  have b1Impl := le_refl (SiegelOptimalBounds.E 10 R₀)
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, logLeMul, -⟩ := fr.frameInProof_5 g
  obtain ⟨f', hf', H'⟩ : ∃ f', MonoPowLePowRightCondition (SiegelOptimalBounds.E 10 R₀) f' ∧ ∀ U N, MvPolynomialTotalDegreeCondition_2 U N → SubmoduleSpanCondition (U ⊓ 𝔰.toSubmodule) (f' N) :=
    ⟨_, ((MonoPowLePowRightCondition.cardFactorial (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)).comp (MonoPowLePowRightCondition.idImpl.add (.const (Fintype.card (idealMvPowerSeries_2 g) * (1 * 1) + Fintype.card (idealMvPowerSeries_2 g) * (1 * 1))))).mono
      (SiegelOptimalBounds.polynomialIdentity_2 (k := 9) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))), fun _ _ hU => PolynomialBounds.cardFactorial_7 (hU.degreeOfLeN (toSubmoduleCard s1))⟩
  have k := MonoPowLePowRightCondition.const (Fintype.card (idealMvPowerSeries_2 g))
  obtain ⟨e, eRImpl, he⟩ := ((hf'.comp ((k.mul ((MonoPowLePowRightCondition.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((MonoPowLePowRightCondition.cardFactorial (idealMvPowerSeries_2 g × Fin r)).comp (hf.add (MonoPowLePowRightCondition.idImpl.mul (.const 1))))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 10) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨e, eRImpl, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := arithmeticActionSubtype fr.hL2 hτ h γ
  have idealEqTop : ∀ A B : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ, ThetaFunctions.isAlgebraicIff (A * B) = ThetaFunctions.isAlgebraicIff A * ThetaFunctions.isAlgebraicIff B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have subringInProof_19 : ∀ A : matrixSymplecticGroup g ℤ, ThetaFunctions.isAlgebraicIff (valuationLePow (Fin r) A) = valuationLePow (Fin r) (derivationInProof A) := fun A => mvPolynomialIdentity_43 A (Int.castRingHom ℚ)
  have i1Impl : valuationLePow (Fin r) (derivationInProof γ⁻¹.1) * valuationLePow (Fin r) (derivationInProof γ.1) = 1 := by
    rw [← mulIdentity_71, ← PolynomialBounds.mulEqOne_9, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), mvPolynomialIdentity_94]
  have i2Impl : ∀ w, subgroupRingAut D (valuationLePow (Fin r) γ.1 * P * valuationLePow (Fin r) γ⁻¹.1) (derivationInProof γ.1 * w) ↔ subgroupRingAut D P w := fun w => by
    rw [subgroupRingAut, subgroupRingAut, ← mulIdentity_685, mulVec_mulVec, idealEqTop, idealEqTop, subringInProof_19, subringInProof_19, mul_assoc, i1Impl, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (valuationLePow (Fin r) (derivationInProof γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (valuationLePow (Fin r) (derivationInProof γ⁻¹.1)), i1Impl, one_mulVec] using this
  generalize valuationLePow (Fin r) γ.1 * P * valuationLePow (Fin r) γ⁻¹.1 = P' at h' i2Impl
  have ib : IBImpl (f D) (ThetaFunctions.isAlgebraicIff P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := logLeMul (Set.range fun p : Fin r × Fin r => (ThetaFunctions.isAlgebraicIff P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at z1Impl z2Impl
  let ψ : OptimalSubvarieties.subringInProof_9 g r ℚ →ₗ[ℚ] (idealMvPowerSeries_2 g × Fin r → ℚ) := toLin' (ThetaFunctions.isAlgebraicIff P' - (D : ℚ) • 1) ∘ₗ (matrixInProof_208 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ subgroupRingAut D P' w := fun w => by
    show (ThetaFunctions.isAlgebraicIff P' - (D : ℚ) • 1) *ᵥ comapIffValuation_3 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, subgroupRingAut]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    PolynomialBounds.wordInProof (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : idealMvPowerSeries_2 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((ThetaFunctions.isAlgebraicIff P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((ThetaFunctions.isAlgebraicIff P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (z1Impl A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    PolynomialBounds.wordInProof (PolynomialBounds.cardFactorial_7 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (i2Impl w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(z2Impl _).2 ((mulIffSubmatrix _ (ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P'))).1 h'.2.2.2), (s2 _).2 ((fr.hL1Impl g).1 _ hγ.1).2.1⟩
  · rw [subgroupRingAut, ← mulIdentity_685, mulVec_mulVec, ← (mulIffSubmatrix _ _).2 ((z1Impl a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact PolynomialBounds.iffMatrixMono.2 fun i j => PolynomialBounds.iffMatrixMono.1 (((PolynomialBounds.singleInProof_9 i j).mul (ib.sub' (·, p.1) (·, p.2))).intermediateFieldGt
      ((ib.sub' (·, p.1) (·, p.2)).mul (PolynomialBounds.singleInProof_9 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine PolynomialBounds.iffMatrixMono.2 fun i j => (PolynomialBounds.iffMatrixMono.1 (ib.intermediateFieldGt (PolynomialBounds.matrixInProof_270.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((ThetaFunctions.isAlgebraicIff P' - (D : ℚ) • 1) *ᵥ comapIffValuation_3 (single i j 1)) p
    rw [show comapIffValuation_3 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [comapIffValuation_3, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff
end OptimalSubvarieties.EffectiveLieBounds
end
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]
theorem cardFactorial_13 (l1 : coefficientNormImpl) : ContainsSpecialLinearSubmodule_6 := fun g r R₀ hR hg hr => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (idealMvPowerSeries_2 g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, by rw [← hn]; exact (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))), fun τ hτ B Y hB hJImpl => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : OptimalSubvarieties.subringInProof_9 g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := b3Impl.setFinite.fintype
  have topEquivFin : Fintype.card b ≤ n := b3Impl.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z z1Impl z2Impl using fun l : b => (b1Impl l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (idealMvPowerSeries_2 g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = comapIffValuation_3 (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, comapIffValuation_3, hC, ← z2Impl, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = comapIffValuation_3 w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, b2Impl]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg comapIffValuation_3 h)
  have c3Impl : ∀ y ∈ submoduleMatrix_6 ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = comapIffValuation_3 y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, comapIffValuation_3] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => c3Impl _ (hJImpl _ (b1Impl l.2).1)
  have e : (valuationLePow (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = valuationLePow (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, k1Impl, k2Impl, k3⟩ := detNeMatrix (E := valuationLePow (Fin r) (J (Fin g) ℤ)) (j := valuationLePow (Fin r) (ofRealIdentity τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [valuationLePow, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, valuationLePow, valuationLePow, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, valuationLePow, valuationLePow, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ matrixInProof_17 τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← mulVecDotProductGt_9]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 b3Impl
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((mulVecDotProductGt_9 (ofRealIdentity τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, comapIffValuation_3, mul_apply, hC, ← z2Impl, matrixInProof_4, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (mulLeCard_4 (mulLeCard_4 (A := Cᵀ) (B := valuationLePow (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (z1Impl _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [valuationLePow, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (z1Impl _ _ _))
  generalize (Cᵀ * valuationLePow (Fin r) (J (Fin g) ℤ) * C).det = d at d0 k1Impl dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at k1Impl
  have D0Impl := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨D0Impl, by rw [← Matrix.mul_assoc, k1Impl, Matrix.smul_mul], k2Impl, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le topEquivFin).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) topEquivFin)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * ThetaFunctions.matrixInProof_4 _ = ThetaFunctions.matrixInProof_4 _ * _
    rwa [show ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [subgroupRingAut, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [k1Impl]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ comapIffValuation_3 w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ comapIffValuation_3 w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 D0Impl.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (b1Impl l.2).1
end OptimalSubvarieties.EffectiveLieBounds
end
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix SiegelModularVarieties
theorem finrankSubalgebra : ContainsSpecialLinearSubCondition_3 := fun r R₀ hR hr => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (subalgebraInProof_3 r ℚ) = n := ⟨_, rfl⟩
  have b0Impl : n ≤ SiegelOptimalBounds.E 1 R₀ := by
    rw [← hn, Module.finrank_matrix, Module.finrank_self]; exact (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  obtain ⟨e, b1Impl, he⟩ := PolynomialBounds.elimCard_7 (Fin n × Fin n) _ (hR.E 2) (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  rw [SiegelOptimalBounds.addIdentity_3] at b1Impl
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ ThetaValueBounds.submoduleBound_25 {A ∈ L | ∃ B : subalgebraInProof_3 r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have h6Impl : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (h6Impl k).apply]
  have submoduleInProof_8 : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have y0Impl : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, q1Impl, z1Impl, z2Impl⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (submoduleInProof_8 (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          submoduleInProof_8 (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, hZImpl⟩ := mulEqC (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ hZImpl a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have b0Impl : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have b1Impl : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (b0Impl _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have b2Impl : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (b0Impl _) (Nat.mul_le_mul_right _ b1Impl)
  have z1Impl : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast z1Impl p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at q1Impl z1Impl b2Impl
  have b3Impl : q ≤ W * (Y + 2) ^ 2 := q1Impl.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) b3Impl).trans b2Impl, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (h6Impl _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (h6Impl l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast b2Impl : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (submoduleInProof_8 (by rw [Nat.abs_cast]; exact_mod_cast b3Impl) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        submoduleInProof_8 (submoduleInProof_8 (submoduleInProof_8 abs_two.le (z1Impl p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, singleSubalgebra_2 β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (z2Impl ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, singleSubalgebra_2 β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)
end OptimalSubvarieties.EffectiveLieBounds
end
