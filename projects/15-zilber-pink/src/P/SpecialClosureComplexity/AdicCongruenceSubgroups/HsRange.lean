import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors
import P.SpecialClosureComplexity.AdicRootDecompositions.Small2
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AdicIndexBounds.AbsNatAbsMaxNoIndexClass
open Matrix Finset
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21)
open InvariantKernel (instValuationSubringMax)
open W (aevalIff_2 matrixInProof_6)
open scoped Matrix.Norms.Frobenius

theorem succPowSucc {n : ℕ} {L : LieLattice n} {R : Type} [CommRing R] {g : FlipCondition n R} (h : MvPolynomialIsHomogeneousCondition L g) (j : ℕ) : MvPolynomialIsHomogeneousCondition L (g ^ j) := by
  induction j with
  | zero => exact fun x => by simp
  | succ j i => rw [pow_succ]; exact i.mul h
theorem withLpEqStar (D : Dt) {E : FlipCondition D.n ℤ} {a₀ : MatrixMvPolynomialCondition D.n ℚ} (h : (Int.castRingHom ℚ).mapMatrix E = ad D.L ℚ a₀) :
    ∃ a, zeroLocusGt a = ((isKillingDistinct D.L ℤ).det : ℚ) • a₀ := by
  have k : isKillingDistinct D.L ℚ = (Int.castRingHom ℚ).mapMatrix (isKillingDistinct D.L ℤ) := rfl
  have b : zeroLocusGt (fun i => (D.L.c i * E).trace) = isKillingDistinct D.L ℚ *ᵥ a₀ := funext fun i => by
    have := L.traceIdentity (L := D.L) (Pi.single i 1) a₀
    rw [single_one_dotProduct, ← h, show ad D.L ℚ (Pi.single i 1) = (Int.castRingHom ℚ).mapMatrix (D.L.c i) from
      (Fintype.linearCombination_apply_single ℚ _ i 1).trans (one_smul _ _), ← map_mul] at this
    exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).trans this.symm
  refine ⟨(isKillingDistinct D.L ℤ).adjugate *ᵥ fun i => (D.L.c i * E).trace, (funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i).trans ?_⟩
  change (Int.castRingHom ℚ).mapMatrix _ *ᵥ zeroLocusGt _ = _
  rw [b, mulVec_mulVec, k, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

theorem hsRange : AnalyticOnNhdMetricCondition_2 := by
  intro n
  obtain ⟨w, finsuppStrictBound, w1Impl, hw⟩ := contDiffAtEqDeriv n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℝ) = ∑ k ∈ range (n + 1), |(w k : ℝ)| :=
    ⟨∑ k ∈ range (n + 1), (w k).natAbs, by simp [Nat.cast_natAbs]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 6 * m ^ 2 * m * (s ^ 2 + 1) := ⟨6 * m ^ 2 * m * (s ^ 2 + 1), by push_cast; rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℝ) = (1 + 6 * m ^ 2) ^ n * n := ⟨(1 + 6 * m ^ 2) ^ n * n, by push_cast; rfl⟩
  refine ⟨(3 + (K + B)) * 2, fun D nn y hy g h => ?_⟩
  have aevalEqZero : (D.n : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ nn
  have m1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left D.n.cast_nonneg) aevalEqZero
  have p : y ∈ pts D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨φ, tr, adj, nil⟩ := existsMatrixTrace (P := -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y)) p.2
  have tt := L.matrixEqOne_6 p.1
  have a1 : ∀ v, φ (-ad D.L ℝ (matrixInProof_21 D.L y *ᵥ v)) = (φ (ad D.L ℝ v))ᵀ := fun v => adj _ _ (by
    rw [(L.matrixInProof_71 p.1).singleIdentity_3 tt, neg_mul_neg, mul_neg, ← mul_assoc _ (isKillingDistinct _ _), L.mulIdentity_13, neg_mul, neg_neg, mul_assoc, ← mul_assoc (matrixInProof_21 _ _),
      ← mul_assoc (matrixInProof_21 _ _), tt, one_mul, mul_assoc])
  have a2 : ∀ v, instValuationSubringMax D y v = ‖φ (ad D.L ℝ v)‖ ^ 2 := fun v => by
    rw [detIdentity, ← a1, ← map_mul, tr, mul_neg, trace_neg, ← L.traceIdentity, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  have a3 : ∀ G G', MvPolynomialIsHomogeneousCondition D.L G → G * G' = 1 → φ (matrixInProof_21 D.L y * G' * matrixInProof_21 D.L y) = (φ G)ᵀ := fun G G' a e => adj _ _ (by
    have := congrArg (· * G') (a.isKillingDistinct e)
    simp only [mul_assoc _ G, e, mul_one] at this
    rw [mul_neg, ← mul_assoc Gᵀ, this, neg_mul, mul_assoc, ← mul_assoc (matrixInProof_21 _ _), ← mul_assoc (matrixInProof_21 _ _), tt, one_mul, mul_assoc])
  have lieLeNorm : ∀ g : subalgebraInProof_2 D.n, matrixInProof_6 g.1 * matrixInProof_6 g⁻¹.1 = 1 := fun g => (L.mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 g.mul_inv).trans L.matrixEqOne)
  have hG : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_6 g.1) := L.matrixIdentity_14 h
  rw [a2]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖φ (ad D.L ℝ (aevalIff_2 g.1 y - y))‖ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ norm_nonneg _
  have gp : ε ≤ 1 → ‖φ (matrixInProof_6 g.1) * (φ (matrixInProof_6 g.1))ᵀ - 1‖ ≤ 6 * m ^ 2 * ε := by
    have polynomialMvPolynomial : ∀ x, φ (matrixInProof_21 D.L x) = 1 + (2 : ℝ) • φ (ad D.L ℝ x) ^ 2 := fun x => by rw [matrixInProof_21, map_add, map_one, map_smul, map_pow]
    rw [hε]
    refine completionIdentity aevalEqZero (J := φ (ad D.L ℝ y)) (by rw [← a1, L.matrixEqY, map_neg]) (polynomialMvPolynomial y) (by rw [← map_mul, tt, map_one]) ?_
    rw [← map_add, ← L.addIdentity_2, add_sub_cancel, ← polynomialMvPolynomial, ← a3 _ _ hG (lieLeNorm g), ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← hG.matrixInProof_21 (lieLeNorm g)]
    rfl
  rw [← hε]
  refine ⟨fun e j elimBound_2 => ?_, fun Z ⟨γ, l, e⟩ smImpl => ?_⟩
  · have e1 : ε ≤ 1 := by nlinarith
    have e2 : matrixInProof_6 (g ^ j).1 = matrixInProof_6 g.1 ^ j := (congrArg matrixInProof_6 (Units.val_pow_eq_pow_val _ _)).trans (map_pow (Rat.castHom ℝ).mapMatrix _ _)
    have := normLePow_9 ((gp e1).trans (mul_le_of_le_one_right (by positivity) e1)) j
    rw [← map_pow, ← e2, detIdentity, ← a3 _ _ (e2 ▸ succPowSucc hG j) (lieLeNorm _), ← map_mul, tr, trace_mul_comm] at this
    refine this.trans (le_trans (b := (B : ℝ)) ?_ (Nat.cast_le.2 (show B ≤ (3 + (K + B)) * 2 by omega)))
    rw [hB]
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) elimBound_2) (by exact_mod_cast nn) (by positivity) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (isKillingDistinct D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have SubalgebraAddBoundMatrixIdentityData : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z + d + 2 := ⟨_, rfl⟩
  rw [← hd, ← hY, pow_mul, ← mul_pow, sq_lt_one_iff₀ (by rw [hY]; positivity), pow_add, mul_assoc] at smImpl
  have k1Impl : Y ^ 3 * (K * ε) < 1 := by
    refine lt_of_le_of_lt ?_ smImpl
    have : (K : ℝ) ≤ Y ^ (K + B) := le_trans (b := 2 ^ (K + B)) (by exact_mod_cast (Nat.le_add_right K B).trans Nat.lt_two_pow_self.le)
      (pow_le_pow_left₀ two_pos.le (by linarith) _)
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨η, hη⟩ : ∃ η, η = 6 * m ^ 2 * ε := ⟨_, rfl⟩
  rw [hK, show 6 * m ^ 2 * m * (s ^ 2 + 1) * ε = (s ^ 2 + 1) * (η * m) by rw [hη]; ring] at k1Impl
  have hValuePos_3 : ε ≤ η := hη ▸ le_mul_of_one_le_left ε0 (by nlinarith)
  have hOneBound_26 : η ≤ η * m := le_mul_of_one_le_right (ε0.trans hValuePos_3) m1
  have hNormEqBy : 0 ≤ η * m := (ε0.trans hValuePos_3).trans hOneBound_26
  have hMulEqLeMulOfOneLeLeft_3 : η * m ≤ 1 := ((le_mul_of_one_le_left hNormEqBy (by nlinarith [sq_nonneg (s : ℝ)])).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))).trans k1Impl.le
  replace gp := hη ▸ gp (by linarith)
  choose T hT using (((L.canonicalHeights D 3).1 γ).1 l).2
  have e0 : γ.1 = 1 + 3 • of T := Matrix.ext fun i j => (eq_add_of_sub_eq' (hT i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
  obtain ⟨N, hN⟩ : ∃ N, N = (Int.castRingHom ℚ).mapMatrix (3 • of T) := ⟨_, rfl⟩
  have e1 : g.1 = 1 + N := by rw [← e, hN, ← map_one (Int.castRingHom ℚ).mapMatrix, ← map_add, ← e0]; rfl
  have e2 : φ (matrixInProof_6 g.1) = 1 + φ (matrixInProof_6 N) := by
    rw [← map_one φ, ← map_add, e1]; exact congrArg φ ((map_add (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg (· + _) (map_one _)))
  have n1 : IsNilpotent N := hN ▸ ((nil _ (small (gp.trans (hOneBound_26.trans hMulEqLeMulOfOneLeLeft_3)) (e2.trans (congrArg _ ((congrArg φ (Matrix.ext fun i j => by
    simp [hN, matrixInProof_6])).trans (map_smul _ _ _)))))).smul 3).map _
  have n2Impl := subgroupZMod_15 aevalEqZero gp e2 (isNilpotent_trace_of_isNilpotent ((n1.map (Rat.castHom ℝ).mapMatrix).map φ)).eq_zero
  have toNNRealSubmodule := pow_eq_zero_of_le nn (powEqZero_5 n1)
  obtain ⟨f1, f2, f3Impl⟩ := nEqRange (w := fun k => w k) toNNRealSubmodule (by simp [finsuppStrictBound]) (by simpa using w1Impl)
  obtain ⟨a₀, ha⟩ := L.existsIsUnitTraceLinearMap D.mem (hw _ (L.matrixInProof_14 D.L ℚ) N _ toNNRealSubmodule rfl (e1 ▸ succPowSucc h.1))
  obtain ⟨a, singleIdentity⟩ := withLpEqStar D (E := ∑ k ∈ range (n + 1), w k • (3 • of T) ^ k) (a₀ := a₀) (by
    simp only [map_sum, map_zsmul, map_pow, ← hN, ← ha, Int.cast_smul_eq_zsmul])
  have e3Impl := (congrArg (ad D.L ℚ) singleIdentity).trans (L.matrixMapSmulEq _ _)
  rw [← ha] at e3Impl
  refine ⟨a, e3Impl ▸ f1.smul _, e3Impl ▸ Submodule.smul_mem _ _ (by simpa only [Units.val_pow_eq_pow_val, e1] using f3Impl), ?_, fun z => ?_⟩
  · have e4 : φ (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt a))) = ((isKillingDistinct D.L ℤ).det : ℝ) • ∑ k ∈ range (n + 1), (w k : ℝ) • φ (matrixInProof_6 N) ^ k := by
      rw [L.matrixIdentity_12, e3Impl]
      change φ ((Rat.castHom ℝ).mapMatrix _) = _
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, map_sum, map_pow]
      rfl
    have := pow_le_pow_left₀ (norm_nonneg _) (sumBound_17 (A := φ (matrixInProof_6 N)) (w := fun k => w k) (by nlinarith [norm_nonneg (φ (matrixInProof_6 N))]) (by simp [finsuppStrictBound])
      (range (n + 1))) 2
    rw [← hs', mul_pow] at this
    rw [a2, e4, norm_smul, mul_pow, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← hd, ← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul ?_ (this.trans (mul_le_mul (by linarith) n2Impl (sq_nonneg _) (by positivity))) (sq_nonneg _)
      (pow_nonneg (by linarith) _)) k1Impl
    rw [pow_succ' Y]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ d0 (by linarith) _) (sq_nonneg _) (by linarith)
  · rw [z, show zeroLocusGt (0 : MatrixMvPolynomialCondition D.n ℤ) = 0 from funext fun _ => Int.cast_zero, L.valueEqZero] at e3Impl
    have := f2 ((smul_eq_zero.1 e3Impl.symm).resolve_left fun z => L.detNeZero (R := ℚ) D.mem ((Int.cast_det _).symm.trans z))
    exact Units.ext (by rw [e1, this, add_zero, Units.val_one])
end PureShimura.AdicIndexBounds.AbsNatAbsMaxNoIndexClass
