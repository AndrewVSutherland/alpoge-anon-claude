import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleCompletionCondition
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul
import P.PureShimuraVarieties.GeneralPosition.DecSmulEqZeroOfRight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.SupMonoMaxSizeTheory
open PureShimura PureShimura.Z PureShimura.Z.subringInProof PureShimura.H PureShimura.L PureShimura.AdelicGaloisAction Matrix AckLeAckLtAckRightTheory
attribute [local irreducible] finrankEqSubmodule
variable {n k l R X a b q d : ℕ} {F : ℕ → ℕ} {D : Dt} {L : LieLattice n} {M N g g' : FlipCondition n ℝ} {y : MatrixMvPolynomialCondition n ℝ}
theorem monotoneIterateOfIdLeAckLe (h : k ≤ l) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) h R
theorem morGt_2 (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (k : ℕ) (h : k ≤ 99 := by omega) : finrankEqSubmodule^[k] R ≤ F R := (powBoundUnfold b).trans ((monotoneIterateOfIdLeAckLe (by omega)).trans (g.le R))
theorem powBoundInProof_1919 (g : submoduleCompletion F) (h : k ≤ 99) : F^[k] R ≤ casesZero F R :=
  Function.monotone_iterate_of_id_le (f := F) (fun x => (monotoneIterateOfIdLeAckLe (Nat.zero_le 9)).trans (g.le x)) h R
theorem oneLeAbsPolynomial {K : Type} [CommRing K] {z : K} {u v : ℤ} (p : 0 < u) (h : u ≤ b) (h' : |v| ≤ b) (e : u * z = v) : IsAlgebraicSubringCondition b z := by
  have c : ∀ i, (Polynomial.C u * .X + .C (-v)).coeff i = (if i = 1 then u else 0) + if i = 0 then -v else 0 :=
    fun i => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have d : 1 ≤ b := by omega
  refine ⟨Polynomial.C u * Polynomial.X + Polynomial.C (-v), fun z => ?_, (Polynomial.natDegree_linear_le (a := u) (b := -v)).trans d,
    fun i => ?_, ?_⟩
  · have := c 1
    rw [z, Polynomial.coeff_zero, if_pos rfl, if_neg one_ne_zero] at this
    omega
  · rw [c, abs_le]
    rw [abs_le] at h'
    split_ifs <;> omega
  · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, e, Int.cast_neg, add_neg_cancel]
theorem castPosDenPos {r : ℚ} (h : r.den ≤ b) (h' : |r.num| ≤ b) : IsAlgebraicSubringCondition b r :=
  oneLeAbsPolynomial (Nat.cast_pos.2 r.den_pos) (Nat.cast_le.2 h) h' ((congrArg (· * r) (Int.cast_natCast _)).trans r.den_mul_eq_num)
def Bd (X k : ℕ) (M : FlipCondition n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
theorem smImpl (c : n ≤ X) {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ (X : ℝ) ^ k) : |∑ i, f i| ≤ (X : ℝ) ^ (k + 1) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, pow_succ']; gcongr))
theorem matrixIdentity_5 {u v : ℝ} (h : |u| ≤ (X : ℝ) ^ k) (h' : |v| ≤ (X : ℝ) ^ l) : |u * v| ≤ (X : ℝ) ^ (k + l) := by rw [abs_mul, pow_add]; gcongr
theorem Bd.mul (h : Bd X k M) (c : n ≤ X) (h' : Bd X l N) : Bd X (k + l + 1) (M * N) := fun _ _ => smImpl c fun _ => matrixIdentity_5 (h _ _) (h' _ _)
theorem elimInProof_5 {B : FlipCondition n ℤ} (h : ∀ i j, |B i j| ≤ X) : Bd X 1 (B.map Int.cast) := fun i j => by
  rw [pow_one, map_apply]; exact_mod_cast h i j
theorem bkImpl (s : MatrixDerivationCondition L X) : Bd X 4 (isKillingDistinct L ℝ) := fun i j => by
  have := smImpl s.1 fun a => (elimInProof_5 (s.2 i)).mul s.1 (elimInProof_5 (s.2 j)) a a
  simpa [isKillingDistinct, trace, mul_apply] using this
theorem mulSumProdUnivTwo (s : MatrixDerivationCondition L X) (c : 3 ≤ X) (h : ∀ i, |y i| ≤ X) : Bd X 13 (matrixInProof_17 L y) := fun i j => by
  have a : Bd X 3 (ad L ℝ y) := fun i j => by
    rw [ad, Matrix.sum_apply]; exact smImpl s.1 fun a => matrixIdentity_5 ((h a).trans_eq (pow_one _).symm) (elimInProof_5 (s.2 a) i j)
  refine (abs_neg _).trans_le ((bkImpl s).mul (l := 8) s.1 (fun i j => ?_) i j)
  have t : |(ad L ℝ y * ad L ℝ y) i j| ≤ (X : ℝ) ^ 7 := a.mul s.1 a i j
  have x : (3 : ℝ) ≤ X := by exact_mod_cast c
  have o : |(1 : FlipCondition n ℝ) i j| ≤ (X : ℝ) ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (by linarith))
  change |(1 : FlipCondition n ℝ) i j + 2 * (ad L ℝ y ^ 2) i j| ≤ _
  rw [pow_two, pow_succ _ 7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [mul_le_mul_of_nonneg_left x ((abs_nonneg _).trans o)]
theorem matrixIdentity_720 (h : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (y v) : g *ᵥ v ⬝ᵥ matrixInProof_17 L (g *ᵥ y) *ᵥ g *ᵥ v = v ⬝ᵥ matrixInProof_17 L y *ᵥ v := by
  have t : matrixInProof_21 L (g *ᵥ y) * g = g * matrixInProof_21 L y := by
    rw [matrixInProof_21, matrixInProof_21, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two, pow_two, mul_assoc, ← h y, ← mul_assoc, ← h y,
      mul_assoc]
  change _ ⬝ᵥ (-(isKillingDistinct L ℝ * matrixInProof_21 L _)) *ᵥ _ = _ ⬝ᵥ (-(isKillingDistinct L ℝ * matrixInProof_21 L _)) *ᵥ _
  rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, h.isKillingDistinct e]
theorem powLeMatrix_27 (h : y ∈ pts L) (u w) : (u ⬝ᵥ isKillingDistinct L ℝ *ᵥ w) ^ 2 ≤ (u ⬝ᵥ matrixInProof_17 L y *ᵥ u) * (w ⬝ᵥ matrixInProof_17 L y *ᵥ w) := by
  have subIsSymm : ∀ M : FlipCondition n ℝ, Mᵀ = M → ∀ u w, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := fun M e u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, e, dotProduct_comm]
  have e : ∀ w, matrixInProof_17 L y *ᵥ w = -(isKillingDistinct L ℝ *ᵥ matrixInProof_21 L y *ᵥ w) := fun w => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  have := discrim_le_zero (a := u ⬝ᵥ matrixInProof_17 L y *ᵥ u) (b := -2 * (u ⬝ᵥ isKillingDistinct L ℝ *ᵥ w)) (c := w ⬝ᵥ matrixInProof_17 L y *ᵥ w) fun t => by
    have := (matrixPosDef h).posSemidef.dotProduct_mulVec_nonneg (t • u + matrixInProof_21 L y *ᵥ w)
    rw [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, subIsSymm (matrixInProof_17 L y) (matrixPosDef h).1 (matrixInProof_21 L y *ᵥ w) (t • u), e (matrixInProof_21 L y *ᵥ w), sumIffAeval h,
      dotProduct_neg (matrixInProof_21 L y *ᵥ w), subIsSymm (isKillingDistinct L ℝ) (Matrix.ext fun _ _ => congrArg Int.cast (trace_mul_comm _ _)) (matrixInProof_21 L y *ᵥ w), ← dotProduct_neg,
      ← e] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_neg] at this
    linarith
  rw [discrim] at this
  linarith
theorem subsemiringDepMulSmulComm {α γ} (q0 : 0 < q) (h : SubalgebraEndFilterRelData D q α) (m : γ ∈ D.subMembership 3) : SubalgebraEndFilterRelData D q (algebraMapIffMul γ * α) :=
  ⟨subsemiringDep_2 (subsemiringDep_4 m) h.1, denDvdQ_2 q0 (by rw [← mul_smul_comm]; exact mul_mem ⟨γ.1, rfl⟩ (subringMembership_19 h.2))⟩

theorem matrixMemConnectedComponentIn : SubmoduleCompletionExplicitCondition_8 := fun F grImpl fractionRingAlgebraMap _ D R b s l q matrixInProof_82 q0 α h => by
  obtain ⟨γ, m, P, placeValuationIdentity, mLeN, χ, -, w1Impl, w2Impl, submoduleExpSym⟩ := (fractionRingAlgebraMap D R s).1 _ (subsemiringDepMemOfEqOfMemMem h.1 (mem_connectedComponentIn D.mem))
  have h' := subsemiringDepMulSmulComm q0 h m
  rw [← arithmeticActionIdentity_13, ← mulIdentity_18] at mLeN w2Impl submoduleExpSym
  refine ⟨γ, m, ?_⟩
  generalize algebraMapIffMul γ * α = β at *
  have x1 : R + 1 ≤ F R := le_trans (by nlinarith) ((idealLeValuationBound R).trans (morGt_2 grImpl s.1 1))
  have mvPolynomialBound_3 : 65536 ≤ F R := le_trans s.1 (by omega)
  replace l : F R ^ 18 ≤ b := (derivIdealSheafIterate_pow_le (by omega) (by omega)).trans ((morGt_2 grImpl mvPolynomialBound_3 1).trans ((powBoundInProof_1919 (k := 2) grImpl (by omega)).trans l))
  generalize F R = X at *
  have c : D.n ≤ X := s.2.1.1.trans (by omega)
  have x0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have B := mulSumProdUnivTwo (L := D.L) (y := D.y₀) ⟨c, fun i j k => (s.2.1.2 i j k).trans (by omega)⟩ (by omega) fun i => by
    obtain ⟨p, p1, p2, p3Impl, primrecGtPair⟩ := s.2.2 (i, ())
    have := (K.OptMemAlgebraicClosureIffTheory.denIsIntegral R (D.y₀ i) ⟨p, p1, p2, p3Impl, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ p).trans
      ((congrArg _ primrecGtPair).trans (map_zero _))⟩).1
    rw [Complex.norm_real] at this
    exact this.trans (by exact_mod_cast x1)
  have e : matrixInProof_4 β * matrixInProof_4 β⁻¹ = 1 := by rw [← mulIdentity_4, mul_nonsing_inv _ (isUnitDet_4 h'.1), matrixEqOne]
  have hm : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_4 β) := matrixIdentity_14 h'.1.2.2
  have ePImpl : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map Int.cast = 1 := (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans (by simp)
  have v : ∀ j, matrixInProof_4 β *ᵥ Pi.single j 1 ⬝ᵥ matrixInProof_17 D.L (matrixInProof_4 β *ᵥ D.y₀) *ᵥ matrixInProof_4 β *ᵥ Pi.single j 1 ≤ (X : ℝ) ^ 13 := fun j => by
    rw [matrixIdentity_720 hm e]; simpa using (le_abs_self _).trans (B j j)
  have comapIffValuation : ∀ (T : FlipCondition D.n ℝ) u, u ⬝ᵥ (Tᵀ * D.summableGtExp (valuationStrictBound D β D.y₀) * T) *ᵥ u = T *ᵥ u ⬝ᵥ matrixInProof_17 D.L (matrixInProof_4 β *ᵥ D.y₀) *ᵥ T *ᵥ u := fun T u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  obtain ⟨Z, hZImpl⟩ := subringMembership_19 h'.2
  have lo : ∀ i, 1 ≤ (X : ℝ) ^ 16 * χ i := fun i => by
    have t : ∀ j, ((P.1ᵀ * isKillingDistinct D.L ℤ * Z) i j : ℝ) = q * (P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_4 β *ᵥ Pi.single j 1) := fun j => by
      have : (Int.castRingHom ℝ).mapMatrix (P.1ᵀ * isKillingDistinct D.L ℤ * Z) = (q : ℝ) • ((P.1.map Int.cast)ᵀ * isKillingDistinct D.L ℝ * matrixInProof_4 β) := by
        rw [map_mul, map_mul, ← mul_smul_comm]
        exact congrArg _ (Matrix.ext fun a j => by simpa [matrixInProof_4] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ hZImpl a j))
      rw [← vecMul_transpose (P.1.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_one_dotProduct]
      exact congrFun₂ this i j
    obtain ⟨j, n⟩ : ∃ j, (P.1ᵀ * isKillingDistinct D.L ℤ * Z) i j ≠ 0 := by_contra fun z => by
      have : idealEqTop _ (P.1ᵀ * isKillingDistinct D.L ℤ * Z) = (algebraMapIffMul P)ᵀ * isKillingDistinct D.L ℚ * q • β := by rw [map_mul, map_mul, hZImpl]; rfl
      replace := congrArg det this
      rw [← RingHom.map_det, det_eq_zero_of_row_eq_zero i (not_exists_not.1 z), map_zero, det_mul, det_mul, det_transpose,
        ← Nat.cast_smul_eq_nsmul ℚ, det_smul] at this
      exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (P.isUnit.map (idealEqTop _))).ne_zero (detNeZero D.mem))
        (mul_ne_zero (by positivity) (isUnitDet_4 h'.1).ne_zero) this.symm
    have a := powLeMatrix_27 (connectedComponentIn_subset _ _ mLeN) (P.1.map Int.cast *ᵥ Pi.single i 1) (matrixInProof_4 β *ᵥ Pi.single j 1)
    have u : P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ matrixInProof_17 D.L (matrixInProof_4 β *ᵥ D.y₀) *ᵥ P.1.map Int.cast *ᵥ Pi.single i 1 ≤ X * χ i := by
      rw [← comapIffValuation, mulVec_single_one, single_one_dotProduct]
      exact (le_abs_self _).trans ((inv_mul_le_iff₀ x0).1 (one_div (X : ℝ) ▸ w2Impl i i))
    have o : (1 : ℝ) ≤ ((P.1ᵀ * isKillingDistinct D.L ℤ * Z) i j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs n)
    have := w1Impl i
    rw [t, mul_pow] at o
    exact o.trans ((mul_le_mul (pow_le_pow_left₀ q.cast_nonneg (Nat.cast_le.2 (by omega : q ≤ X)) 2) (a.trans (mul_le_mul u (v j)
      ((matrixPosDef (connectedComponentIn_subset _ _ mLeN)).posSemidef.dotProduct_mulVec_nonneg _) (by positivity))) (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
  have boundedDegreeRename_2 : Bd X 15 (P⁻¹.1.map Int.cast * matrixInProof_4 β) := fun i j => abs_le_of_sq_le_sq (by
    have := submoduleExpSym ((P⁻¹.1.map Int.cast * matrixInProof_4 β) *ᵥ Pi.single j 1)
    rw [comapIffValuation, mulVec_mulVec _ (P.1.map _), ← mul_assoc, ePImpl, one_mul, one_div, inv_mul_le_iff₀ x0, mulVec_single_one (_ * _)] at this
    have := ((Finset.single_le_sum (fun a _ => mul_nonneg (w1Impl a).le (sq_nonneg _)) (Finset.mem_univ i)).trans this).trans
      (mul_le_mul_of_nonneg_left (v j) x0.le)
    exact (le_mul_of_one_le_left (sq_nonneg _) (lo i)).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left this
      (by positivity)).trans_eq (by ring)))) (by positivity)
  intro i j
  have := (elimInProof_5 fun i j => (placeValuationIdentity i j).1).mul c boundedDegreeRename_2 i j
  rw [← mul_assoc, ePImpl, one_mul] at this
  have d : (β i j).den ≤ X := (Nat.le_of_dvd q0 (h'.2 i j)).trans (by omega)
  refine subringMono (castPosDenPos (d.trans (Nat.le_self_pow (by omega) X)) ?_) l
  have := matrixIdentity_5 (k := 1) (u := (β i j).den) (by rw [Nat.abs_cast, pow_one]; exact_mod_cast d) this
  rw [show ((β i j).den : ℝ) * matrixInProof_4 β i j = (β i j).num by rw [matrixInProof_4, map_apply]; exact_mod_cast Rat.den_mul_eq_num _] at this
  exact_mod_cast this

theorem powMemSubmodule_2 (q0 : 0 < q) (d0 : 0 < d) {B₀} (hA : idealEqTop _ B₀ = d • (isKillingDistinct D.L ℚ)⁻¹) (S : FlipCondition D.n ℚ → Prop) (s1 : S 1)
    (s2 : ∀ α, SubalgebraEndFilterRelData D q α → ∃ γ ∈ D.subMembership 3, S (algebraMapIffMul γ * α)) : ∃ 𝒜 : Fin (((3 * (d * q) ^ 2) ^ D.n) ^ D.n + 1) → FlipCondition D.n ℚ, 𝒜 0 = 1 ∧
      MatrixZModCondition (3 * (d * q) ^ 2) 𝒜 ∧ (∀ i, S (𝒜 i)) ∧ ∀ α, SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i := by
  have LatticeSubmoduleCondition := Nat.mul_pos d0 q0
  have k1Impl : ∀ α, SubalgebraEndFilterRelData D q α → (d * q) • α ∈ subringInProof_33 D.n ∧ (d * q) • α⁻¹ ∈ subringInProof_33 D.n := fun α h => by
    obtain ⟨B, e⟩ := subringMembership_19 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (subringMembership_19 h.2) d, B₀ * Bᵀ * isKillingDistinct D.L ℤ, ?_⟩
    rw [map_mul, map_mul, hA, show idealEqTop _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show idealEqTop _ (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (isKillingDistinct D.L ℚ)⁻¹ * αᵀ * isKillingDistinct D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, mulIdentity_509 h.1, nonsing_inv_mul _ (detNeZero D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : SubalgebraEndFilterRelData D q 1 := ⟨subsemiringDep_6, denDvdQ_2 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at LatticeSubmoduleCondition k1Impl
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (k1Impl α h).1
  choose r r1 r2 using fun t : FlipCondition D.n (ZMod (3 * Q ^ 2)) => show ∃ β, SubalgebraEndFilterRelData D q β ∧ ∀ α, SubalgebraEndFilterRelData D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, SubalgebraEndFilterRelData D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  choose! γ g1 g2 using s2
  have e : FlipCondition D.n (ZMod (3 * Q ^ 2)) ≃ Fin (((3 * Q ^ 2) ^ D.n) ^ D.n) :=
    Fintype.equivFinOfCardEq (α := Fin D.n → Fin D.n → ZMod (3 * Q ^ 2)) (by simp)
  have k2Impl : ∀ i, SubalgebraEndFilterRelData D q ((Fin.cons 1 fun i => algebraMapIffMul (γ (r (e.symm i))) * r (e.symm i) : Fin (_ + 1) → FlipCondition D.n ℚ) i) :=
    Fin.cases o fun i => subsemiringDepMulSmulComm q0 (r1 _) (g1 _ (r1 _))
  refine ⟨_, rfl, ⟨by positivity, ⟨Q, dvd_rfl, fun i => ⟨⟨(k2Impl i).1, denDvdQ_2 LatticeSubmoduleCondition (k1Impl _ (k2Impl i)).1⟩, subsemiringDep_3 (k2Impl i).1, denDvdQ_2 LatticeSubmoduleCondition (k1Impl _ (k2Impl i)).2⟩⟩,
    fun i γ g => ?_⟩, Fin.cases s1 fun i => g2 _ (r1 _), fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := valuationIdentity_10 (k2Impl i).1 (k1Impl _ (k2Impl i)).1 (k1Impl _ (k2Impl i)).2 dvd_rfl (zModEqOne g)
    obtain ⟨δ, b1Impl, b2Impl⟩ := ratLog (subsemiringDep_2 (subsemiringDep_2 (k2Impl i).1 (subsemiringDep_4 g)) (subsemiringDep_3 (k2Impl i).1)) s c
    exact ⟨δ, b1Impl, by rw [b2Impl, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 (k2Impl i).1)]⟩
  · obtain ⟨S, s, c⟩ := expSymIffSubring.1 (expSymIffCastRingHom.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := xEqY_4 LatticeSubmoduleCondition (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, b1Impl, b2Impl⟩ := ratLog (M := 3) (subsemiringDep_2 h.1 (subsemiringDep_3 b.1)) (mul_mem s (k1Impl β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (isUnitDet_4 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    refine ⟨δ * (γ β)⁻¹, mul_mem b1Impl (inv_mem (g1 β b)), ?_⟩
    rw [← mul_assoc, show algebraMapIffMul _ * algebraMapIffMul _ = algebraMapIffMul δ from (idealIdentityIdentity_2 _ _).symm.trans (by rw [inv_mul_cancel_right]; rfl), b2Impl,
      nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 b.1)]
theorem integrableOnGtRel : BindCondition := fun F grImpl smImpl D R b s l q matrixInProof_82 q0 => by
  replace l : F R ≤ b := (powBoundInProof_1919 (k := 1) grImpl (by omega)).trans l
  have r : 65536 ≤ R := s.1
  have c : ((isKillingDistinct D.L ℤ).det : ℚ) = (isKillingDistinct D.L ℚ).det := Int.cast_det _
  have n : (isKillingDistinct D.L ℤ).det ≠ 0 := fun z => detNeZero D.mem (by rw [← c, z, Int.cast_zero])
  have u : R ≤ F R := morGt_2 grImpl s.1 0
  obtain ⟨𝒜, h⟩ := powMemSubmodule_2 (B₀ := (isKillingDistinct D.L ℤ).det.sign • (isKillingDistinct D.L ℤ).adjugate) q0 (Int.natAbs_pos.2 n) (by
    rw [map_zsmul, RingHom.map_adjugate, inv_def, Ring.inverse_eq_inv', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_natCast,
      ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, c, mul_inv_cancel_right₀ (detNeZero D.mem), Int.cast_smul_eq_zsmul]; rfl) (subalgebraInProof_3 b)
    (fun i j => subringMono (castPosDenPos (b := 1) (by rw [one_apply]; split_ifs <;> simp) (by rw [one_apply]; split_ifs <;> simp))
      (by omega)) (smImpl D R b s l q matrixInProof_82 q0)
  refine ⟨_, _, 𝒜, le_trans ?_ ((morGt_2 grImpl s.1 9).trans l), h⟩
  have d : (isKillingDistinct D.L ℤ).det.natAbs ≤ D.n.factorial * (R ^ 4) ^ D.n := by
    have := det_le (A := isKillingDistinct D.L ℤ) (abv := .abs) (x := R ^ 4) fun i j => by
      have := bkImpl s.2.1 i j
      simp only [isKillingDistinct, of_apply, AbsoluteValue.abs_apply, Int.cast_id] at this ⊢
      exact_mod_cast this
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have t : ∀ k, finrankEqSubmodule (finrankEqSubmodule^[k] R) = finrankEqSubmodule^[k + 1] R := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have m : ∀ k {a b}, a ≤ finrankEqSubmodule^[k] R → b ≤ finrankEqSubmodule^[k] R → a * b ≤ finrankEqSubmodule^[k + 1] R := fun k _ _ a b => (mulLeMax a b).trans_eq (t k)
  have p : ∀ k {a b}, a ≤ finrankEqSubmodule^[k] R → b ≤ R → a ^ b ≤ finrankEqSubmodule^[k + 1] R := fun k _ _ a b =>
    (derivIdealSheafIterate_pow_le (a.trans (Nat.le_add_right _ _)) ((b.trans (xLePow_2 k R)).trans (Nat.le_add_right _ _))).trans_eq (t k)
  have a := m 5 (a := 3) (le_trans (by omega) (xLePow_2 _ R)) (p 4 (b := 2) (m 3 (d.trans (m 2 ((Nat.factorial_le (s.2.1.1.trans (xLePow_2 1 R))).trans
    ((isUnitFactorial _).trans_eq (t 1))) (p 1 (p 0 le_rfl (by omega)) s.2.1.1))) (matrixInProof_82.trans (xLePow_2 _ R))) (by omega))
  have a' := p 7 (p 6 a s.2.1.1) s.2.1.1
  replace a := a.trans (powBoundInProof_27 (l := 8) (by omega) R)
  exact (add_le_add a a').trans (le_trans (by nlinarith) ((idealLeValuationBound (finrankEqSubmodule^[8] R)).trans_eq (t 8)))

end PureShimuraBounds.Z.SupMonoMaxSizeTheory
