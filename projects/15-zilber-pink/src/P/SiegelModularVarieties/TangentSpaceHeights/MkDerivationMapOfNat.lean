import P.SiegelModularVarieties.TangentSpaceHeights.IdealValuationSubringCondition
import P.SiegelThetaBounds.IntegralClosureBounds.PowRightCommDiffContOnCl
set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.H
open SiegelModularVarieties OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower)
namespace MatrixPosDefCondition_4
variable {σ κ : Type} {a b : ℕ} {f f' : MvPolynomial σ ℚ}
theorem mk' {P : MvPolynomial σ ℤ} {D c : ℕ} {B : ℝ} (e : map (Int.castRingHom ℚ) P = 2 ^ a * f) (h : IntegralClosureBounds.submoduleInProof_10 P D B)
    (hD : D ≤ a + c) (hB : 2 ^ c * B ≤ 4 ^ (a + c)) : MatrixPosDefCondition_4 (a + c) f :=
  ⟨2 ^ c * P, by rw [map_mul, map_pow, map_ofNat, e]; ring, fun t ρ h1 h2 => by
    rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (h t ρ h1 h2) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hB (pow_le_pow_right₀ h1 hD) (by positivity) (by positivity)⟩
theorem mono (h : MatrixPosDefCondition_4 a f) (l : a ≤ b) : MatrixPosDefCondition_4 b f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨P, e, h⟩ := h
  exact mk' e h l (by rw [pow_add, mul_comm]; gcongr; norm_num)
theorem mul (h : MatrixPosDefCondition_4 a f) (h' : MatrixPosDefCondition_4 b f') : MatrixPosDefCondition_4 (a + b) (f * f') := by
  obtain ⟨P, e, h⟩ := h
  obtain ⟨P', e', h'⟩ := h'
  refine ⟨P * P', by rw [map_mul, e, e']; ring, fun t ρ h1 h2 => ?_⟩
  rw [map_mul, norm_mul]
  exact (mul_le_mul (h t ρ h1 h2) (h' t ρ h1 h2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem add (h : MatrixPosDefCondition_4 a f) (h' : MatrixPosDefCondition_4 a f') : MatrixPosDefCondition_4 (a + 1) (f + f') := by
  obtain ⟨P, e, h⟩ := h
  obtain ⟨P', e', h'⟩ := h'
  refine mk' (P := P + P') (B := 2 * 4 ^ a) (by rw [map_add, e, e', mul_add]) (fun t ρ h1 h2 => ?_) (Nat.le_succ a)
    (le_of_eq (by ring))
  rw [map_add]
  exact (norm_add_le_of_le (h t ρ h1 h2) (h' t ρ h1 h2)).trans_eq (by ring)
theorem existsCharZeroIsAlgClosed (h : MatrixPosDefCondition_4 a f) : MatrixPosDefCondition_4 a (-f) :=
  let ⟨P, e, h⟩ := h
  ⟨-P, by rw [map_neg, e, mul_neg], fun t ρ h1 h2 => by rw [map_neg, norm_neg]; exact h t ρ h1 h2⟩
theorem intermediateFieldGt (h : MatrixPosDefCondition_4 a f) (h' : MatrixPosDefCondition_4 a f') : MatrixPosDefCondition_4 (a + 1) (f - f') := sub_eq_add_neg f f' ▸ h.add h'.existsCharZeroIsAlgClosed
theorem subringLinearMap {P : MvPolynomial σ ℤ} (h : IntegralClosureBounds.submoduleInProof_10 P a (2 ^ a)) : MatrixPosDefCondition_4 a (map (Int.castRingHom ℚ) P) := by
  simpa using mk' (a := 0) (c := a) (f := map (Int.castRingHom ℚ) P) (by simp) h (by simp)
    (le_of_eq (by rw [← mul_pow]; norm_num))
theorem existsArithmeticAbelianHeights (i : σ) : MatrixPosDefCondition_4 1 (X i : MvPolynomial σ ℚ) := by
  simpa using subringLinearMap (a := 1) (P := X i) fun t ρ h1 h2 => by
    rw [aeval_X]; linarith [h2 i]
theorem int {n : ℤ} (h : n.natAbs ≤ a) : MatrixPosDefCondition_4 a (n : MvPolynomial σ ℚ) := by
  simpa using subringLinearMap (σ := σ) (a := a) (P := n) fun t ρ h1 _ => by
    rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact le_trans (by exact_mod_cast h.trans Nat.lt_two_pow_self.le) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
theorem aevalIff : MatrixPosDefCondition_4 a (0 : MvPolynomial σ ℚ) := by simpa using int (σ := σ) (n := 0) (Nat.zero_le a)
theorem mulMemOfReal (n : ℕ) : MatrixPosDefCondition_4 n (C (2 ^ n)⁻¹ : MvPolynomial σ ℚ) := ⟨1, by
    rw [map_one, ← map_ofNat C 2, ← map_pow, ← map_mul, mul_inv_cancel₀ (by positivity), map_one], fun t ρ h1 _ => by
    rw [map_one, norm_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ h1)⟩
theorem ackMembership : MatrixPosDefCondition_4 0 (1 : MvPolynomial σ ℚ) := by simpa using mulMemOfReal (σ := σ) 0
theorem pderivEqTotalDegree (h : MatrixPosDefCondition_4 a f) (i : σ) : MatrixPosDefCondition_4 (2 * a) (pderiv i f) := by
  obtain ⟨P, e, h⟩ := h
  rw [two_mul]
  refine mk' (P := pderiv i P) ?_ ((IntegralClosureBounds.subgroupInProof_6.p3Impl σ P a _ i).1 h) (Nat.le_add_right a a) (le_of_eq (by
    rw [← mul_assoc, ← mul_pow, pow_add]; norm_num))
  rw [← pderiv_map, e, ← map_ofNat C 2, ← map_pow, pderiv_C_mul]
theorem supportEqAlgebraMap {τ : Type} (h : MatrixPosDefCondition_4 a f) (e : σ → τ) : MatrixPosDefCondition_4 a (rename e f) :=
  let ⟨P, x, h⟩ := h
  ⟨rename e P, by rw [map_rename, x, map_mul, map_pow, map_ofNat], fun t ρ h1 h2 => by
    rw [aeval_rename]; exact h _ ρ h1 fun _ => h2 _⟩
theorem mprInProof {t : Finset κ} {F : κ → MvPolynomial σ ℚ} (h : ∀ i ∈ t, MatrixPosDefCondition_4 a (F i)) : MatrixPosDefCondition_4 (a + t.card) (∑ i ∈ t, F i) := by
  induction t using Finset.cons_induction with
  | empty => exact aevalIff
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((h i (Finset.mem_cons_self ..)).mono le_self_add).add (ih fun j x => h j (Finset.mem_cons_of_mem x))
theorem inlMemInr {t : Finset κ} {F : κ → MvPolynomial σ ℚ} (h : ∀ i ∈ t, MatrixPosDefCondition_4 a (F i)) : MatrixPosDefCondition_4 (a * t.card) (∏ i ∈ t, F i) := by
  induction t using Finset.cons_induction with
  | empty => exact ackMembership
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, mul_add_one, add_comm]
    exact (h i (Finset.mem_cons_self ..)).mul (ih fun j x => h j (Finset.mem_cons_of_mem x))
theorem pow (h : MatrixPosDefCondition_4 a f) (n : ℕ) : MatrixPosDefCondition_4 (a * n) (f ^ n) := by
  simpa using inlMemInr (t := Finset.range n) fun _ _ => h
theorem aevalEqPolynomial [Fintype σ] {D : σ → MvPolynomial σ ℚ} (h : MatrixPosDefCondition_4 a f) (hD : ∀ j, MatrixPosDefCondition_4 b (D j)) :
    MatrixPosDefCondition_4 (2 * a + b + Fintype.card σ) (mkDerivation ℚ D f) := by
  classical
  have : ∀ f : MvPolynomial σ ℚ, mkDerivation ℚ D f = ∑ j, pderiv j f * D j := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q x y => simp only [map_add, x, y, add_mul, Finset.sum_add_distrib]
    | mul_X p j x =>
      simp [x, mkDerivation_X, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  exact this f ▸ mprInProof fun j _ => (h.pderivEqTotalDegree j).mul (hD j)
end MatrixPosDefCondition_4

theorem subalgebraInProof_78 : ContainsSpecialLinearAevalIdentity_2 := fun _ _ _ _ _ => ⟨MatrixPosDefCondition_4.mono, MatrixPosDefCondition_4.mul, fun h h' => ⟨h.add h', h.intermediateFieldGt h'⟩, fun i => ⟨MatrixPosDefCondition_4.existsArithmeticAbelianHeights i, fun h => h.pderivEqTotalDegree i⟩,
  fun _ => MatrixPosDefCondition_4.int, by simpa using MatrixPosDefCondition_4.mulMemOfReal 1, fun _ e h => h.supportEqAlgebraMap e, fun _ _ _ h => ⟨MatrixPosDefCondition_4.mprInProof h, MatrixPosDefCondition_4.inlMemInr h⟩, fun _ => MatrixPosDefCondition_4.subringLinearMap⟩

theorem algebraMapLePow_2 : CharZeroAbsoluteValueCondition_13 := by
  classical
  rintro σ k _ _ _ v E N x f hN hc ⟨P, e, h⟩ u h2 hx
  obtain ⟨d, c⟩ := IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 σ P N _ h
  have subalgebraInProof_4 : 0 ≤ E := zero_le_one.trans u.1
  have dg : ∀ μ ∈ P.support, ∑ i, μ i ≤ N := fun μ m => (Finsupp.degree_eq_sum μ).symm.trans_le ((le_totalDegree m).trans d)
  have cs : P.support.card ≤ (N + 1) ^ N := by
    refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : σ => Finset.range (N + 1)) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
      (fun μ m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (dg μ m)))))
      DFunLike.coe_injective.injOn).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range]
    exact Nat.pow_le_pow_right (Nat.succ_pos N) hc
  have valuationLeOne : ∀ n : ℤ, v n ≤ E ^ n.natAbs := fun n => by
    have := u.mprInProof (Finset.range n.natAbs) (fun _ => 1) zero_le_one fun _ _ => v.map_one.le
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using this
  have e' : aeval x f = 2⁻¹ ^ N * aeval x P := by
    rw [← aeval_map_algebraMap ℚ x P, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, e, map_mul, map_pow, map_ofNat,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  have b : v (aeval x P) ≤ E ^ P.support.card * (E ^ 4 ^ N * E ^ N) := by
    rw [aeval_def, eval₂_eq']
    refine u.mprInProof _ _ (by positivity) fun μ m => ?_
    rw [map_mul, map_prod]
    refine mul_le_mul ((valuationLeOne _).trans (pow_le_pow_right₀ u.1 ?_)) ((Finset.prod_le_prod₀ (fun _ _ => v.nonneg _)
      fun i _ => (map_pow v _ _).trans_le (pow_le_pow_left₀ (v.nonneg _) (hx i) _)).trans ?_)
      (Finset.prod_nonneg fun _ _ => v.nonneg _) (by positivity)
    · have := c μ
      rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ u.1 (dg μ m)
  rw [e', map_mul, map_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h2 N) b (v.nonneg _) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  refine pow_le_pow_right₀ u.1 (le_trans ?_ ((Nat.mul_le_mul_right _ (le_trans (by norm_num : 4 ≤ 65536) (hN.mapDomainEqDegree 2))).trans
    (SiegelOptimalBounds.idealLeValuationBound (hN.mapDomainEqDegree 2))))
  have a1 : (N + 1) ^ N ≤ iteratedTower 2 N := (Nat.pow_le_pow_left Nat.lt_two_pow_self N).trans
    ((pow_mul 2 N N).symm.trans_le (Nat.pow_le_pow_right two_pos (SiegelOptimalBounds.idealLeValuationBound hN)))
  have a2 : 4 ^ N ≤ (N + 1) ^ N := Nat.pow_le_pow_left (le_trans (by norm_num) (hN.trans (Nat.le_succ N))) N
  have a3 := SiegelOptimalBounds.xBound 2 N
  omega
end MixedSiegelBounds.H
