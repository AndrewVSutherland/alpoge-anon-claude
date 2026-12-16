import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.CommuteNegPow
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CommuteTraceTheory
open Matrix Finset Polynomial

variable {n n' n'' : Type} {T T' : ℕ}
def R (M : Matrix n n' ℚ) : Matrix n n' ℝ := M.map Rat.cast
def TrdegOverCondition (N : ℕ) (A : Matrix n n' ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
section
variable {A B : Matrix n n' ℚ}
theorem xEqY_34 (h : R A = R B) : A = B := Matrix.map_injective Rat.cast_injective h
@[simp] theorem addIdentity_337 : R (A + B) = R A + R B := Matrix.ext fun _ _ => Rat.cast_add _ _
@[simp] theorem subIdentity_105 : R (A - B) = R A - R B := Matrix.ext fun _ _ => Rat.cast_sub _ _
@[simp] theorem matrixCastNegEq : R (-A) = -R A := Matrix.ext fun _ _ => Rat.cast_neg _
@[simp] theorem matrixEqZero_22 : R (0 : Matrix n n' ℚ) = 0 := Matrix.ext fun _ _ => Rat.cast_zero
@[simp] theorem matrixCastMulEq_2 : R Aᵀ = (R A)ᵀ := rfl
@[simp] theorem matrixCastMulEq_3 (s : ℚ) : R (s • A) = (s : ℝ) • R A := Matrix.ext fun _ _ => Rat.cast_mul _ _
@[simp] theorem mulMemAdd_3 [Fintype n'] {B : Matrix n' n'' ℚ} : R (A * B) = R A * R B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem valuationIffMul : TrdegOverCondition T A ↔ ∃ q : ℕ, 0 < q ∧ q ≤ T ∧ ∀ i j, q * A i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, e⟩ => ⟨(A i j).num * k, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, e⟩ => ?_⟩
    rw [show A i j = Rat.divInt z q by rw [Rat.divInt_eq_div, e]; field_simp; rfl]
    exact Int.natCast_dvd_natCast.1 (Rat.den_dvd z q)
theorem subringIff_20 : TrdegOverCondition 1 A ↔ ∀ i j, A i j ∈ (⊥ : Subring ℚ) :=
  valuationIffMul.trans ⟨fun ⟨q, a, b, h⟩ => by simpa [le_antisymm b a] using h, fun h => ⟨1, one_pos, le_rfl, by simpa using h⟩⟩
theorem TrdegOverCondition.int (h : TrdegOverCondition 1 A) : ∃ Z : Matrix n n' ℤ, Z.map (algebraMap ℤ ℚ) = A := by
  choose z hz using fun i j => Subring.mem_bot.1 (subringIff_20.1 h i j)
  exact ⟨of z, Matrix.ext hz⟩
theorem algebraMapInProof_47 (Z : Matrix n n' ℤ) : TrdegOverCondition 1 (Z.map (algebraMap ℤ ℚ)) := subringIff_20.2 fun _ _ => intCast_mem _ _
theorem TrdegOverCondition.mono (h : TrdegOverCondition T A) (l : T ≤ T') : TrdegOverCondition T' A := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem TrdegOverCondition.evalEqSuccAbove (h : TrdegOverCondition T A) : TrdegOverCondition T Aᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem TrdegOverCondition.existsCharZeroIsAlgClosed (h : TrdegOverCondition T A) : TrdegOverCondition T (-A) := h
theorem TrdegOverCondition.submoduleMemSubring (h : TrdegOverCondition T A) : ∃ q : ℕ, 0 < q ∧ q ≤ T ∧ TrdegOverCondition 1 ((q : ℚ) • A) := (valuationIffMul.1 h).imp fun _ k => ⟨k.1, k.2.1, subringIff_20.2 k.2.2⟩
theorem TrdegOverCondition.add (h : TrdegOverCondition T A) (k : TrdegOverCondition T' B) : TrdegOverCondition (T * T') (A + B) := by
  obtain ⟨q, a, b, h⟩ := h
  obtain ⟨q', a', b', k⟩ := k
  exact ⟨q * q', mul_pos a a', Nat.mul_le_mul b b', fun i j => (Rat.add_den_dvd _ _).trans (mul_dvd_mul (h i j) (k i j))⟩
theorem TrdegOverCondition.mul [Fintype n'] {B : Matrix n' n'' ℚ} (h : TrdegOverCondition T A) (k : TrdegOverCondition T' B) : TrdegOverCondition (T * T') (A * B) := by
  obtain ⟨q, a, b, h⟩ := valuationIffMul.1 h
  obtain ⟨q', a', b', k⟩ := valuationIffMul.1 k
  refine valuationIffMul.2 ⟨q * q', mul_pos a a', Nat.mul_le_mul b b', fun i j => ?_⟩
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (q : ℚ) _ _ _ ▸ mul_mem (h i l) (k l j)
theorem natAbsNatAbsPos_2 {r : ℤ} (tendstoGtAtTop : r ≠ 0) (l : |r| ≤ T) (h : TrdegOverCondition 1 ((r : ℚ) • A)) : TrdegOverCondition T A :=
  valuationIffMul.2 ⟨r.natAbs, Int.natAbs_pos.2 tendstoGtAtTop, by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l, fun i j => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (r : ℚ) with e | e <;> rw [e]
    exacts [subringIff_20.1 h i j, by rw [neg_mul]; exact neg_mem (subringIff_20.1 h i j)]⟩
end
variable [Fintype n] [DecidableEq n] {a π ψ H : Matrix n n ℚ} {Q j : Matrix n n ℝ}
omit [Fintype n] in
@[simp] theorem matrixEqOne_45 : R (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
@[simp] theorem succPowSucc_5 (k : ℕ) : R (a ^ k) = R a ^ k := map_pow (Rat.castHom ℝ).mapMatrix a k
omit [DecidableEq n] in
theorem traceIdentity_17 : (R a).trace = a.trace := by simp [R, trace]
theorem aevalIdentity_362 (p : ℚ[X]) : R (aeval a p) = aeval (R a) (p.map (algebraMap ℚ ℝ)) :=
  (aeval_algHom_apply (Algebra.ofId ℚ ℝ).mapMatrix a p).symm.trans (aeval_map_algebraMap ℝ _ p).symm
omit [DecidableEq n] in
theorem castAddInProof_2.R {M M' : Matrix n n ℚ} (h : castAddInProof_2 ψ M M') : castAddInProof_2 (R ψ) (R M) (R M') := by simpa [castAddInProof_2] using congrArg CommuteTraceTheory.R h
omit [Fintype n] in
theorem matrixInProof_243 : TrdegOverCondition 1 (1 : Matrix n n ℚ) := subringIff_20.2 fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem TrdegOverCondition.pow (h : TrdegOverCondition 1 a) (k : ℕ) : TrdegOverCondition 1 (a ^ k) := by
  induction k with
  | zero => exact matrixInProof_243
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem TrdegOverCondition.fderivIdentity {Γ Γ' : Matrix n n ℚ} (h : TrdegOverCondition T Γ) (e : Γ * Γ' = 1) (b : ∀ i j, |Γ i j| ≤ T) (f : (Fintype.card n).factorial ≤ T) :
    TrdegOverCondition (T ^ (2 * Fintype.card n + 2)) Γ' ∧ ∀ i j, |Γ' i j| ≤ (T ^ (2 * Fintype.card n + 2) : ℕ) := by
  obtain ⟨q, q0, inrInProof, h⟩ := h.submoduleMemSubring
  obtain ⟨Z, hZImpl⟩ := h.int
  have T1 : (1 : ℤ) ≤ T := by exact_mod_cast q0.trans_le inrInProof
  have z : ∀ i j, |Z i j| ≤ T ^ 2 := fun i j => by
    have : |(Z i j : ℚ)| ≤ T * T := by
      rw [show (Z i j : ℚ) = q * Γ i j from congrFun₂ hZImpl i j, abs_mul, Nat.abs_cast]; gcongr; exact b i j
    rw [sq]; exact_mod_cast this
  have dl : ∀ W : Matrix n n ℤ, (∀ i j, |W i j| ≤ T ^ 2) → |W.det| ≤ T ^ (2 * Fintype.card n + 1) := fun W w =>
    (det_le (abv := AbsoluteValue.abs) w).trans (by rw [nsmul_eq_mul, pow_succ' _ (2 * _), pow_mul]; gcongr)
  have k : (Z.det : ℚ) • Γ' = (q : ℚ) • Z.adjugate.map (algebraMap ℤ ℚ) := by
    have := congrArg (fun W => W.map (algebraMap ℤ ℚ) * Γ') Z.adjugate_mul
    simp only [Matrix.map_mul, hZImpl, mul_smul_comm, smul_mul_assoc, mul_assoc, e, mul_one] at this
    rw [this, show (Z.det • (1 : Matrix n n ℤ)).map (algebraMap ℤ ℚ) = (Z.det : ℚ) • 1 from Matrix.ext fun i j => by
      rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]; split_ifs <;> simp, smul_mul_assoc, one_mul]
  have d0 : Z.det ≠ 0 := fun d => (isUnit_det_of_right_inverse e).ne_zero (by
    have := (algebraMap ℤ ℚ).map_det Z
    rw [d, map_zero, RingHom.mapMatrix_apply, hZImpl, det_smul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by positivity))
  refine ⟨natAbsNatAbsPos_2 d0 ((dl Z z).trans (by push_cast; exact pow_le_pow_right₀ T1 (by omega))) (k ▸ subringIff_20.2 fun i j =>
    mul_mem (natCast_mem _ q) (intCast_mem _ _)), fun i j => ?_⟩
  have a1 : |(Z.adjugate i j : ℚ)| ≤ T ^ (2 * Fintype.card n + 1) := by
    rw [adjugate_apply]
    exact_mod_cast dl _ fun r s => by
      rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [one_le_pow₀ T1, by positivity, z r s]
  have a2 : (1 : ℚ) ≤ |(Z.det : ℚ)| := by exact_mod_cast Int.one_le_abs d0
  refine (le_mul_of_one_le_left (abs_nonneg _) a2).trans ?_
  rw [← abs_mul, show (Z.det : ℚ) * Γ' i j = q * Z.adjugate i j from congrFun₂ k i j, abs_mul, Nat.abs_cast, Nat.cast_pow, pow_succ' _ (_ + 1)]
  gcongr
theorem finrankLeMinpoly (h : π * π = π) : π.trace = π.rank :=
  (trace_toLin'_eq π).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul π π).symm.trans (congrArg _ h))).trace

theorem bMemV (h : π.rank = 0) : π = 0 := mEqZero_2 fun x => (Submodule.finrank_eq_zero.1 h).le ⟨x, rfl⟩

abbrev ringHomEqSupport (a : Matrix n n ℚ) : ℕ := (minpoly ℚ a).natDegree
def matrixInProof_383 (a : Matrix n n ℚ) (v : n → ℚ) : Matrix n (Fin (ringHomEqSupport a)) ℚ := of fun i k => (a ^ k.1 *ᵥ v) i
theorem matrixEqAeval_9 (v : n → ℚ) {p : ℚ[X]} (h : p.natDegree < ringHomEqSupport a) : matrixInProof_383 a v *ᵥ (fun k => p.coeff k) = aeval a p *ᵥ v := by
  rw [aeval_eq_sum_range' h, sum_range, sum_mulVec]
  ext i
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  exact sum_congr (s₁ := univ) rfl fun (k : Fin (ringHomEqSupport a)) _ => mul_comm ((a ^ k.1 *ᵥ v) i) (p.coeff k)
variable (ir : Irreducible (minpoly ℚ a))
include ir
theorem comp (h : TrdegOverCondition 1 a) : ∃ C : Matrix (Fin (ringHomEqSupport a)) (Fin (ringHomEqSupport a)) ℚ, TrdegOverCondition 1 C ∧ ∀ v, a * matrixInProof_383 a v = matrixInProof_383 a v * C := by
  obtain ⟨Z, rfl⟩ := h.int
  have m := minpoly.monic (Matrix.isIntegral (Z.map (algebraMap ℤ ℚ)))
  obtain ⟨g, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ Z.charpoly_monic ((minpoly_dvd_charpoly _).trans (charpoly_map Z _).dvd)
  rw [m.leadingCoeff, map_one, mul_one] at e
  refine ⟨of fun k l => (X ^ (l.1 + 1) %ₘ minpoly ℚ (Z.map (algebraMap ℤ ℚ))).coeff k, subringIff_20.2 fun k l => ?_, fun v => Matrix.ext fun i l => ?_⟩
  · have := map_modByMonic (p := X ^ (l.1 + 1)) (algebraMap ℤ ℚ) (monic_of_injective Int.cast_injective (e ▸ m))
    rw [e, Polynomial.map_pow, map_X] at this
    rw [of_apply, ← this, coeff_map]
    exact intCast_mem _ _
  · refine .trans ?_ (congrFun (matrixEqAeval_9 v (natDegree_modByMonic_lt _ m ir.ne_one)) i).symm
    rw [minpoly.aeval_modByMonic_minpoly, map_pow, aeval_X, pow_succ', ← mulVec_mulVec]; rfl
theorem mulIdentity_41 (i : π * π = π) (c : a * π = π * a) {v : n → ℚ} (v0 : v ≠ 0) (e : π *ᵥ v = v) :
    ∃ Y : Matrix (Fin (ringHomEqSupport a)) n ℚ, Y * matrixInProof_383 a v = 1 ∧ ringHomEqSupport a ≤ π.rank ∧ (π.rank ≤ ringHomEqSupport a → matrixInProof_383 a v * Y = π) := by
  obtain ⟨g, hg⟩ := (toLin' (matrixInProof_383 a v)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x z => by_contra fun x0 => by
    have l := ofFn_natDegree_lt ir.natDegree_pos x
    obtain ⟨r, s, b⟩ := ir.coprime_iff_not_dvd.2 (not_dvd_of_natDegree_lt (mt (fun k => injective_ofFn _ (k.trans (map_zero _).symm)) x0) l)
    have k := matrixEqAeval_9 v l
    rw [show (fun k : Fin _ => _) = x from funext fun k => ofFn_coeff_eq_val_of_lt x k.2, show _ *ᵥ x = 0 from z] at k
    refine v0 ?_
    rw [← one_mulVec v, ← map_one (aeval (R := ℚ) a), ← b, map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, ← mulVec_mulVec, ← k,
      mulVec_zero])
  have y : LinearMap.toMatrix' g * matrixInProof_383 a v = 1 := by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hg
  have k : π * matrixInProof_383 a v = matrixInProof_383 a v := Matrix.ext fun i l => congrFun (show π *ᵥ a ^ l.1 *ᵥ v = a ^ l.1 *ᵥ v by
    rw [mulVec_mulVec, ← (Commute.pow_left c l).eq, ← mulVec_mulVec, e]) i
  generalize matrixInProof_383 a v = K, LinearMap.toMatrix' g = Y at *
  have t := finrankLeMinpoly (π := π - K * (Y * π)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc π K, ← Matrix.mul_assoc Y K, i, k, y, Matrix.one_mul]; simp)
  rw [trace_sub, trace_mul_comm, Matrix.mul_assoc, k, y, trace_one, Fintype.card_fin, finrankLeMinpoly i, sub_eq_iff_eq_add] at t
  norm_cast at t
  exact ⟨Y * π, by rw [Matrix.mul_assoc, k, y], by omega, fun l => (sub_eq_zero.1 (bMemV (by omega))).symm⟩
omit ir
theorem polynomialIff (h : RangeIsAlgClosedCondition Q) (s : castAddInProof_2 Q (R H) (R H)) (d : TrdegOverCondition 1 H) (T1 : 1 ≤ T) (t : (R H * R H).trace ≤ T ^ 2) :
    ∃ p : ℚ[X], H * (1 - aeval H p * H) = 0 ∧ TrdegOverCondition ((T * 2) ^ Fintype.card n) (1 - aeval H p * H) := by
  obtain ⟨Z, rfl⟩ := d.int
  obtain ⟨r, e, tendstoGtAtTop⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ Z.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at e tendstoGtAtTop
  rw [X_dvd_iff] at tendstoGtAtTop
  have b := h.charPIsLocalRing_2 s (Nat.one_le_cast.2 T1) t (0 + rootMultiplicity 0 Z.charpoly)
  generalize rootMultiplicity 0 Z.charpoly = k at e b
  rw [show R (Z.map (algebraMap ℤ ℚ)) = Z.map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _, charpoly_map, coeff_map, e, coeff_X_pow_mul] at b
  have z := congrArg (fun W => R (W.map (algebraMap ℤ ℚ))) Z.aeval_self_charpoly
  simp only [e, map_mul, map_pow, aeval_X, Matrix.map_mul, Matrix.map_pow, mulMemAdd_3, succPowSucc_5, Matrix.map_zero _ (map_zero _), matrixEqZero_22] at z
  have q0 : (r.coeff 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 tendstoGtAtTop
  have f : (r.coeff 0 : ℚ) • (1 - aeval (Z.map (algebraMap ℤ ℚ)) (-(r.coeff 0 : ℚ)⁻¹ • r.divX.map (algebraMap ℤ ℚ)) * Z.map (algebraMap ℤ ℚ)) =
      (aeval Z r).map (algebraMap ℤ ℚ) := by
    refine .trans ?_ (aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix Z r)
    conv_rhs => rw [← r.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul ℚ]
    rw [map_smul, aeval_map_algebraMap, smul_sub, smul_mul_assoc, smul_smul, mul_neg, mul_inv_cancel₀ q0, neg_one_smul, sub_neg_eq_add, add_comm]
    rfl
  refine ⟨_, smul_right_injective _ q0 ?_, natAbsNatAbsPos_2 tendstoGtAtTop (by exact_mod_cast (show |((r.coeff 0 : ℤ) : ℝ)| ≤ _ from b)) (f ▸ algebraMapInProof_47 _)⟩
  show _ • _ = _ • _
  rw [← mul_smul_comm, f, smul_zero]
  exact xEqY_34 (by simpa using h.aevalElim s k z)
end PureShimura.FixedLocusForms.CommuteTraceTheory
