import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.CommuteMapJ
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CommuteTraceTheory
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {W d : ℕ} {a ψ e e' π π' s s' : Matrix n n ℚ}
  {χ : Matrix n' n' ℚ} {Q j : Matrix n n ℝ} {U U' : Matrix n' n' ℝ}
def PostCarrier (W : ℕ) (ψ e e' : Matrix n n ℚ) (χ : Matrix n' n' ℚ) (j : Matrix n n ℝ) (U U' : Matrix n' n' ℝ) : Prop :=
  ∃ φ φ' : Matrix (n ⊕ n') (n ⊕ n') ℚ, TrdegOverCondition W φ ∧ φ' * φ = fromBlocks e 0 0 1 ∧ φ = fromBlocks e' 0 0 1 * φ * fromBlocks e 0 0 1 ∧
    R φ * fromBlocks j 0 0 U = fromBlocks j 0 0 U' * R φ ∧ ((fromBlocks ψ 0 0 χ)⁻¹ * φᵀ * fromBlocks ψ 0 0 χ * φ).trace ≤ W
theorem matrixAckMembership (u : IsUnit ψ.det) (u' : IsUnit χ.det) (IsOpenConvexCondition : 2 ≤ W) {A A' : Matrix n n ℚ} {B B' : Matrix n n' ℚ} {C C' : Matrix n' n ℚ}
    {D D' : Matrix n' n' ℚ} (uniformPointsSucc : TrdegOverCondition W A) (dbImpl : TrdegOverCondition W B) (supportEqUpdate : TrdegOverCondition W C) (ddImpl : TrdegOverCondition W D)
    (i : A' * A + B' * C = e ∧ A' * B + B' * D = 0 ∧ C' * A + D' * C = 0 ∧ C' * B + D' * D = 1) (p : e' * A * e = A ∧ e' * B = B ∧ C * e = C)
    (r : R A * j = j * R A ∧ R B * U = j * R B ∧ R C * j = U' * R C ∧ R D * U = U' * R D) (ta : (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ W)
    (tb : (χ⁻¹ * Bᵀ * ψ * B).trace ≤ W) (algebraMapIdentity_3 : (ψ⁻¹ * Cᵀ * χ * C).trace ≤ W) (aevalLeMul : (χ⁻¹ * Dᵀ * χ * D).trace ≤ W) :
    PostCarrier (W ^ 4) ψ e e' χ j U U' := by
  refine ⟨fromBlocks A B C D, fromBlocks A' B' C' D', ?_, by simp [fromBlocks_multiply, i], by simp [fromBlocks_multiply, p],
    by rw [show R (fromBlocks A B C D) = fromBlocks (R A) (R B) (R C) (R D) from fromBlocks_map ..]; simp [fromBlocks_multiply, r], ?_⟩
  · obtain ⟨⟨a, a0, a1, a2⟩, ⟨b, b0Impl, b1Impl, b2Impl⟩, ⟨c, c0, c1, c2⟩, ⟨d, d0, d1, d2⟩⟩ := And.intro uniformPointsSucc (And.intro dbImpl (And.intro supportEqUpdate ddImpl))
    refine ⟨a * b * (c * d), by positivity, (show _ ≤ W * W * (W * W) by gcongr).trans_eq (by ring), ?_⟩
    rintro (i | i) (j | j)
    exacts [((a2 i j).mul_right _).mul_right _, ((b2Impl i j).mul_left _).mul_right _, ((c2 i j).mul_right _).mul_left _, ((d2 i j).mul_left _).mul_left _]
  have t : ∀ (A : Matrix n n ℚ) B C (D : Matrix n' n' ℚ), (fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ => by
    simp [trace, Fintype.sum_sum_type]
  have w : (2 : ℚ) ≤ W := by exact_mod_cast IsOpenConvexCondition
  rw [inv_eq_left_inv (B := fromBlocks ψ⁻¹ 0 0 χ⁻¹) (by simp [fromBlocks_multiply, nonsing_inv_mul _ u, nonsing_inv_mul _ u']), fromBlocks_transpose]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, t, trace_add, Nat.cast_pow]
  nlinarith [mul_le_mul w w zero_le_two (by linarith), sq_nonneg (W * W - 4 : ℚ)]
omit [DecidableEq n] in
theorem traceDivisibility {s s' P E E' z : Matrix n n ℝ} (a : s * P = E) (b : P * s' = E') (c : P * E = P) (c' : E' * P = P) (m : z * P = P * z) :
    (z * E).trace = (z * E').trace := by
  rw [show z * E = z * E * s' * P by rw [mul_assoc z, mul_assoc z, ← a, mul_assoc s, b, mul_assoc s, c'], trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← m, mul_assoc z, c, mul_assoc, b]
theorem addSubgroupInProof.mulIdentity_5 {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ} (x : addSubgroupInProof W ψ π K Y) : π * K = K ∧ Y * π = Y := by
  rw [← x.grpOverEqSpan, Matrix.mul_assoc, ← Matrix.mul_assoc Y, x.elimAddCases_2]; simp

theorem sMemEval [NeZero d] {B T : ℕ} {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (subIffAsIdeal : submoduleMatrix_23 (R C)) (hG : RangeIsAlgClosedCondition G) (b : castAddInProof_2 G (R C) (-R C))
    (k : ψᵀ = -ψ) (u : IsUnit ψ.det) (u' : IsUnit χ.det) (IsOpenConvexCondition : 2 ≤ W) (P P' : ℝ[X]) {σ τ : Matrix n' (Fin d) ℚ} {σ' τ' : Matrix (Fin d) n' ℚ}
    (m : addSubgroupInProof W χ 1 σ σ') (m' : addSubgroupInProof W χ 1 τ τ') (l1 : 4 * Fintype.card n ≤ T) (l2Impl : B * B ≤ T) (T1 : 1 ≤ T) (expLeNorm : T ≤ W) (logLeMul : d ≤ W)
    (addBound_3 : Fintype.card n' ≤ W) (h : RangeIsAlgClosedCondition Q) (sj : castAddInProof_2 (R ψ) j (-j)) (x : idealMvPolynomial_6 ψ a Q j B e) (x' : idealMvPolynomial_6 ψ a Q j B e')
    (ln : ∀ π, idealMvPolynomial_6 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π → 0 < π.rank → π.rank ≤ d → ∃ (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ)
      (t : Matrix (Fin d) (Fin d) ℝ), addSubgroupInProof W ψ π K Y ∧ a * K = K * C ∧
      Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y) (r : e.rank = e'.rank) (r' : e.rank ≤ (e' * e).rank + d)
    (ty : (U = U' ∧ ∀ k : ℕ, (R (a ^ k * (e - e')) * j).trace = 0) ∨ (e' * e).rank < e.rank ∧
      (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = aeval (R a) P' *ᵥ v) ∧ ∀ v, R e' *ᵥ v = v → R e *ᵥ v = 0 → j *ᵥ v = aeval (R a) P *ᵥ v)
    (hU : U = R σ * aeval (R C) P * R σ') (hU' : U' = R τ * aeval (R C) P' * R τ') : PostCarrier ((W ^ 5) ^ 4) ψ e e' χ j U U' := by
  obtain ⟨π, s, p0, p1, p2, p3Impl, -, primrecGt, -, baseInProof, -⟩ := degreeOfEqMinpoly h k ((isUnit_iff_isUnit_det ψ).2 u) sj x x' T1 l1 l2Impl
  obtain ⟨π', s', q0, q1Impl, q2Impl, q3Impl, q4Impl, -, q6, -, matrixGt_5⟩ := degreeOfEqMinpoly h k ((isUnit_iff_isUnit_det ψ).2 u) sj x' x T1 l1 l2Impl
  have w : (2 : ℚ) ≤ W := by exact_mod_cast IsOpenConvexCondition
  have w1Impl : W ≤ W ^ 5 := Nat.le_self_pow (by omega) W
  have submoduleExpSym : W * (W * W) ≤ W ^ 5 := (by ring : _ = W ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have w2Impl : W * W ≤ W ^ 5 := (Nat.le_mul_of_pos_left _ (by omega)).trans submoduleExpSym
  have submoduleInProof_20 : (W + d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by
    push_cast
    calc _ ≤ (W ^ 4 + W * (W * (W * W)) : ℚ) := by gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = 2 * W ^ 4 := by ring
      _ ≤ _ := by rw [pow_succ' _ 4]; gcongr
  have derivationSubmodule := (x'.d.mul x.d).mono (l2Impl.trans expLeNorm)
  have d0 : ∀ {a b : Type}, TrdegOverCondition (W ^ 5) (0 : Matrix a b ℚ) := (subringIff_20.2 fun _ _ => zero_mem _).mono (by omega)
  have depInProof_5 : ψ⁻¹ * (e' * e)ᵀ * ψ = e * e' := by rw [mul_assoc, x'.s.mul x.s, nonsing_inv_mul_cancel_left _ _ u]
  have evalIff_6 : (ψ⁻¹ * (e' * e)ᵀ * ψ * (e' * e)).trace ≤ W := by
    have := (traceLeCard h (x.sNeMass h k sj) (x'.sNeMass h k sj) (mulMemAdd_3.symm.trans (congrArg R x.i)) (mulMemAdd_3.symm.trans (congrArg R x'.i))).1
    rw [← mulMemAdd_3, traceIdentity_17] at this
    rw [depInProof_5, ← mul_assoc, mul_assoc e, x'.i, trace_mul_cycle, x.i]
    exact (by exact_mod_cast this : _ ≤ (Fintype.card n : ℚ)).trans (Nat.cast_le.2 (by omega))
  have hEvalDistinctEqPull : e' * (e' * e) * e = e' * e := by rw [← mul_assoc, x'.i, mul_assoc, x.i]
  have fromBlocksInProof_2 : R (e' * e) * j = j * R (e' * e) := by rw [mulMemAdd_3]; exact (Commute.mul_right x'.cjImpl x.cjImpl).symm
  have dg : ∀ A A' : Matrix n n ℚ, TrdegOverCondition (W ^ 5) A → A' * A = e → e' * A * e = A → R A * j = j * R A → (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ (W ^ 5 : ℕ) →
      PostCarrier ((W ^ 5) ^ 4) ψ e e' χ j U U := fun A A' a1 a2 a3 a4Impl ackBound_2 => matrixAckMembership u u' (by omega) (A' := A') (B' := 0) (C' := 0) (D' := 1) a1 d0 d0
    (matrixInProof_243.mono (by omega)) (by simp [a2]) (by simp [a3]) (by simp [a4Impl]) ackBound_2 (by simp) (by simp) (by
      simpa [nonsing_inv_mul _ u'] using (Nat.cast_le (α := ℚ)).2 (addBound_3.trans w1Impl))
  rcases Nat.eq_zero_or_pos π.rank with z | z
  · obtain ⟨rfl, -⟩ := ty.resolve_right fun c => by omega
    exact dg _ s (derivationSubmodule.mono w1Impl) (by rw [primrecGt, bMemV z, sub_zero]) hEvalDistinctEqPull fromBlocksInProof_2 (evalIff_6.trans (Nat.cast_le.2 w1Impl))
  obtain ⟨K, Y, t, y, y1Impl, y2, hRLeY, maxInProof⟩ := ln π p0 z (by omega)
  obtain ⟨K', Y', t', y', z1Impl, z2Impl, powMemAddSubmonoid, -⟩ := ln π' q0 (by omega) (by omega)
  have f : ∀ {A B π : Matrix n n ℚ} {K : Matrix n (Fin d) ℚ} {Y}, addSubgroupInProof W ψ π K Y → A * π = B → A * K = B * K := fun y e => by rw [← e, Matrix.mul_assoc, y.mulIdentity_5.1]
  have f1 := (f y p1).trans y.mulIdentity_5.1
  have f2 := (f y p3Impl).trans (Matrix.zero_mul _)
  have f3Impl := (f y' q1Impl).trans y'.mulIdentity_5.1
  have f4 := (f y' q3Impl).trans (Matrix.zero_mul _)
  have f5 : Y * e = Y := by rw [← y.mulIdentity_5.2, Matrix.mul_assoc, p2]
  have pairIdentity_2 : π' * (e' * e) = 0 := by rw [← mul_assoc, q2Impl, q4Impl]
  have valueEqZero_24 : Y' * (e' * e) = 0 := by rw [← y'.mulIdentity_5.2, Matrix.mul_assoc, pairIdentity_2, Matrix.mul_zero]
  have subgroupRelFderivIdentity : s * (1 - π') * (e' * e) = e - π := by rw [mul_assoc, sub_mul, pairIdentity_2, sub_zero, one_mul, primrecGt]
  have subgroupRelFderivIdentity_2 : s * (1 - π') * K' = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, y'.mulIdentity_5.1, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have aevalMemSubmodule : ∀ {K : Matrix n (Fin d) ℚ}, a * K = K * C → ∀ p : ℝ[X], aeval (R a) p * R K = R K * aeval (R C) p := fun e =>
    heightConjectureIffRoot (by simpa using congrArg R e)
  rcases ty with ⟨rfl, ty⟩ | ⟨-, ty, ty'⟩
  · obtain rfl : t = t' := sub_eq_zero.1 (subIffAsIdeal.endInProof_2 hG b (y2.sub_left z2Impl) fun i => by
      have g : ∀ {K : Matrix n (Fin d) ℚ} {Y π} {t : Matrix (Fin d) (Fin d) ℝ}, addSubgroupInProof W ψ π K Y → a * K = K * C → j * R K = R K * t → (R a ^ i * j * R π).trace = (R C ^ i * t).trace :=
        fun {K Y π t} y c e => by
          rw [← y.grpOverEqSpan, mulMemAdd_3, ← Matrix.mul_assoc, Matrix.mul_assoc _ j, e, ← Matrix.mul_assoc, show R a ^ i * R K = R K * R C ^ i by
            simpa using aevalMemSubmodule c (X ^ i), trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R1Impl y.elimAddCases_2, Matrix.one_mul]
      have c := traceDivisibility (z := R a ^ i * j) (mulMemAdd_3.symm.trans (congrArg R primrecGt)) (mulMemAdd_3.symm.trans (congrArg R q6))
        (mulMemAdd_3.symm.trans (congrArg R (by rw [mul_sub, mul_assoc, x.i, mul_assoc, p1, p3Impl, sub_zero])))
        (mulMemAdd_3.symm.trans (congrArg R (by rw [sub_mul, pairIdentity_2, ← mul_assoc, x'.i, sub_zero])))
        ((Commute.pow_left (mulMemAdd_3.symm.trans ((congrArg R (Commute.mul_right x'.c x.c)).trans mulMemAdd_3)) i).mul_left fromBlocksInProof_2.symm)
      have := ty i
      simp only [mulMemAdd_3, subIdentity_105, succPowSucc_5, mul_sub, sub_mul, trace_sub, mul_assoc _ _ j, ← x.cjImpl, ← x'.cjImpl, g y y1Impl hRLeY, g y' z1Impl powMemAddSubmonoid] at c this ⊢
      simp only [mul_assoc] at c
      linarith)
    refine dg (e' * e + K' * Y) (s * (1 - π') + K * Y') ((derivationSubmodule.add (y'.derivationMvPolynomial.mul y.valueEqZero_14)).mono submoduleExpSym) ?_ ?_ ?_ (.trans ?_ submoduleInProof_20)
    · rw [add_mul, mul_add, mul_add, subgroupRelFderivIdentity, ← Matrix.mul_assoc _ K', subgroupRelFderivIdentity_2, Matrix.mul_assoc K, valueEqZero_24, Matrix.mul_assoc K, ← Matrix.mul_assoc Y', y'.elimAddCases_2]
      simp [y.grpOverEqSpan]
    · rw [mul_add, add_mul, hEvalDistinctEqPull, ← Matrix.mul_assoc, f3Impl, Matrix.mul_assoc, f5]
    · rw [addIdentity_337, add_mul, mul_add, fromBlocksInProof_2, mulMemAdd_3 (A := K'), Matrix.mul_assoc, maxInProof, ← Matrix.mul_assoc, ← powMemAddSubmonoid, Matrix.mul_assoc]
    have c : e * e' * (K' * Y) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc e, f3Impl, f4, Matrix.zero_mul]
    rw [transpose_add, mul_add ψ⁻¹, add_mul, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, mul_assoc (_ * (K' * Y)ᵀ) ψ (e' * e),
      ← x.s.mul x'.s, ← mul_assoc _ _ ψ, mul_assoc _ _ (e * e')ᵀ, ← transpose_mul, c]
    have := y.traceLeMul y'
    rw [depInProof_5] at evalIff_6 ⊢
    simpa [c] using add_le_add evalIff_6 this
  have g : ∀ {K : Matrix n (Fin d) ℚ} {e e' : Matrix n n ℚ} {u : Matrix n n ℝ}, e * K = K → e' * K = 0 → (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = u *ᵥ v) →
      j * R K = u * R K := fun a b c => Matrix.ext fun i l => congrFun (c _ (funext fun i => congrFun₂ (mulMemAdd_3.symm.trans (congrArg R a)) i l)
        (funext fun i => congrFun₂ (mulMemAdd_3.symm.trans ((congrArg R b).trans matrixEqZero_22)) i l)) i
  obtain rfl := overEqLift (R1Impl y.elimAddCases_2) (hRLeY.symm.trans ((g f1 f2 ty).trans (aevalMemSubmodule y1Impl _)))
  obtain rfl := overEqLift (R1Impl y'.elimAddCases_2) (powMemAddSubmonoid.symm.trans ((g f3Impl f4 ty').trans (aevalMemSubmodule z1Impl _)))
  have hValuationEqMax : (d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by linarith
  refine matrixAckMembership u u' (by omega) (A' := s * (1 - π')) (B' := K * τ') (C' := σ * Y') (D' := 0) (derivationSubmodule.mono w1Impl) ((y'.derivationMvPolynomial.mul m.valueEqZero_14).mono w2Impl)
    ((m'.derivationMvPolynomial.mul y.valueEqZero_14).mono w2Impl) d0 ⟨?_, ?_, ?_, ?_⟩ ⟨hEvalDistinctEqPull, by rw [← Matrix.mul_assoc, f3Impl], by rw [Matrix.mul_assoc, f5]⟩ ⟨fromBlocksInProof_2, ?_, ?_, by simp⟩
    (evalIff_6.trans (Nat.cast_le.2 w1Impl)) ((m.traceLeMul y').trans hValuationEqMax) ((y.traceLeMul m').trans hValuationEqMax) (by simp)
  · rw [subgroupRelFderivIdentity, Matrix.mul_assoc K, ← Matrix.mul_assoc τ', m'.elimAddCases_2]; simp [y.grpOverEqSpan]
  · rw [← Matrix.mul_assoc, subgroupRelFderivIdentity_2]; simp
  · rw [Matrix.mul_assoc, valueEqZero_24]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', y'.elimAddCases_2]; simp [m.grpOverEqSpan]
  · simp only [hU, mulMemAdd_3, ← Matrix.mul_assoc, powMemAddSubmonoid, Matrix.mul_assoc _ (R σ') (R σ), R1Impl m.elimAddCases_2, Matrix.mul_one]
  · simp only [hU', mulMemAdd_3, Matrix.mul_assoc, maxInProof, ← Matrix.mul_assoc (R τ') (R τ), R1Impl m'.elimAddCases_2, Matrix.one_mul]
end PureShimura.FixedLocusForms.CommuteTraceTheory
