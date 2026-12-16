import P.PureShimuraVarieties.AdelicGaloisAction.Split
import P.InvariantKernelsAndNorms.FundamentalDomains.DiagonalEigenvectorUnitary

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)

section
variable {n : ℕ} {N : ℕ} {A B : FlipCondition n ℤ}
def fractionRingAlgebraMap (N : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem subalgebraIffIdeal : expSym N A B ↔ fractionRingAlgebraMap N A = fractionRingAlgebraMap N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem mvPolynomialEqZero_3 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ (Nat.succ_pos a.natAbs)) (Nat.lt_succ_self _)
theorem finitePlaceMaximalIdealInjEq (h : ∀ N, 0 < N → expSym N A B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => mvPolynomialEqZero_3 fun N a => h N a i j)
theorem traceIdentity_85 (A : FlipCondition n ℤ) : (fractionRingAlgebraMap N A).trace = (A.trace : ℤ) := by simp [fractionRingAlgebraMap, trace]

theorem tracePos {Q T : FlipCondition n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (z : T ≠ 0) : 0 < (T * T).trace := by
  obtain ⟨P, P', d, e, -, rfl⟩ := mulEqDiagonal_3 h s
  rw [mul_assoc, ← mul_assoc P', ← mul_assoc P', mul_eq_one_comm.1 e, one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 e, one_mul, diagonal_mul_diagonal, trace_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show d ≠ 0 by rintro rfl; exact z (by simp))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
end

variable {D : Dt} {u u' : ℕ → FlipCondition D.n ℤ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem addIdentity_21 (w : Wf D u u') {A B : FlipCondition D.n ℤ} (h : ∀ N, 0 < N → fractionRingAlgebraMap N A * fractionRingAlgebraMap N (u N) = fractionRingAlgebraMap N B * fractionRingAlgebraMap N (u N)) : A = B :=
  finitePlaceMaximalIdealInjEq fun N a => subalgebraIffIdeal.2 (by
    have e := subalgebraIffIdeal.1 (w.inv N a).2
    rw [map_mul, map_one] at e
    rw [← mul_one (fractionRingAlgebraMap N A), ← e, ← mul_assoc, h N a, mul_assoc, e, mul_one])

theorem aevalEqU (f3Impl : hscalarImpl) (w : Wf D u u') (wittVector : expSym 3 (u 3) 1) {Q : FlipCondition D.n ℝ} (hQ : Q.PosDef) (S : Set (FlipCondition D.n ℤ))
    (h : ∀ z ∈ S, (z.map Int.cast)ᵀ * Q = Q * z.map Int.cast ∧ ∃ z' ∈ S, ∀ M, 0 < M → expSym M (u M * z) (z' * u M)) :
    ∀ z ∈ S, ∀ M, 0 < M → expSym M (u M * z) (z * u M) := by
  let c : FlipCondition D.n ℤ →+* FlipCondition D.n ℝ := (Int.castRingHom ℝ).mapMatrix
  let A : AddSubgroup (ℕ → FlipCondition D.n ℤ) :=
    { carrier := {z | ∀ j, (c (z j))ᵀ * Q = Q * c (z j) ∧
        ∀ M, 0 < M → fractionRingAlgebraMap M (u M) * fractionRingAlgebraMap M (z j) = fractionRingAlgebraMap M (z (j + 1)) * fractionRingAlgebraMap M (u M)}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun M m => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 M m, (b j).2 M m]⟩
      zero_mem' := fun j => ⟨by simp, fun M m => by simp⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun M m => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 M m]⟩ }
  have key := f3Impl A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a.1 0 * b.1 0).trace) fun b b' => by
      rw [← trace_add, ← mul_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show ((a.1 0 + a'.1 0) * b.1 0).trace = _ + _ by rw [add_mul, trace_add]; rfl)
    (fun a => ⟨fun j => a.1 (j + 1), fun j => a.2 (j + 1)⟩) (fun a b => trace_mul_comm (a.1 0) (b.1 0)) (fun a ne => by
      have z : c (a.1 0) ≠ 0 := fun e => ne (Subtype.ext (funext fun j => by
        induction j with
        | zero => exact Matrix.ext fun p q => Int.cast_eq_zero.1 (congrFun (congrFun e p) q)
        | succ j ih =>
          refine addIdentity_21 w fun M m => ?_
          rw [← (a.2 j).2 M m, show a.1 j = 0 from ih]
          simp))
      have := tracePos hQ (a.2 0).1 z
      rw [← map_mul, show (c (a.1 0 * a.1 0)).trace = ((a.1 0 * a.1 0).trace : ℤ) by simp [c, trace, mul_apply]] at this
      exact_mod_cast this) (fun a b => sub_eq_zero.1 (mvPolynomialEqZero_3 fun M m => by
      have e := subalgebraIffIdeal.1 (w.inv M m).2
      rw [map_mul, map_one] at e
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 ?_
      change (((a.1 1 * b.1 1).trace - (a.1 0 * b.1 0).trace : ℤ) : ZMod M) = 0
      rw [Int.cast_sub, ← traceIdentity_85, ← traceIdentity_85, map_mul, map_mul, ← mul_one (fractionRingAlgebraMap M (b.1 1)), ← e, ← mul_assoc (fractionRingAlgebraMap M (b.1 1)),
        ← (b.2 0).2 M m, ← mul_assoc, ← mul_assoc, ← (a.2 0).2 M m, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        mul_eq_one_comm.1 e, one_mul, sub_self])) (fun a => by
      have e : ∀ j, expSym 3 (a.1 (j + 1)) (a.1 j) := fun j => subalgebraIffIdeal.2 (by
        have := (a.2 j).2 3 three_pos
        rw [subalgebraIffIdeal.1 wittVector, map_one, one_mul, mul_one] at this
        exact this.symm)
      choose b hb using e
      obtain ⟨b, hb⟩ : ∃ b : ℕ → FlipCondition D.n ℤ, ∀ j, a.1 (j + 1) - a.1 j = 3 • b j :=
        ⟨fun j => Matrix.of (b j), fun j => Matrix.ext fun p q => (hb j p q).trans (nsmul_eq_mul 3 _).symm⟩
      refine ⟨⟨b, fun j => ⟨?_, fun M m => ?_⟩⟩, Subtype.ext (funext hb)⟩
      · have hc : (3 : ℝ) • c (b j) = c (a.1 (j + 1)) - c (a.1 j) := by
          rw [← map_sub, hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
        refine smul_right_injective _ (three_ne_zero (α := ℝ)) (show (3 : ℝ) • (_ * Q) = (3 : ℝ) • (Q * _) from ?_)
        rw [← smul_mul_assoc, ← transpose_smul, ← mul_smul_comm, hc, transpose_sub, sub_mul, mul_sub, (a.2 j).1, (a.2 (j + 1)).1]
      · have maxLeMaxRightMap := Nat.mul_pos three_pos m
        have e : expSym (3 * M) (u (3 * M) * 3 • b j) (3 • b (j + 1) * u (3 * M)) := subalgebraIffIdeal.2 (by
          rw [← hb, ← hb, map_mul, map_mul, map_sub, map_sub, mul_sub, sub_mul, (a.2 j).2 _ maxLeMaxRightMap, (a.2 (j + 1)).2 _ maxLeMaxRightMap])
        rw [subalgebraIffIdeal.1 (w.zModIdentity M _ maxLeMaxRightMap (Dvd.intro_left 3 rfl)).1, ← map_mul, ← map_mul]
        refine subalgebraIffIdeal.1 fun p q => (mul_dvd_mul_iff_left (three_ne_zero (α := ℤ))).1 ?_
        have := e p q
        rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul, Matrix.smul_apply, nsmul_eq_mul] at this)
  choose! f f1 f2 using fun z a => (h z a).2
  intro z hz M m
  have s : ∀ j, f^[j] z ∈ S := fun j => Function.Iterate.rec (· ∈ S) hz f1 j
  have := congrFun (congrArg Subtype.val (key ⟨fun j => f^[j] z, fun j => ⟨(h _ (s j)).1, fun M m => by
    simp only [← map_mul, Function.iterate_succ_apply']
    exact subalgebraIffIdeal.1 (f2 _ (s j) M m)⟩⟩)) 0
  have e := f2 z hz M m
  rwa [show f z = z from this] at e

theorem castIdentity_41 {U : CoeffConstantZeroCondition D.n} {N : ℕ} {v : FlipCondition D.n ℤ} (h : D.SubSubmoduleCondition U y) (p : D.AddSubmonoidFormIsHomogeneousData U N v) :
    (v.map Int.cast)ᵀ * D.summableGtExp y = D.summableGtExp y * v.map Int.cast := by
  have e : ((N : ℝ) • 1 - v.map Int.cast)ᵀ * D.summableGtExp y * v.map Int.cast = 0 := Matrix.ext fun i j => by
    have a := valueEqZero_520 (p.2 (Pi.single i 1)).2 (TorCondition.matrixMemSubmodule h (submoduleMembership (p.2 (Pi.single j 1)).1))
    rw [lamNeZero_2, ← neg_eq_zero, ← TorCondition.traceIdentity_2] at a
    rw [mul_assoc, Matrix.zero_apply, ← a, mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp [isAdicCompleteIdeal, zeroLocusGt, one_apply, Pi.single_apply, apply_ite]
    · simp [isAdicCompleteIdeal, zeroLocusGt, mul_apply, mulVec, dotProduct, Pi.single_apply]
  have s : (D.summableGtExp y)ᵀ = D.summableGtExp y := (TorCondition.posDefInProof h.1).isHermitian
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_transpose, s, transpose_zero, mul_sub, mul_sub, sub_eq_zero] at e'
  rw [transpose_sub, sub_mul, sub_mul, sub_eq_zero, mul_assoc _ᵀ, mul_assoc _ᵀ, ← e'] at e
  refine smul_right_injective _ (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0) ?_
  simpa using e.symm

theorem valuationPrimesExpSym (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) {C : ExpSymYData D} (c1 : EvalDistinctExpSymCondition C) {σ : ℂ ≃+* ℂ} {U : CoeffConstantZeroCondition D.n}
    (m : C.SrcTgtCoreConditionToRData σ y y u) (tiImpl : D.valuationPrimes U y) : SupportMonomialCondition u U U := by
  obtain ⟨u', w, -⟩ := (m0 D C σ y y u m).1
  have st : ∀ N U v, D.valuationPrimes U y → D.AddSubmonoidFormIsHomogeneousData U N v → ∃ U' v', D.valuationPrimes U' y ∧ D.AddSubmonoidFormIsHomogeneousData U' N v' ∧ SupportMonomialCondition u U U' ∧
      ∀ M, 0 < M → expSym M (u M * v) (v' * u M) := fun N U v t p => by
    obtain ⟨U', t', a1, a2, -⟩ := addBound_2 D C σ y y u U c1 m t
    obtain ⟨N', d⟩ := (addBound_3 D U' y t'.1).1
    obtain ⟨v', b1Impl, b2Impl⟩ := ((k D u u' w U U' a1).2.2.2.2 a2.le).2 N v N' p d
    exact ⟨U', v', t', b1Impl, a1, b2Impl⟩
  obtain ⟨N, d⟩ := (addBound_3 D U y tiImpl.1).1
  obtain ⟨v, p⟩ := ((addBound_3 D U y tiImpl.1).2.1 N).1 d
  have fx := aevalEqU f3Impl w (C.wf _ _ _ _ m).2.2.1 (TorCondition.posDefInProof tiImpl.1.1) {v | ∃ U, D.valuationPrimes U y ∧ D.AddSubmonoidFormIsHomogeneousData U N v}
    (fun v ⟨U, t, p⟩ => ⟨castIdentity_41 t.1 p, (st N U v t p).elim fun U' ⟨v', a⟩ => ⟨v', ⟨U', a.1, a.2.1⟩, a.2.2.2⟩⟩) v ⟨U, tiImpl, p⟩
  obtain ⟨U', v', t', p', a1, a2⟩ := st N U v tiImpl p
  obtain rfl : v = v' := addIdentity_21 w fun M a => by
    rw [← map_mul, ← map_mul, ← subalgebraIffIdeal.1 (fx M a), subalgebraIffIdeal.1 (a2 M a)]
  refine fun M a x hx => (a1 M a x hx).imp fun b hb => ⟨?_, hb.2⟩
  have e := TorCondition.wEqZero t'.1 (sub_mem (U'.smul_mem (N : ℚ) hb.1) (p'.2 b).1) (p'.2 b).2
  rw [← U.smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℚ) ≠ 0), sub_eq_zero.1 e]
  exact (p.2 b).1

theorem addBound_52 (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (c1 : MvPolynomialAlgebraicNumbers) (addBound_2 : TorsionValuationSubringCondition) : ValuationPrimesExpSymCondition :=
  fun D C _ _ _ _ m tiImpl => valuationPrimesExpSym f3Impl addBound_3 m0 k addBound_2 (c1 D C) m tiImpl

end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
