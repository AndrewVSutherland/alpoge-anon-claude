import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.GeneralPosition.DecSmulEqZeroOfRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CastAddHomCompLeftTheory
open Matrix PureShimura.L
variable {n N : ℕ} {A B : FlipCondition n ℤ} {a b : MatrixMvPolynomialCondition n ℤ}

abbrev idealEqTop (N : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
abbrev cardIdentity_2 : FlipCondition n ℤ →+* FlipCondition n ℝ := (Int.castRingHom ℝ).mapMatrix
def evalIff_4 (N : ℕ) : MatrixMvPolynomialCondition n ℤ →+ MatrixMvPolynomialCondition n (ZMod N) := (Int.castAddHom (ZMod N)).compLeft (Fin n)
theorem subalgebraIffIdeal : expSym N A B ↔ idealEqTop N A = idealEqTop N B := by
  rw [eq_comm, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm
theorem subIffEvalIff : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ evalIff_4 N a = evalIff_4 N b := by
  rw [eq_comm, funext_iff]
  exact forall_congr' fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (b i) (a i) N).symm
theorem evalIffIdentity_17 : evalIff_4 N (A *ᵥ a) = idealEqTop N A *ᵥ evalIff_4 N a := funext fun i => (Int.castRingHom (ZMod N)).map_mulVec A a i
theorem cEqZero_26 {c : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ c) : c = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ c.natAbs.succ_pos) (Nat.lt_succ_self _)
theorem aEqB_77 (h : ∀ N, 0 < N → idealEqTop N A = idealEqTop N B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => cEqZero_26 fun N p => subalgebraIffIdeal.2 (h N p) i j)
theorem inrBound {f : ℕ → ℤ} (hf : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ f N - f N') {t c : ℤ} (t0 : t ≠ 0)
    (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ t * f N - c) : ∃ c', c = t * c' ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ f N - c' := by
  have p := Int.natAbs_pos.2 t0
  obtain ⟨c, rfl⟩ := (dvd_sub_right (dvd_mul_right _ _)).1 (Int.natAbs_dvd.1 (h _ p))
  refine ⟨c, rfl, fun N q => ?_⟩
  have := h _ (mul_pos p q)
  rw [← mul_sub, Nat.cast_mul] at this
  simpa using dvd_add (hf N _ (mul_pos p q) (dvd_mul_left _ _)) (Int.dvd_of_mul_dvd_mul_left t0
    ((mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _).trans this))
def ElimZeroCondition (u : ℕ → FlipCondition n ℤ) (A B : FlipCondition n ℤ) : Prop := ∀ N, 0 < N → idealEqTop N (u N) * idealEqTop N A = idealEqTop N B * idealEqTop N (u N)

theorem intermediateFieldAdjoinSimpleLeIffEq (f3Impl : hscalarImpl) {Q : FlipCondition n ℝ} (hQ : Q.PosDef) {u u' : ℕ → FlipCondition n ℤ}
    (zModIdentity : ∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N')) (inv : ∀ N, 0 < N → expSym N (u N * u' N) 1) (h3 : expSym 3 (u 3) 1)
    (S : Set (FlipCondition n ℤ)) (h : ∀ z ∈ S, (cardIdentity_2 z)ᵀ * Q = Q * cardIdentity_2 z ∧ ∃ z' ∈ S, ElimZeroCondition u z z') :
    ∀ z ∈ S, ∀ z', ElimZeroCondition u z z' → z' = z := by
  simp only [subalgebraIffIdeal, map_mul, map_one] at zModIdentity inv h3
  have cjImpl : ∀ {A B}, ElimZeroCondition u A B → ∀ N, 0 < N → idealEqTop N B = idealEqTop N (u N) * idealEqTop N A * idealEqTop N (u' N) := fun c N p => by
    rw [c N p, mul_assoc, inv N p, mul_one]
  let G : AddSubgroup (ℕ → FlipCondition n ℤ) :=
    { carrier := {s | ∀ j, (cardIdentity_2 (s j))ᵀ * Q = Q * cardIdentity_2 (s j) ∧ ElimZeroCondition u (s j) (s (j + 1))}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun N p => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 N p, (b j).2 N p]⟩
      zero_mem' := fun j => ⟨by rw [Pi.zero_apply, map_zero, transpose_zero, zero_mul, mul_zero],
        fun N p => by rw [Pi.zero_apply, Pi.zero_apply, map_zero, zero_mul, mul_zero]⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun N p => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 N p]⟩ }
  let e : G →+ FlipCondition n ℤ := (Pi.evalAddMonoidHom _ 0).comp G.subtype
  have k := f3Impl G (((AddMonoidHom.mul.comp e).compl₂ e).compr₂ (traceAddMonoidHom (Fin n) ℤ))
    (fun s => ⟨fun j => s.1 (j + 1), fun j => s.2 (j + 1)⟩) (fun s t => trace_mul_comm (s.1 0) (t.1 0))
    (fun s s0 => ?_) (fun s t => ?_) fun s => ?_
  · choose! mulBoundInProof ρ r1 r2 using h
    intro z m z' c
    have it : ∀ j, ρ^[j] z ∈ S := fun j => Set.MapsTo.iterate r1 j m
    exact (aEqB_77 fun N p => (cjImpl c N p).trans (cjImpl (r2 z m) N p).symm).trans (congrFun (congrArg Subtype.val
      (k ⟨fun j => ρ^[j] z, fun j => ⟨mulBoundInProof _ (it j), (congrArg (ElimZeroCondition u _)
        (Function.iterate_succ_apply' ρ j z)).mpr (r2 _ (it j))⟩⟩)) 0)
  · show 0 < (s.1 0 * s.1 0).trace
    obtain ⟨P, P', d, e1, -, e2⟩ := mulEqDiagonal_3 hQ (s.2 0).1
    have t : (((s.1 0 * s.1 0).trace : ℤ) : ℝ) = ∑ i, d i * d i := by
      refine (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).trans ((congrArg trace (map_mul cardIdentity_2 _ _)).trans ?_)
      rw [e2, ← mul_assoc, trace_mul_comm, mul_assoc (P * _), mul_assoc P, ← mul_assoc P', ← mul_assoc P',
        mul_eq_one_comm.1 e1, one_mul, one_mul, diagonal_mul_diagonal, trace_diagonal]
    rw [← Int.cast_pos (R := ℝ), t]
    refine (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne' fun z => s0 (Subtype.ext (funext fun j => ?_))
    rw [show d = fun _ => 0 from funext fun i => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_self_nonneg _).1 z i (Finset.mem_univ i)), diagonal_zero, mul_zero, zero_mul] at e2
    show s.1 j = 0
    induction j with
    | zero => exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun (congrFun e2 i) j)
    | succ j ih => exact aEqB_77 fun N p => by rw [cjImpl (s.2 j).2 N p, ih, map_zero, mul_zero, zero_mul]
  · show (s.1 1 * t.1 1).trace = (s.1 0 * t.1 0).trace
    refine sub_eq_zero.1 (cEqZero_26 fun N p => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ?_)
    have c : ∀ A : FlipCondition n ℤ, ((A.trace : ℤ) : ZMod N) = (idealEqTop N A).trace := AddMonoidHom.map_trace (Int.castRingHom (ZMod N))
    rw [c, c, map_mul, map_mul, cjImpl (t.2 0).2 N p, ← mul_assoc, ← mul_assoc, ← (s.2 0).2 N p, trace_mul_comm _ (idealEqTop N (u' N)),
      ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (inv N p), one_mul]
  · have c : ∀ j, expSym 3 (s.1 (j + 1)) (s.1 j) := fun j => subalgebraIffIdeal.2 (by
      simpa only [h3, one_mul, mul_one] using ((s.2 j).2 3 three_pos).symm)
    choose w hw using c
    replace hw : ∀ j, s.1 (j + 1) - s.1 j = (3 : ℤ) • of (w j) := fun j => Matrix.ext (hw j)
    refine ⟨⟨fun j => of (w j), fun j => ⟨?_, fun N p => ?_⟩⟩, Subtype.ext (funext fun j =>
      (hw j).trans (ofNat_zsmul _ _))⟩
    · rw [show cardIdentity_2 (of (w j)) = (3 : ℝ)⁻¹ • (cardIdentity_2 (s.1 (j + 1)) - cardIdentity_2 (s.1 j)) by
        rw [← map_sub, hw, map_zsmul]; module]
      rw [transpose_smul, transpose_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, (s.2 _).1, (s.2 _).1]
    rw [← map_mul, ← map_mul, ← subalgebraIffIdeal]
    intro i l
    obtain ⟨c, c0, c1⟩ := inrBound (f := fun N => (u N * of (w j) - of (w (j + 1)) * u N) i l) (t := 3) (c := 0)
      (fun N N' p d => (subalgebraIffIdeal.2 (by simp only [map_sub, map_mul, zModIdentity N N' p d]) :
        expSym N (u N * of (w j) - of (w (j + 1)) * u N) (u N' * of (w j) - of (w (j + 1)) * u N')) i l) three_ne_zero
      fun N p => (subalgebraIffIdeal.2 (by
        rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← hw, ← hw]
        simp only [map_sub, map_mul, mul_sub, sub_mul, (s.2 _).2 N p, map_zero, sub_self]) :
          expSym N ((3 : ℤ) • (u N * of (w j) - of (w (j + 1)) * u N)) 0) i l
    simpa only [show c = 0 by omega, sub_zero] using c1 N p

end PureShimura.AdelicGaloisAction.CastAddHomCompLeftTheory
