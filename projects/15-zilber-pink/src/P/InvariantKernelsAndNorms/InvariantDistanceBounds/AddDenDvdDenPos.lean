import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.DifferentialEqAevalAeval
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ConjTransposeMulMulSameDetPos
import P.SiegelModularVarieties.AnalyticZeroLoci.AckDvdNatCast

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_47
open Matrix PureShimura PureShimura.InvariantKernel AckLeAckLtAckRightTheory

theorem degreeEqPow : SubmoduleCardCondition_2 := fun e _ Ψ b h d => LieVanishingIdealCondition.degreeEqPow e d Ψ b h
theorem detBound_7 : MatrixPosDefCondition_12 := fun _ _ _ _ _ _ _ _ hQ hA r powerSeries hT hu _ h => EqIntCastCoeMulStarSelfTheory.detBound_7 hQ hA r powerSeries hT hu h
theorem chartAtEqFderiv : SubmoduleFiniteDimensionalCondition := fun n Q K ρ ε v hQ hK b tendstoGtAtTop r1 h p hp q hq => by
  obtain ⟨T, U, o, c, s, l⟩ := EqIntCastCoeMulStarSelfTheory.valuationIdentity_6 hQ tendstoGtAtTop r1
  obtain ⟨i, -, m⟩ := c p (b p hp)
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h p hp p hp (s i p m p m))
  exact (LieVanishingIdealCondition.differentialEqAevalAeval hK T U o (fun x u => c x (b x u)) e0 (fun i _ x u y w => h y w.1 x u.1 (s i y w.2 x u.2)) q hq p hp).trans
    (mul_le_mul_of_nonneg_right l e0)

theorem powBoundInProof_211 {k R : ℕ} (h : 4 * k ≤ R) : finrankEqSubmodule^[k] R ≤ A 1 R := (ackBound_7 h).trans (ack_mono_left R (by norm_num : 4 ≤ 6))
theorem matrixInProof_19.mono {n R R' : ℕ} {K : Type} [CommRing K] {T : FlipCondition n K} (h : matrixInProof_19 R T) (l : R ≤ R') : matrixInProof_19 R' T :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem matrixInProof_577 {n R S : ℕ} (T : FlipCondition n ℚ) (b : PureShimuraBounds.ContainsSpecialLinearImpl R) (l : n ≤ S) (s : S ≤ finrankEqSubmodule (finrankEqSubmodule R)) (s3Impl : 3 ≤ S)
    (h : ∀ i j, (T i j).den ≤ S ∧ |(T i j).num| ≤ S) : matrixInProof_19 (A 1 R) T := by
  have a : 3 * S ≤ finrankEqSubmodule (finrankEqSubmodule S) := (mulLeMax s3Impl le_rfl).trans (bLePow_2 _)
  obtain ⟨P, p0, d, c, e⟩ := EqIntCastCoeMulStarSelfTheory.pNeNatDegree_11 (M := finrankEqSubmodule (finrankEqSubmodule S)) T l (by omega) h (mulLeMax (mulLeMax le_rfl le_rfl) (isUnitFactorial S)) (by omega)
  have powBoundInProof_12 := powBoundInProof_211 (k := 5) (R := R) (le_trans (by norm_num) b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at powBoundInProof_12
  refine matrixInProof_19.mono ⟨P, p0, d.trans (le_trans (by omega) (bLePow_2 _)), fun i => (c i).trans (Nat.cast_le.2 (derivIdealSheafIterate_pow_le (by omega) (by omega))), ?_⟩
    ((monotoneInProof (monotoneInProof (monotoneInProof s))).trans powBoundInProof_12)
  exact (Polynomial.aeval_def _ _).trans ((congrArg (fun f => P.eval₂ f T) (RingHom.eq_intCast' _)).trans e)
theorem pNeNatDegree_11 : ContainsSpecialLinearDenCondition := fun _ _ T b l h => matrixInProof_577 T b l ((bLePow_2 _).trans (bLePow_2 _)) (le_trans (by norm_num) b) h

theorem ht {R : ℕ} {a x y : ℚ} (a1 : a.den = 1) (a2 : |a| ≤ 1) (r : 1 ≤ R) (hx : x.den ≤ R ∧ |x.num| ≤ R) (hy : y.den ≤ R ∧ |y.num| ≤ R) :
    (a + x + (a + y)).den ≤ 4 * R * (R * R) ∧ |(a + x + (a + y)).num| ≤ (4 * R * (R * R) : ℕ) := by
  have e : ∀ q : ℚ, ((|q.num| : ℤ) : ℚ) = |q| * q.den := fun q => by
    rw [Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have f : ∀ q : ℚ, |q.num| ≤ R → |q| ≤ R := fun q h => (le_mul_of_one_le_right (abs_nonneg q) (Nat.one_le_cast.2 q.den_pos)).trans
    ((e q).ge.trans (by exact_mod_cast h))
  have d := (Rat.add_den_dvd _ _).trans (mul_dvd_mul (Rat.add_den_dvd a x) (Rat.add_den_dvd a y))
  rw [a1, one_mul, one_mul] at d
  replace d := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) d).trans (Nat.mul_le_mul hx.1 hy.1)
  refine ⟨d.trans (Nat.le_mul_of_pos_left _ (by omega)), Int.cast_le (R := ℚ).1 ?_⟩
  have r' : (1 : ℚ) ≤ R := Nat.one_le_cast.2 r
  rw [e]
  push_cast
  refine mul_le_mul ?_ (by exact_mod_cast d) (Nat.cast_nonneg _) (by positivity)
  linarith [abs_add_le (a + x) (a + y), abs_add_le a x, abs_add_le a y, f x hx.2, f y hy.2]
theorem matrixInProof_678 {n R : ℕ} (t : Fin 2 → FlipCondition n ℚ) (b : PureShimuraBounds.ContainsSpecialLinearImpl R) (l : n ≤ R) (h : ∀ k i j, (t k i j).den ≤ R ∧ |(t k i j).num| ≤ R) :
    matrixInProof_19 (A 1 R) (1 + t 0 + (1 + t 1)) := by
  have r : 4 ≤ R := le_trans (by norm_num) b
  have u : 4 * R ≤ 4 * R * (R * R) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine matrixInProof_577 (S := 4 * R * (R * R)) _ b (by omega) (mulLeMax (mulLeMax r le_rfl) (mulLeMax le_rfl le_rfl)) (by omega) fun i j =>
    ht (a := (1 : FlipCondition n ℚ) i j) ?_ ?_ (by omega) (h 0 i j) (h 1 i j) <;> rw [one_apply] <;> split_ifs <;> simp

theorem monotoneInProof_82 (k : ℕ) : Monotone (X k) := Real.exp_monotone.iterate k
theorem powBoundInProof_1154 (k R : ℕ) : X k R ≤ (finrankEqSubmodule^[k] R : ℕ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Real.exp_le_exp.2 ih).trans ?_
    generalize finrankEqSubmodule^[k] R = m
    have : 3 ^ m ≤ finrankEqSubmodule m := by
      cases m with
      | zero => simp [finrankEqSubmodule]
      | succ m => exact derivIdealSheafIterate_pow_le (by omega) (by omega)
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m).trans (by exact_mod_cast this)
theorem powBoundCastLeLe {k R : ℕ} (h : 4 * k ≤ R) : X k R ≤ (A 1 R : ℕ) := (powBoundInProof_1154 k R).trans (Nat.cast_le.2 (powBoundInProof_211 h))
theorem idealAddSubmonoid.mono {b b' : ℝ} {D : Dt} {y t P} (h : idealAddSubmonoid b D y t P) (b0Impl : 0 ≤ b) (l : b ≤ b') : idealAddSubmonoid b' D y t P := fun W w k => by
  obtain ⟨v, a, c, d, x, e, f, g⟩ := h W w k
  exact ⟨v, a, c, d, x, e, f, fun z m => (g z m).trans (mul_le_mul_of_nonneg_right l
    (not_lt.1 fun o => by nlinarith [g z m]))⟩

end PureShimuraBounds.submoduleInProof_47
