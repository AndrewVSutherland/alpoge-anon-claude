import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.NToMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CommuteTraceTheory
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {T T' B d : ℕ} {a π ψ e e' : Matrix n n ℚ} {Q j : Matrix n n ℝ}
theorem traceLeCard {p p' : Matrix n n ℝ} (h : RangeIsAlgClosedCondition Q) (s : castAddInProof_2 Q p p) (s' : castAddInProof_2 Q p' p') (i : p * p = p) (i' : p' * p' = p') :
    (p * p').trace ≤ Fintype.card n ∧ ((1 - p + p') * (1 - p + p')).trace ≤ 4 * Fintype.card n := by
  have a := (h.mvPowerSeriesDvdDiagonal (castAddInProof_2.ackMembership.intermediateFieldGt s)).1
  have b := (h.mvPowerSeriesDvdDiagonal (castAddInProof_2.ackMembership.intermediateFieldGt s')).1
  have c := (h.mvPowerSeriesDvdDiagonal (s.intermediateFieldGt s')).1
  have d := (h.mvPowerSeriesDvdDiagonal ((castAddInProof_2.ackMembership.intermediateFieldGt s).intermediateFieldGt s')).1
  have f := (h.mvPowerSeriesDvdDiagonal s).1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, i, i', trace_sub, trace_add, trace_one, trace_mul_comm p' p] at *
  constructor <;> linarith
structure idealMvPolynomial_6 (ψ a : Matrix n n ℚ) (Q j : Matrix n n ℝ) (B : ℕ) (e : Matrix n n ℚ) : Prop where
  i : e * e = e
  s : castAddInProof_2 ψ e e
  c : a * e = e * a
  d : TrdegOverCondition B e
  cjImpl : j * R e = R e * j
  jjImpl : j ^ 2 * R e = -R e
  qjImpl : Q * R e = R ψ * j * R e
theorem idealMvPolynomial_6.sNeMass (x : idealMvPolynomial_6 ψ a Q j B e) (h : RangeIsAlgClosedCondition Q) (k : ψᵀ = -ψ) (s : castAddInProof_2 (R ψ) j (-j)) : castAddInProof_2 Q (R e) (R e) := by
  have := congrArg transpose x.qjImpl
  rw [transpose_mul, h.1, transpose_mul, transpose_mul, ← matrixCastMulEq_2 (A := ψ), k, matrixCastNegEq, mul_neg, s, mul_neg (R ψ), neg_neg, ← mul_assoc, x.s.R,
    mul_assoc, ← x.cjImpl, ← mul_assoc, ← x.qjImpl] at this
  exact this
theorem degreeOfEqMinpoly (h : RangeIsAlgClosedCondition Q) (k : ψᵀ = -ψ) (u : IsUnit ψ) (s : castAddInProof_2 (R ψ) j (-j)) (x : idealMvPolynomial_6 ψ a Q j B e) (x' : idealMvPolynomial_6 ψ a Q j B e') (T1 : 1 ≤ T)
    (l : 4 * Fintype.card n ≤ T) (l' : B * B ≤ T) : ∃ π s, idealMvPolynomial_6 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π ∧ e * π = π ∧ π * e = π ∧ e' * π = 0 ∧
      π * e' = 0 ∧ s * (e' * e) = e - π ∧ e * e' * s = e - π ∧ π.rank + (e' * e).rank = e.rank ∧ π.rank + (e * e').rank = e.rank := by
  obtain ⟨q, q0, inrInProof, d⟩ := ((matrixInProof_243.add x.d.existsCharZeroIsAlgClosed).add x'.d).submoduleMemSubring
  rw [← sub_eq_add_neg] at d
  have i : R e * R e = R e := mulMemAdd_3.symm.trans (congrArg R x.i)
  have i' : R e' * R e' = R e' := mulMemAdd_3.symm.trans (congrArg R x'.i)
  have t := x.sNeMass h k s
  have t' := x'.sNeMass h k s
  obtain ⟨p, p1, p2⟩ := polynomialIff (T := T ^ 2) h (by simpa using ((castAddInProof_2.ackMembership.intermediateFieldGt t).add t').smul (q : ℝ)) d (one_le_pow₀ T1) (by
    have a : (q : ℝ) ≤ T := by exact_mod_cast inrInProof.trans (by rwa [one_mul])
    have b : (4 * Fintype.card n : ℝ) ≤ T * T := by exact_mod_cast l.trans (Nat.le_mul_self T)
    simp only [matrixCastMulEq_3, addIdentity_337, subIdentity_105, matrixEqOne_45, smul_mul_smul_comm, trace_smul, smul_eq_mul, Rat.cast_natCast]
    calc _ ≤ (q * q : ℝ) * (T * T) := by gcongr; exact (traceLeCard h t t' i i').2.trans b
      _ ≤ T * T * (T * T) := by gcongr
      _ = _ := by push_cast; ring)
  have H1 := ((castAddInProof_2.ackMembership.intermediateFieldGt x.s).add x'.s).smul (q : ℚ)
  have H2 : Commute a ((q : ℚ) • (1 - e + e')) := (((Commute.one_right a).sub_right x.c).add_right x'.c).smul_right _
  have H3Impl : Commute j (R ((q : ℚ) • (1 - e + e'))) := by
    simpa using (((Commute.one_right j).sub_right x.cjImpl).add_right x'.cjImpl).smul_right (q : ℝ)
  have CharZeroIsAlgClosedCondition_2 : (q : ℚ) • (1 - e + e') * e = (q : ℚ) • (e' * e) := by simp [add_mul, sub_mul, x.i]
  have PolynomialIsAlgebraicCondition : e * (q : ℚ) • (1 - e + e') = (q : ℚ) • (e * e') := by simp [mul_add, mul_sub, x.i]
  have z : (1 - R e + R e') * R (1 - aeval ((q : ℚ) • (1 - e + e')) p * (q : ℚ) • (1 - e + e')) = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity)] at p1
    simpa only [addIdentity_337, subIdentity_105, matrixEqOne_45, matrixEqZero_22, mulMemAdd_3] using congrArg R p1
  generalize (q : ℚ) • (1 - e + e') = H at *
  have c : aeval H p * H = H * aeval H p := heightConjectureIffRoot rfl p
  have c2 : Commute a (aeval H p) := (heightConjectureIffRoot H2.symm p).symm
  have c3Impl : Commute j (R (aeval H p)) := by rw [aevalIdentity_362]; exact (heightConjectureIffRoot H3Impl.symm _).symm
  have s1 := castAddInProof_2.ackMembership.intermediateFieldGt ((H1.mNePolynomial p).mul H1)
  rw [← c] at s1
  have ofNatCond := (Commute.one_right a).sub_right (c2.mul_right H2)
  have ofNatCond_2 : Commute j (R (1 - aeval H p * H)) := by simpa using (Commute.one_right j).sub_right (c3Impl.mul_right H3Impl)
  have f1 : (q : ℚ) • aeval H p * (e' * e) = e - (1 - aeval H p * H) * e := by simp [sub_mul, mul_assoc, CharZeroIsAlgClosedCondition_2]
  have f2 : e * e' * (q : ℚ) • aeval H p = e - e * (1 - aeval H p * H) := by simp [mul_sub, c, ← mul_assoc, PolynomialIsAlgebraicCondition]
  have ii : (1 - aeval H p * H) * (1 - aeval H p * H) = 1 - aeval H p * H := by rw [sub_mul, mul_assoc, p1]; simp
  generalize 1 - aeval H p * H = π, (q : ℚ) • aeval H p = σ at *
  have i0 : (1 - R e) * (1 - R e) = 1 - R e := by simp [mul_sub, sub_mul, i]
  have e1 : e * π = π := xEqY_34 (Eq.symm (by simpa [sub_mul, sub_eq_zero] using h.starIdentity (castAddInProof_2.ackMembership.intermediateFieldGt t) t' i0 i' z))
  have e2 : e' * π = 0 := xEqY_34 (by simpa using h.starIdentity t' (castAddInProof_2.ackMembership.intermediateFieldGt t) i' i0 (add_comm _ (R e') ▸ z))
  have e3Impl : π * e = π := u.mul_left_cancel ((Eq.symm (x.s.mul s1)).trans (e1.symm ▸ s1))
  have e4 : π * e' = 0 := u.mul_left_cancel ((Eq.symm (x'.s.mul s1)).trans (by simp [e2]))
  have r1 : R e * R π = R π := mulMemAdd_3.symm.trans (congrArg R e1)
  rw [e3Impl] at f1
  rw [e1] at f2
  have r : π.rank + (e - π).rank = e.rank := by
    have := finrankLeMinpoly (π := e - π) (by simp [mul_sub, sub_mul, x.i, e1, e3Impl, ii])
    rw [trace_sub, finrankLeMinpoly ii, finrankLeMinpoly x.i, sub_eq_iff_eq_add'] at this
    exact_mod_cast this.symm
  refine ⟨π, σ, ⟨ii, s1, ofNatCond, p2, ofNatCond_2, by rw [← r1, ← mul_assoc, x.jjImpl, neg_mul], by rw [← r1, ← mul_assoc, x.qjImpl, mul_assoc]⟩, e1, e3Impl, e2, e4,
    f1, f2, r ▸ congrArg _ (le_antisymm ?_ (f1 ▸ rank_mul_le_right _ _)), r ▸ congrArg _ (le_antisymm ?_ (f2 ▸ rank_mul_le_left _ _))⟩
  · simpa [mul_sub, e2] using rank_mul_le_right e' (e - π)
  · simpa [sub_mul, e4] using rank_mul_le_left (e - π) e'

structure addSubgroupInProof (T : ℕ) (ψ π : Matrix n n ℚ) (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ) : Prop where
  elimAddCases_2 : Y * K = 1
  grpOverEqSpan : K * Y = π
  derivationMvPolynomial : TrdegOverCondition T K
  valueEqZero_14 : TrdegOverCondition T Y
  g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T
  g' : ∀ i j, |(Y * ψ⁻¹ * Yᵀ) i j| ≤ T
variable {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ}
theorem addSubgroupInProof.mono (x : addSubgroupInProof T ψ π K Y) (l : T ≤ T') : addSubgroupInProof T' ψ π K Y :=
  ⟨x.elimAddCases_2, x.grpOverEqSpan, x.derivationMvPolynomial.mono l, x.valueEqZero_14.mono l, fun i j => (x.g i j).trans (Nat.cast_le.2 l), fun i j => (x.g' i j).trans (Nat.cast_le.2 l)⟩
theorem addSubgroupInProof_43 (u : IsUnit ψ) (s : castAddInProof_2 ψ π π) (elimAddCases_2 : Y * K = 1) (grpOverEqSpan : K * Y = π) (subRightInProof : TrdegOverCondition T ψ) (derivationMvPolynomial : TrdegOverCondition T K) (g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T)
    (f : d.factorial ≤ T) : addSubgroupInProof (T ^ (6 * d + 8)) ψ π K Y := by
  have T1 : 1 ≤ T := d.factorial_pos.trans_le f
  have l : T ≤ T * T * T := (Nat.le_mul_self T).trans (Nat.le_mul_of_pos_right _ T1)
  have a : Kᵀ * ψ * K * Y = Kᵀ * ψ := by
    rw [Matrix.mul_assoc, grpOverEqSpan, Matrix.mul_assoc, ← s, ← Matrix.mul_assoc, ← transpose_mul, ← grpOverEqSpan, Matrix.mul_assoc K, elimAddCases_2, Matrix.mul_one]
  have b : Kᵀ * ψ * K * (Y * ψ⁻¹ * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det ψ).1 u), ← transpose_mul, elimAddCases_2, transpose_one]
  obtain ⟨c, c'⟩ := ((derivationMvPolynomial.evalEqSuccAbove.mul subRightInProof).mul derivationMvPolynomial).fderivIdentity b (fun i j => (g i j).trans (Nat.cast_le.2 l)) (by simpa using f.trans l)
  have e : (T * T * T) ^ (2 * Fintype.card (Fin d) + 2) * (T * T) = T ^ (6 * d + 8) := by rw [Fintype.card_fin]; ring
  have l' : T ≤ T ^ (6 * d + 8) := Nat.le_self_pow (by omega) T
  refine ⟨elimAddCases_2, grpOverEqSpan, derivationMvPolynomial.mono l', ?_, fun i j => (g i j).trans (Nat.cast_le.2 l'), fun i j => (c' i j).trans (Nat.cast_le.2
    (e ▸ Nat.le_mul_of_pos_right _ (mul_pos T1 T1)))⟩
  have := c.mul (derivationMvPolynomial.evalEqSuccAbove.mul subRightInProof)
  rwa [← a, ← Matrix.mul_assoc, mul_eq_one_comm.1 b, Matrix.one_mul, e] at this
theorem addSubgroupInProof.traceLeMul {ψ' π' : Matrix n' n' ℚ} {K' : Matrix n' (Fin d) ℚ} {Y'} (x : addSubgroupInProof T ψ π K Y) (x' : addSubgroupInProof T ψ' π' K' Y') :
    (ψ⁻¹ * (K' * Y)ᵀ * ψ' * (K' * Y)).trace ≤ d * (d * (T * T)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, show Y * (ψ⁻¹ * (K' * Y)ᵀ * ψ' * K') = Y * ψ⁻¹ * Yᵀ * (K'ᵀ * ψ' * K') by
    simp only [transpose_mul, Matrix.mul_assoc]]
  simp only [trace, diag_apply, mul_apply (M := Y * ψ⁻¹ * Yᵀ)]
  refine le_trans (sum_le_card_nsmul _ _ (d * (T * T) : ℚ) fun i _ => le_trans (sum_le_card_nsmul _ _ (T * T : ℚ) fun l _ =>
    (le_abs_self _).trans ?_) (by simp)) (by simp)
  rw [abs_mul]
  exact mul_le_mul (x.g' _ _) (x'.g _ _) (abs_nonneg _) T.cast_nonneg
theorem idealMvPolynomial_6.finrankBound (x : idealMvPolynomial_6 ψ a Q j B π) {K : Matrix n n' ℚ} {Y : Matrix n' n ℚ} (elimAddCases_2 : Y * K = 1) (grpOverEqSpan : K * Y = π) :
    ∃ t : Matrix n' n' ℝ, t * t = -1 ∧ (R K)ᵀ * Q * R K = R (Kᵀ * ψ * K) * t ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  obtain ⟨-, -, -, -, a, b, c⟩ := x
  replace elimAddCases_2 := congrArg R elimAddCases_2
  simp only [← grpOverEqSpan, mulMemAdd_3, matrixEqOne_45, matrixCastMulEq_2] at *
  generalize R K = K, R Y = Y at *
  have k : K * Y * K = K := by rw [Matrix.mul_assoc, elimAddCases_2, Matrix.mul_one]
  have e : j * K = K * (Y * j * K) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc j, k]
  refine ⟨Y * j * K, ?_, ?_, e, ?_⟩
  · rw [Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc j, ← _root_.sq, ← k, ← Matrix.mul_assoc (j ^ 2), b, Matrix.neg_mul, k,
      Matrix.mul_neg, elimAddCases_2]
  · rw [Matrix.mul_assoc _ K, ← e, Matrix.mul_assoc, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc Q, c, k, Matrix.mul_assoc, k, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, elimAddCases_2, Matrix.one_mul]
end PureShimura.FixedLocusForms.CommuteTraceTheory
