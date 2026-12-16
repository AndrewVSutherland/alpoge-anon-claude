import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.PureShimuraBounds.EffectiveWitnesses.LieTop
import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef
import P.PureShimuraBounds.EffectiveWitnesses.ValuationLePow
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SizeBounds
open PureShimura Polynomial
variable {R : ℕ}
theorem pNeNatDegree_3 {q : ℚ} (h : (subringInProof_5 q).p R) : IsAlgebraicSubringCondition R q := by
  have d : 1 ≤ R := q.den_pos.trans_le h.2
  refine ⟨C (q.den : ℤ) * X - C q.num, fun e => ?_, ?_, fun i => ?_, ?_⟩
  · have := congrArg (coeff · 1) e
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, coeff_zero] at this
    exact q.den_ne_zero (by exact_mod_cast this)
  · exact le_trans (by compute_degree) d
  · have a : (q.num.natAbs : ℤ) ≤ R := Nat.cast_le.2 h.1
    have b : (q.den : ℤ) ≤ R := Nat.cast_le.2 h.2
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp [Rat.den_mul_eq_num]
theorem denLeNum {q : ℚ} (h : IsAlgebraicSubringCondition R q) : (subringInProof_5 q).p R := ⟨by have := (PureShimura.MulLeftRightNsmulMemTheory.matrixInProof_186 h).1; show q.num.natAbs ≤ R; omega, (PureShimura.MulLeftRightNsmulMemTheory.matrixInProof_186 h).2⟩
theorem subringIffSubalgebra {σ τ : Type} {A : Matrix σ τ ℚ} : (subringInProof_5 A).p R ↔ subalgebraInProof_3 R A := ⟨fun h i j => pNeNatDegree_3 (h i j), fun h i j => denLeNum (h i j)⟩
theorem submoduleIff_6 {D : Dt} : (subringInProof_5 D).p R ↔ mvPowerSeries_3 D R := ⟨fun ⟨_, l, a, b, c⟩ => ⟨a.trans l, ⟨b.1.trans l, fun i j k => (b.2 i j k).trans (by exact_mod_cast l)⟩,
  (Za _).mono c l⟩, fun h => ⟨R, le_rfl, h⟩⟩
theorem isAlgebraicInProof_13 {n : ℕ} {y : MatrixMvPolynomialCondition n ℝ} : (Za y).p R ↔ MvPolynomialMatrixCondition ℝ R y := ⟨fun h j => h j.1, fun h i => h (i, ())⟩
theorem subringMono {K : Type} [CommRing K] {x : K} {R' : ℕ} (h : IsAlgebraicSubringCondition R x) (l : R ≤ R') : IsAlgebraicSubringCondition R' x := (Za fun _ : Unit => x).mono (fun _ => h) l ()
theorem iffSubmoduleIffIntermediateField {D : Dt} : (MvPolynomialAevalCondition_8 D).p R ↔ ComplexityBounds.MatrixLieCondition_3 R D := ⟨fun ⟨s, _, l, J, m, E, r, A, P, a, b, c, d, e, f⟩ => ⟨submoduleIff_6.1 s, J, m, E, r, A, P, a, b, c, d,
  e.trans (IntermediateField.adjoin.mono _ _ _ fun _ h => ⟨h.1, subringMono h.2 l⟩), fun i => ⟨(Za _).mono (f i).1 l, (Za _).mono (f i).2 l⟩⟩,
  fun h => ⟨submoduleIff_6.2 h.1, R, le_rfl, h.2⟩⟩
theorem pMembership_19 {D : Dt} {y t} (h : ComplexityBounds.CutOutInWeightSubmoduleCondition R D y t) : (ZcImpl D y t).p R := ⟨iffSubmoduleIffIntermediateField.2 h.2.1, h.2.2.1, fun i => subringIffSubalgebra.2 (h.2.2.2 i)⟩
theorem submoduleIffMatrix_4 {D H : Dt} {t φ c} (h : ComplexityBounds.ArgCondition_2 R D t H φ c) : (ZsImpl H φ c).p R := ⟨submoduleIff_6.2 h.2.1, subringIffSubalgebra.2 h.2.2.1, h.2.2.2⟩
section
variable {D : Dt} {m k : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a e : FlipCondition m ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {φ : Matrix (Fin D.n) (Fin k) ℚ}
theorem leRflSubmonoid (h : ComplexityBounds.SubmonoidSubalgebraCondition R ρ ψ a y φ e) : (subringDepGt ρ ψ a φ e).p R := ⟨subringIffSubalgebra.2 h.2.1, R, le_rfl, h.2.2⟩
theorem subringMonoAddSubgroup (u : InvariantKernel.submonoidInProof_5 ρ ψ a y φ e) (h : (subringDepGt ρ ψ a φ e).p R) : ComplexityBounds.SubmonoidSubalgebraCondition R ρ ψ a y φ e := let ⟨s, _, l, Ψ, p, q⟩ := h
  ⟨u, subringIffSubalgebra.1 s, Ψ, fun i j => ⟨(p i j).1.trans l, fun μ => subringMono ((p i j).2 μ) l⟩, q⟩
end
theorem addSubgroupInProof_46 {D : Dt} {y t} (h : ComplexityBounds.addSubgroupInProof_2 R D y t) : InvariantKernel.addSubgroupInProof_2 D y t ∧ (AevalMatrixCondition D y t).p R := let ⟨m, ρ, ψ, a, z, e, d, s, u⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.1⟩, pMembership_19 d.2, R, le_rfl, m, ρ, ψ, a, z, e, d.1, ⟨pMembership_19 d.2, s.1, fun i => subringIffSubalgebra.2 (s.2.1 i), subringIffSubalgebra.2 s.2.2.1,
    subringIffSubalgebra.2 s.2.2.2.1, fun p => s.2.2.2.2.1 p.1 p.2, fun i => subringIffSubalgebra.2 (s.2.2.2.2.2 i)⟩, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := u i
      ⟨H, φ, c, y', t', h1.1, h2.1, ⟨pMembership_19 h2, submoduleIffMatrix_4 h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := v j
        ⟨H', φ', c', e', g1.1, g2, continuousLinearMapInProof, subgroupInProof_2.1, submoduleIffMatrix_4 g1, leRflSubmonoid subgroupInProof_2⟩⟩⟩
theorem submoduleInProof_556 {D : Dt} (h : (subringInProof_5 D).p R) : submoduleInProof_47.submoduleInProof_25 R D := ⟨(submoduleIff_6.1 h).2.1.1, fun i j k => by
  simpa [ad, Pi.single_apply] using (submoduleIff_6.1 h).2.1.2 i j k⟩
abbrev aevalEqPolynomial_2 {F : ℕ → ℕ} (g : submoduleCompletion F) : Sc := ⟨F, g.mono, fun R => (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (j := 1) (by decide)).trans (g.le R)⟩
theorem powLeAck_3 (F : ℕ → ℕ) (i : ℕ) : casesZero^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem mvPolynomialLePow_3 {F : ℕ → ℕ} (g : submoduleCompletion F) {h i : ℕ} (l : 7 * h ≤ i) (R : ℕ) : @ValuationSubringValuationCondition (aevalEqPolynomial_2 g) (mvPolynomialInProof_3 h) R ≤ casesZero^[i] F R := by
  rw [powLeAck_3]
  exact @monotoneInProof_5 (aevalEqPolynomial_2 g) _ _ _ _ ((Nat.pow_le_pow_left (show 10 ^ 12 ≤ 99 ^ 7 by norm_num) h).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by decide) l))) le_rfl
variable [Sc]
theorem submoduleCompletion_6 : submoduleCompletion (ValuationSubringValuationCondition 9) := ⟨fun _ _ => monotoneInProof_5 le_rfl, powBoundInProof_5 9⟩
theorem iterateMulEq (R : ℕ) : casesZero (ValuationSubringValuationCondition 9) R = ValuationSubringValuationCondition 891 R := (congrFun (Function.iterate_mul Sc.F 9 99) R).symm
end PureShimuraBounds.SizeBounds
