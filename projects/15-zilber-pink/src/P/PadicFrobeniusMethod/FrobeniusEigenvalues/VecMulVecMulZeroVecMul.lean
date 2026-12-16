import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PiExtMulVecSub
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SingleMemSubmodule

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.FlipClosedCondition.K
open Matrix Polynomial PureShimura.L
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)
open PureShimura.AutomorphicForms.G Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P P' : Matrix ι ι ℂ}
def matrixInProof_73 (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => rankLeMinpoly (update (fun _ => 1) l x), fun x y => by ext; simp only [updateEqUniv, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [updateEqUniv, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg rankLeMinpoly (update_eq_self l _)).trans matrixZModEqOne_2) fun x y => .symm ((divisorsBound _ _).trans (congrArg rankLeMinpoly (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem toCIdentity_8 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (matrixInProof_73 l x) (matrixInProof_73 l' y) :=
  (divisorsBound _ _).trans (.trans (congrArg rankLeMinpoly (funext fun j => by by_cases a : j = l <;> simp [a, h])) (divisorsBound _ _).symm)
theorem matrixIdentity_486 (x y : Matrix ι ι ℂ) : matrixInProof_258 κ (x * y - y * x) = matrixInProof_258 κ x * matrixInProof_258 κ y - matrixInProof_258 κ y * matrixInProof_258 κ x := by
  change ∑ l, matrixInProof_73 l _ = (∑ l, matrixInProof_73 l x) * (∑ l, matrixInProof_73 l y) - (∑ l, matrixInProof_73 l y) * ∑ l, matrixInProof_73 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, matrixInProof_73 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (toCIdentity_8 h.symm x y),
    map_sub, map_mul, map_mul]
theorem expEqMatrixZMod (x : Matrix ι ι ℂ) : exp (matrixInProof_258 κ x) = matrixZMod κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, matrixInProof_73 l x) = rankLeMinpoly fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]; exact matrixZModEqOne_2.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => toCIdentity_8 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (matrixInProof_73 l x) = matrixInProof_73 l (exp x) from (NormedSpace.map_exp (matrixInProof_73 (ι := ι) l) (matrixInProof_73 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (divisorsBound _ _).trans (congrArg rankLeMinpoly (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg rankLeMinpoly (funext fun l => if_pos (Finset.mem_univ l)))
theorem diagonalIdentity_6 (a : κ → ι → ℂ) : (rankLeMinpoly fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [rankLeMinpoly, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
theorem matrixZModIdentity_66 (a : ι → ℂ) : matrixZMod κ (P * diagonal a * P') = matrixZMod κ P * diagonal (fun I => ∏ l, a (I l)) * matrixZMod κ P' := by
  rw [matrixZModIdentity_3, matrixZModIdentity_3, ← diagonalIdentity_6 fun _ => a]; rfl
variable (u : P' * P = 1)
include u
theorem matrixZModEqOne_6 : matrixZMod κ P' * matrixZMod κ P = 1 := by rw [← matrixZModIdentity_3, u, matrixZModEqOne_2]
theorem matrixEqDiagonal_3 (a : ι → ℂ) : matrixInProof_258 κ (P * diagonal a * P') = matrixZMod κ P * diagonal (fun I => ∑ l, a (I l)) * matrixZMod κ P' := by
  rw [← mul_one (matrixInProof_258 κ _), ← matrixZModEqOne_6 (mul_eq_one_comm.1 u), ← mul_assoc, ← matrixZModEqMatrix (x := diagonal a) (by rw [mul_assoc, u, mul_one])]
  congr 2
  refine (Finset.sum_congr rfl fun l _ => (congrArg rankLeMinpoly (funext fun j => ?_)).trans (diagonalIdentity_6 (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℂ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
end

variable {D : Dt} {x : MatrixMvPolynomialCondition D.n ℂ}
theorem rankEqTrace (a : MvPolynomialIdealCondition D.L x) : ((natDegreeNeEval_2 (ad D.L ℂ x)).rank : ℂ) = 2⁻¹ * (ad D.L ℂ x ^ 2).trace := by
  have u := (detNeZero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (isKillingDistinct D.L ℂ)⁻¹).trace) (mulIdentity_13 (L := D.L) x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, neg_mul, trace_neg, trace_transpose, trace_mul_cycle (isKillingDistinct D.L ℂ), nonsing_inv_mul _ u,
    one_mul, self_eq_neg] at this
  rw [← traceEqRank_3 (mulIdentity_73 a), natDegreeNeEval_2, trace_smul, trace_add, this, add_zero, smul_eq_mul]

theorem rep : PrimrecSubringCondition := fun D μ a => by
  obtain ⟨G₀, S₀, f1, f2⟩ := cardEqAlgebraMap (mulIdentity_73 a)
  generalize hk : (natDegreeNeEval_2 (ad D.L ℂ μ)).rank = k at G₀ S₀ f1 f2
  obtain ⟨d, B, B', b1Impl, b2Impl, b3Impl⟩ := linearIndependentMemSubmodule (Submodule.span ℂ {w | ∃ x, ∃ G : Matrix (Fin k) (Fin D.n) ℂ, numberFieldHeight (colIdentity D.L ℂ) μ x ∧
    G * ad D.L ℂ x = G ∧ w = singleMemSubmodule G})
  have st : ∀ g ∈ submonoidInProof_4 D.L, B * matrixZMod (Fin k) g * B' * B = B * matrixZMod (Fin k) g := fun g m => ext_iff_vecMul.2 fun w => by
    obtain ⟨-, ⟨g', m', e⟩, -⟩ := withLpEqStar m
    rw [Matrix.mul_assoc, ← vecMul_vecMul w, ← vecMul_vecMul w]
    refine b3Impl _ ((Submodule.mem_comap (f := (matrixZMod (Fin k) g).vecMulLinear)).1 (Submodule.span_le.2 ?_ (b2Impl w)))
    rintro _ ⟨x, G, c, f, rfl⟩
    exact Submodule.subset_span ⟨_, G * g, c.trans ((withLpEqStar m').2.2 x (traceIdentity_13 c a).1), by
      rw [(withLpEqStar m').1.singleIdentity_3 (mul_eq_one_comm.1 e), ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, e, Matrix.mul_one, f],
      matrixZModEqMul_3 G g⟩
  have sd : ∀ y, B * matrixInProof_258 (Fin k) (ad D.L ℂ y) * B' * B = B * matrixInProof_258 (Fin k) (ad D.L ℂ y) := fun y => by
    have := mulEqZero_40 (G := B) (A := matrixInProof_258 (Fin k) (ad D.L ℂ y)) (B := B' * B - 1) fun t => by
      rw [← map_smul, expEqMatrixZMod, ← matrixMapSmulEq, Matrix.mul_sub, ← Matrix.mul_assoc, st _ (expMemSubmonoid _), Matrix.mul_one, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
  have cn : ∀ {M : FlipCondition d ℂ} {M' : Matrix (Fin k → Fin D.n) (Fin k → Fin D.n) ℂ}, M * B = B * M' → M = B * M' * B' :=
    fun e => by rw [← e, Matrix.mul_assoc, b1Impl, mul_one]
  obtain ⟨R, r⟩ : ∃ R : FlipCondition d (PadicPlaces.addSubmonoidInProof D.n ℂ), ∀ g, R.map (polynomialEqMvPolynomial · g) = B * matrixZMod (Fin k) g * B' :=
    ⟨B.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)) * matrixZMod (Fin k) (of fun i j => .X (i, j) : FlipCondition D.n (PadicPlaces.addSubmonoidInProof D.n ℂ)) *
      B'.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)), fun g => by
      refine (Matrix.map_mul (f := MvPolynomial.eval _)).trans ?_
      rw [Matrix.map_mul, aevalIdentity_31]
      congr 3 <;> ext <;> simp⟩
  obtain ⟨inrGt, r'⟩ : ∃ inrGt : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition d ℂ, ∀ y, inrGt y = B * matrixInProof_258 (Fin k) (ad D.L ℂ y) * B' :=
    ⟨⟨⟨fun y => B * matrixInProof_258 (Fin k) (ad D.L ℂ y) * B', fun y z => by rw [addIdentity_2, map_add, Matrix.mul_add, Matrix.add_mul]⟩, fun c y => by
      simp only [matrixMapSmulEq, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨k, d, R, inrGt, fun g m h => ?_, fun y z => ?_, fun y => ?_, fun P P' b c q h u m e w => ?_, spec.2 ?_, fun y c t s => ?_⟩
  · simp only [r, ← Matrix.mul_assoc, st g m, matrixZModIdentity_3]
  · simp only [r', ← Matrix.mul_assoc, sd, colIdentity, mulIdentity_3, matrixIdentity_486, Matrix.mul_sub, Matrix.sub_mul]
  · rw [r, r', cn (expIdentity_57 (sd y)), expEqMatrixZMod]
  · rw [r, r', cn (aevalIdentity_274 (st _ m) q), e, matrixZModIdentity_66, aevalEqDiagonal (matrixZModEqOne_6 u), matrixEqDiagonal_3 u, funext w]
  · have g : G₀ * natDegreeNeEval_2 (ad D.L ℂ μ) = G₀ := by rw [← f2, ← Matrix.mul_assoc, f1, Matrix.one_mul]
    have e : G₀ * ad D.L ℂ μ = (1 : FlipCondition k ℂ) * G₀ := by rw [Matrix.one_mul, ← g, Matrix.mul_assoc, mulIdentity_402 a]
    have m := b3Impl (singleMemSubmodule G₀) (Submodule.subset_span ⟨μ, G₀, .refl, e.trans G₀.one_mul, rfl⟩)
    refine ⟨singleMemSubmodule G₀ ᵥ* B', fun z => ?_, ?_⟩
    · have := detIdentity_50 G₀ (fun _ => S₀) id
      rw [← m, ← vecMul_vecMul, z, zero_vecMul,    zero_vecMul, f1] at this
      exact zero_ne_one (this.trans det_one)
    rw [r', ← vecMul_vecMul, ← vecMul_vecMul,      vecMul_vecMul _ B', m, matrixEqTrace_4 e, smul_vecMul, trace_one, Fintype.card_fin]
  obtain ⟨w, finsuppStrictBound, w1Impl⟩ := spec.1 s
  obtain ⟨P, P', v, u, e, v1⟩ := mulEqDiagonal_8 c
  obtain ⟨I, i⟩ := ne_iff.1 (show w ᵥ* B ᵥ* matrixZMod (Fin k) P ≠ 0 from fun z => finsuppStrictBound (by
    rw [← vecMul_one w, ← b1Impl, ← Matrix.mul_one B, ← matrixZModEqOne_6 (mul_eq_one_comm.1 u), ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, z,
      zero_vecMul, zero_vecMul]))
  have k1Impl := congrFun (congrArg (· ᵥ* B ᵥ* matrixZMod (Fin k) P) w1Impl) I
  have mvPolynomialInProof : ∀ (z f : _ → ℂ), (z ᵥ* (matrixZMod (Fin k) P * diagonal f * matrixZMod (Fin k) P') ᵥ* matrixZMod (Fin k) P) I = (z ᵥ* matrixZMod (Fin k) P) I * f I := fun z f => by
    rw [vecMul_vecMul, mul_assoc, matrixZModEqOne_6 u, mul_one, ← vecMul_vecMul, vecMul_diagonal]
  beta_reduce at k1Impl
  rw [vecMul_vecMul w, r', sd, e, matrixEqDiagonal_3 u, ← vecMul_vecMul w, mvPolynomialInProof, smul_vecMul, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_comm,
    mul_left_inj' i] at k1Impl
  have k2Impl := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun l => v (I l)) (g := fun _ => 1) fun l _ => by have := v1 (I l); omega).1
    (Int.cast_injective (α := ℂ) (by simpa using k1Impl))
  obtain ⟨_, ⟨x, G, c', f, rfl⟩, z⟩ := Set.not_subset.1 (mt (Submodule.span_le (p := LinearMap.ker
    (matrixZMod (Fin k) (natDegreeNeEval_2 (ad D.L ℂ y))).vecMulLinear)).2 fun l => i (by
      have := mvPolynomialInProof (w ᵥ* B) fun J => ∏ l, ((2 : ℂ)⁻¹ • ((fun i => (v i : ℂ)) ^ 2 + fun i => (v i : ℂ))) (J l)
      rw [← matrixZModIdentity_66, show P * _ * P' = natDegreeNeEval_2 (ad D.L ℂ y) from (map_smul (ringHomEqSupport u) _ _).trans (by rw [map_add, map_pow, e]; rfl),
        show _ ᵥ* _ ᵥ* _ = 0 from l (b2Impl w), Finset.prod_eq_one fun l m => by norm_num [show v (I l) = 1 from k2Impl l m],
        mul_one, zero_vecMul] at this
      exact this.symm))
  obtain ⟨J, j⟩ := ne_iff.1 (mt (matrixZModEqMul_3 G _).trans z)
  obtain ⟨S, s⟩ := finrankLeMinpoly (A := natDegreeNeEval_2 (ad D.L ℂ x)) (B := natDegreeNeEval_2 (ad D.L ℂ y)) (by
    have := mulIdentity_483 (G.one_mul.trans f.symm)
    rw [natDegreeNeEval_2, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, Matrix.one_mul] at this
    rw [Nat.cast_injective ((rankEqTrace c).trans (t ▸ (rankEqTrace a).symm)), hk, ← Fintype.card_fin k,
      ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 j.isUnit), this, Matrix.mul_assoc]
    generalize natDegreeNeEval_2 (ad D.L ℂ x) * natDegreeNeEval_2 (ad D.L ℂ y) = X
    rw [show (G * X).submatrix id J = G * (X * (1 : FlipCondition D.n ℂ).submatrix id J) from Matrix.ext fun _ _ => by
      simp [Matrix.mul_apply, one_apply]]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  exact c'.trans (topInProof (traceIdentity_13 c' a).1 c ((traceIdentity_13 c' a).2.trans t.symm) s)

open MvPolynomial in
theorem idealInclusion : SubringNumberFieldCondition := fun D d R x x' l h => expIdentity_106 fun j => by
  let Y : FlipCondition d (MvPolynomial (Fin D.n) ℂ) := of fun a b => ∑ i, R (Pi.single i 1) a b • .X i
  have r : ∀ y a b, ∑ i, R (Pi.single i 1) a b * y i = R y a b := fun y a b => by
    rw [← congrArg (R · a b) (Finset.univ_sum_single y), map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_one (y i), ← smul_eq_mul (y i), Pi.single_smul', map_smul]; simp [mul_comm]
  have e : ∀ y, (MvPolynomial.eval y).mapMatrix Y = R y := fun y => Matrix.ext fun a b => by simp [Y, r]
  obtain ⟨τ, β, s, Q, i, f⟩ := mulEqSubring ℚ (Y ^ j).trace
  have t : ∀ y, (R y ^ j).trace = ∑ b ∈ s, β b * MvPolynomial.aeval y (Q b) := fun y => by
    rw [← e, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, f]
    simp [MvPolynomial.aeval_def]
  rw [t, t]
  refine Finset.sum_congr rfl fun b m => congrArg _ (h _ fun a => MvPolynomial.ext _ _ fun ν => ?_)
  let v := (ad D.L ℚ a).map MvPolynomial.C *ᵥ (MvPolynomial.X : _ → MvPolynomial _ ℚ)
  let δ := ∑ i, (v i).map (algebraMap ℚ ℂ) • pderiv (R := ℂ) i
  have k : ∀ p, δ p = ∑ i, (v i).map (algebraMap ℚ ℂ) * pderiv i p := fun p =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial _ ℂ) (M := MvPolynomial _ ℂ)) _ _) p).trans (Finset.sum_apply _ _ _)
  have := traceEqZero_10 δ (Y := Y) (Z := (R fun i => a i).map MvPolynomial.C) (Matrix.ext fun p q => MvPolynomial.funext fun y => by
    refine .trans ?_ (congrFun₂ (show R (colIdentity D.L ℂ (fun i => a i) y) = (MvPolynomial.eval y).mapMatrix _ by
      rw [l, map_sub, map_mul, map_mul, e]; congr 2 <;> ext <;> simp) p q)
    rw [← r, map_apply, show Y p q = _ from of_apply _ _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, k, Fintype.sum_eq_single i fun _ h => by rw [pderiv_X_of_ne h.symm, mul_zero], pderiv_X_self, mul_one,
      MvPolynomial.smul_eval]
    exact congrArg _ (by simp [v, colIdentity, mulVec, dotProduct, ad, Matrix.sum_apply])) j
  rw [f, map_sum] at this
  refine linearIndependent_iff'.1 i s (fun b => (∑ i, pderiv i (Q b) * v i).coeff ν) (.trans (Finset.sum_congr rfl fun b _ => ?_)
    ((MvPolynomial.coeff_sum s _ ν).symm.trans (congrArg (·.coeff ν) this))) b m
  rw [Derivation.map_smul, k, MvPolynomial.coeff_smul, Algebra.smul_def, mul_comm, ← MvPolynomial.coeff_map, map_sum]
  exact congrArg (fun P : MvPolynomial _ ℂ => β b * P.coeff ν) (Finset.sum_congr rfl fun i _ => by rw [map_mul, pderiv_map, mul_comm])

end PureShimura.FlipClosedCondition.K
