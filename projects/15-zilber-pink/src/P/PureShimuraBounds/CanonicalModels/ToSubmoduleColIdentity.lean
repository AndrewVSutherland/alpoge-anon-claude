import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.CanonicalModels.EvalDistinct
import P.PureShimuraBounds.CanonicalModels.TailMetric
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.CanonicalModels.ContinuousIdMapMatrixApplyTheory
open PureShimura PureShimuraBounds.K MvPolynomial
theorem evalIdentity_270 {σ : Type} [Fintype σ] {j : ℕ} {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by rw [← p (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem aevalInProof_7 {Z r : ℕ} {P : MvPolynomial (Fin r) ℂ} (z : ContainsSpecialLinearImpl Z) (l : r ≤ Z) (p : matrixInProof_9 Z P) {x : Fin r → ℂ} (s : ∀ i, IsAlgebraicSubringCondition Z (x i)) :
    IsAlgebraicSubringCondition (A 1 Z) (eval x P) := by
  have : mulIdentity (cardGt z) r 0 := ⟨l⟩
  have : CsImpl ℂ (cardGt z) x 0 := ⟨fun y => s y.1⟩
  have := valuationSubringInProof.aevalEqEval (s := cardGt z) p
  exact impOfNatLe (K.integralBound (K := ℂ) (cardGt z) 99 (b := eval x P) (by decide) ()) (cardGtMvPolynomial z 99)
theorem mulIdentityCardGt_5 {Z j r : ℕ} (z : ContainsSpecialLinearImpl Z) (l : j ≤ Z) {x : Fin r → ℂ} (s : ∀ i, IsAlgebraicSubringCondition Z (x i)) (I : Fin j → Fin r) :
    IsAlgebraicSubringCondition (A 1 Z) (∏ l, x (I l)) := by
  have : mulIdentity (cardGt z) j 0 := ⟨l⟩
  have : ∀ i, CsImpl ℂ (cardGt z) (x i) 0 := fun i => ⟨fun _ => s i⟩
  exact impOfNatLe (K.integralBound (K := ℂ) (cardGt z) 99 (b := ∏ l, x (I l)) (by decide) ()) (cardGtMvPolynomial z 99)
theorem toSubmoduleColIdentity (boundedDegreePolynomial : SubringBaseCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (pr : InvariantKernel.ClosureRangeCondition) (normLeC : SubringBaseCondition_3) {F : ℕ → ℕ} (g : submoduleCompletion F) (wr : SubringMatrixCondition F) : CasesZeroCondition_2 F := by
  intro D R q h B l M m v m0 mBImpl
  obtain ⟨w, r, η, d, sz, primeInProof, va⟩ := h B l M m v m0 mBImpl
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  obtain ⟨t, P, t0, hP⟩ := wr D R q h (F B) (l.trans (succHG g B)) M w r η β (subringInProof_92 v (succHG g B)) sz primeInProof
    (fun B' b => va B' ((succHG g B).trans b)) hβ
  have subgroupNormSq : submoduleCompletion (casesZero F) := submoduleCompletion_4 g (j := 99) (by omega)
  have subgroupInProof_16 : ∀ x, F x ≤ casesZero F x := matrixEqTrace g (j := 1) (k := 99) (by omega)
  generalize casesZero F = G at hP subgroupNormSq subgroupInProof_16 ⊢
  have a1 : ∀ x, A 1 x ≤ G x := fun x => (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) x).trans (subgroupNormSq.le x)
  have top : ∀ x, G (G (G x)) ≤ casesZero G x := matrixEqTrace subgroupNormSq (j := 3) (k := 99) (by omega)
  have nz : ∀ y ∈ D.X, ∃ I, eval (η y) (P I) ≠ 0 := fun y x => (IsHomogeneousMaxSizeTheory.imm c boundedDegreePolynomial v.1 v.2.1 primeInProof.2 x).imp fun I n =>
    right_ne_zero_of_mul (((hP I).2.2 y x).symm.trans_ne (pow_ne_zero w n))
  obtain ⟨k, k1Impl, e, u, θ, u0, normIff, hθ⟩ := IsHomogeneousMaxSizeTheory.evalDistinct_14 normLeC v.1 v.2.1 primeInProof.2 (Nat.succ_pos _) (Q := P) (fun I => ⟨(hP I).1, fun t' =>
    IsHomogeneousMaxSizeTheory.valuationBound_31 (pr D M w r η β I v.1 v.2.1 (IsHomogeneousMaxSizeTheory.subringGt_2 primeInProof.2) hβ).2.1 (t' / t) fun y x =>
      ((congrArg (t' / t * ·) ((hP I).2.2 y x)).trans (by rw [← mul_assoc, div_mul_cancel₀ _ t0])).symm⟩) nz
  have b : ContainsSpecialLinearImpl (F B) := q.sd.1.trans (l.trans (succHG g B))
  have : mulIdentity (cardGt b) w 0 := ⟨le_of_add_le_left sz⟩
  have : mulIdentity (cardGt b) r 0 := ⟨le_of_add_le_right sz⟩
  have : mulIdentity (cardGt b) (W.existsFderivContDiff D) 0 := ⟨((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans (q.sd.2.1.1.trans (l.trans (succHG g B)))⟩
  have n1 : w * (W.existsFderivContDiff D + 1) + 1 ≤ A 1 (F B) := containsSpecialLinearIntermediate b _
  have n2Impl : w * (w * (W.existsFderivContDiff D + 1) + 1) + (Fintype.card (Fin (W.existsFderivContDiff D + 1) → Fin r) + r ^ (w * (W.existsFderivContDiff D + 1) + 1)) ≤ A 1 (F B) := containsSpecialLinearIntermediate b _
  refine ⟨_, k, θ, d.mul_right _, (((Nat.add_le_add_left k1Impl _).trans n2Impl).trans (a1 _)).trans
    ((subgroupNormSq.mono ((subgroupInProof_16 B).trans (succHG subgroupNormSq _))).trans (top B)), normIff, fun B' l' y cm => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨I, n⟩ := nz y cm.1.1
    obtain ⟨Q, q1Impl, q2Impl⟩ := normIff.1.2.2.2.2 1 (fun y => eval (η y) (P I)) (by rw [mul_one]; exact IsHomogeneousMaxSizeTheory.subringGtMvPolynomial (IsHomogeneousMaxSizeTheory.subringGt_2 primeInProof.2) (hP I).1)
    refine n ((q2Impl y cm.1.1).trans ?_)
    rw [z, eval_zero]
    exact q1Impl.coeff_eq_zero (by simp)
  obtain ⟨-, s, s0, hs⟩ := va B' l' y cm
  have m1 : G (F B) ≤ G (F B') := subgroupNormSq.mono (g.mono l')
  have z : ContainsSpecialLinearImpl (G (F B')) := b.trans ((succHG subgroupNormSq _).trans m1)
  have hs' := fun i => impOfNatLe (hs i) (succHG subgroupNormSq _)
  refine ⟨s ^ (w * (W.existsFderivContDiff D + 1) + 1) / u, div_ne_zero (pow_ne_zero _ s0) u0, fun i =>
    impOfNatLe (R := A 1 (G (F B'))) ?_ ((a1 _).trans ((subgroupNormSq.mono (subgroupNormSq.mono (subgroupInProof_16 B'))).trans (top B')))⟩
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ u0]
  rcases e i with I | I
  · rw [Sum.elim_inl, ← evalIdentity_270 (hP I).1]
    exact aevalInProof_7 z ((le_of_add_le_right sz).trans ((succHG subgroupNormSq _).trans m1))
      ⟨(hP I).1.totalDegree_le.trans (n1.trans ((a1 _).trans m1)), fun μ => impOfNatLe ((hP I).2.1 μ) m1⟩ hs'
  · have := mulIdentityCardGt_5 z (n1.trans ((a1 _).trans m1)) hs' I
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    simpa only [Sum.elim_inr, map_prod, eval_X] using this

end PureShimuraBounds.CanonicalModels.ContinuousIdMapMatrixApplyTheory
