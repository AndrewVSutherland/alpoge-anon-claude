import P.PureShimuraBounds.CanonicalModels.SynthInstanceEqInvMulIffMulEq
import P.PureShimuraVarieties.GaloisActionOnPoints.PosOfDvdOfPosIsPreconnectedConnectedComponentIn

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.CanonicalModels.MaxSizeSynthInstanceTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
open InvariantKernel.J (subMembership_6 maxIdentity)
variable {D : Dt} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : PureShimura.F.CanonicalHeightsImpl) (boundedDegreePolynomial : SubringBaseCondition) (it : mvPolynomialInProof_2.MvPolynomialTopCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition)
open GaloisActionOnPoints.EqOfNhdsWithinFgIffTheory (subMembershipLePow existsSubringIdeal subringIdentity_9)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
open AckLeAckLtAckRightTheory K.P

omit [Fintype κ] in
theorem matrixIdentity_152 {x : κ → ℂ} {c : ℂ} (h : expAevalIdentity Z x) (n : c ≠ 0) : expAevalIdentity Z fun i => c * x i :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left n), s * c⁻¹, mul_ne_zero a (inv_ne_zero n), fun i => by
    rw [mul_assoc, inv_mul_cancel_left₀ n]; exact b i⟩
theorem valuationStrictBound {G : Matrix (Fin r) (Fin r) ℝ} {y : Fin r → ℝ} (z : ContainsSpecialLinearImpl Z) (l : r ≤ Z) (a : MvPolynomialMatrixCondition ℝ Z G) (b : MvPolynomialMatrixCondition ℝ Z y) :
    MvPolynomialMatrixCondition ℝ (A 1 Z) (G *ᵥ y) :=
  have : mulIdentity (cardGt z) r 0 := ⟨l⟩
  have : CsImpl ℝ (cardGt z) G 0 := ⟨a⟩
  have : CsImpl ℝ (cardGt z) y 0 := ⟨b⟩
  monotoneIterateOfIdLe (K.integralBound (cardGt z) 99) (cardGtMvPolynomial z 99)
variable (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition)
include lv addBound_3 mulVecLinArithmeticAction lieClosure
theorem subgroupEquivArithmeticAction {γ : memPts D.n} {y} (z : ContainsSpecialLinearImpl Z) (n : D.n ≤ Z) (h : γ ∈ D.subMembership M) (s : ∀ i j, |γ.1 i j| ≤ Z) (c : subgroupEquiv_3 D Z y) :
    subgroupEquiv_3 D (A 1 Z) (arithmeticAction γ y) := by
  obtain ⟨-, -, a, b, -⟩ := mulVecLinArithmeticAction D D _ _ y ((lv D 3).2 γ (canonicalHeightsMulNonneg h))
    (L.submoduleSpanInduction (addBound_3 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩).2.2.2.2.1)
  rw [show matrixInProof_4 (algebraMapIffMul γ) = L.idealIdentity ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨((lieClosure D).2.1 _ (mvPolynomialInProof_2.arithmeticActionMembership lv h c.1.1)).2 ((congrArg (D.minpolyIdentity · _) b).trans (a.trans (((lieClosure D).2.1 y c.1.1).1 c.1))),
    valuationStrictBound z n (fun x => subringInProof_14 (s x.1 x.2.1) (le_trans (by decide) z)) c.2⟩
include boundedDegreePolynomial it ho
theorem matrixIdentity_107 (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (g : submoduleCompletion F) : SubringCoreConditionCondition F := fun D R q B b M w r η m l u v γ h => by
  have z : ContainsSpecialLinearImpl B := le_trans q.sd.1 b
  have a1 := succHG g B
  have a2 := succHG g (F B)
  have a3 := succHG g (F (F B))
  have a4Impl := succHG g (F (F (F B)))
  have hSubringIdentity_5 : ∀ i, D.subringInProof_4 M w (η · i) := fun i => by
    have := (u.2.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
    rwa [mul_one] at this
  have ltAckRightAck : D.subMembership M ≤ D.subMembership 3 := subMembershipLePow m.2.1
  obtain ⟨δ, t1, t2, t3Impl⟩ : ∃ δ ∈ D.subMembership 3, γ * δ⁻¹ ∈ D.subMembership M ∧ ∀ i j, |δ.1 i j| ≤ F B :=
    let ⟨t, a, _, c⟩ := (q.gen B b M m).2 γ⁻¹ (subMembershipLePow (one_dvd 3) (inv_mem h))
    ⟨t⁻¹, inv_mul_cancel_right t⁻¹ γ ▸ mul_mem (ltAckRightAck c) h, inv_mem_iff.1 (by rwa [_root_.mul_inv_rev, inv_inv]), fun i j => (a i j).2⟩
  have efImpl : ∀ β y, (fun i => AutomorphicForms.idealInProof D β w (η · i) y) = fun i => (D.castGt (AutomorphicForms.adjoinEqA D β) y ^ w)⁻¹ * η (arithmeticAction β y) i := fun β y =>
    funext fun i => div_eq_inv_mul _ _
  have : mulIdentity (cardGt z) w 0 := ⟨le_trans (by omega) l⟩
  have z' : 65536 ≤ B := z
  obtain ⟨τ, P, -, hP⟩ := oneNeZeroZeroLe lv boundedDegreePolynomial it ho (Z := F (F (F (F B)))) (j := 1) (f := fun y i => AutomorphicForms.idealInProof D γ w (η · i) y) m.1
    (le_trans z (by omega)) (by rw [Fintype.card_fin]; omega) u.2 
    (fun i => by rw [mul_one]; exact ((mulBoundInProof D).2.2 _ _ _ (canonicalHeightsMulNonneg h)).2.1 _ (hSubringIdentity_5 i))
    ⟨by simpa using u.2.1, fun j φ a => by
      rw [mul_one] at a
      obtain ⟨P, p1, p2⟩ := (u.2.2 j φ).1 ⟨a.1, fun β e => a.2 β (ltAckRightAck e)⟩
      refine (hb p1).imp fun C c y e => le_of_eq_of_le (congrArg _ ?_) (c _)
      simp only [efImpl]
      rw [hom p1, ← p2 _ (mvPolynomialInProof_2.arithmeticActionMembership lv h e), ← existsSubringIdeal cn a h e, AutomorphicForms.idealInProof, inv_pow, ← pow_mul, div_eq_inv_mul]⟩
    (fun k e _ => subringEqOne lv g q b m (e.trans (submoduleMatrix_10 g (containsSpecialLinearIntermediate z _)))) fun y c => ⟨c.1.1, (v _ (by omega) y c).mono a4Impl, by
      rw [← funext fun i => subringIdentity_9 cn (hSubringIdentity_5 i) t1 t2 c.1.1, efImpl]
      exact matrixIdentity_152 (v _ (by omega) _ ((subgroupEquivArithmeticAction lv addBound_3 mulVecLinArithmeticAction lieClosure (le_trans z (by omega)) (q.sd.2.1.1.trans (by omega)) t1
        (fun i j => (t3Impl i j).trans (Nat.cast_le.2 a2)) c).mono (submoduleMatrix_10 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (AutomorphicForms.P.valuationSubringValuation cn (canonicalHeightsMulNonneg t1) c.1.1).1))⟩
  obtain ⟨N, n1, n2Impl⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, (∀ i a, IsAlgebraicSubringCondition (A 4 (F (F (F (F B))))) (N i a)) ∧
      ∀ y ∈ D.X, ∀ i, AutomorphicForms.idealInProof D γ w (η · i) y = ((τ • N) *ᵥ η y) i :=
    ⟨fun i a => (P i).coeff (.single a 1), fun i a => (hP i).2.1 _, fun y e i => ((hP i).2.2 y e).trans (by
      rw [isHomogeneousMemAlgebraMap (hP i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)⟩
  have finrankEqSubmodule : ∀ n, ∀ y ∈ D.X, ∀ i, AutomorphicForms.idealInProof D (γ ^ n) w (η · i) y = ((τ • N) ^ n *ᵥ η y) i := fun n => by
    induction n with
    | zero => exact fun y e i => by rw [pow_zero, pow_zero, one_mulVec]; exact existsSubringIdeal cn (hSubringIdentity_5 i) (one_mem _) e
    | succ n ih =>
      intro y e i
      rw [pow_succ, ← GaloisActionOnPoints.K.subringIdentity_14 cn _ h e, AutomorphicForms.idealInProof, ih _ (mvPolynomialInProof_2.arithmeticActionMembership lv h e), pow_succ, ← mulVec_mulVec, ← funext (n2Impl y e)]
      simp only [AutomorphicForms.idealInProof, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  obtain ⟨n, n0, nlImpl, nm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (maxIdentity lv m.1).2.1.ne' h
  have dt := congrArg det (show (τ • N) ^ n = 1 from Matrix.ext fun i a => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 u.1 (((τ • N) ^ n - 1) i) (funext fun y => (Finset.sum_apply _ _ _).trans
      ((congrFun (sub_mulVec _ _ (η y)) i).trans (sub_eq_zero.2 ((finrankEqSubmodule n y y.2 i).symm.trans
        ((existsSubringIdeal cn (hSubringIdentity_5 i) nm.1.1 y.2).trans (congrFun (one_mulVec _) i).symm))))) a))
  rw [det_pow, det_smul, det_one, Fintype.card_fin] at dt
  replace nlImpl := nlImpl.trans ((maxIdentity lv m.1).2.2.trans (ixImpl g (ofNatLeSubsemiringDep q.sd b) m))
  have ackBound_2 := CanonicalModels.rBound_3 4 (F (F (F (F B))))
  have e : A 5 (A 4 (F (F (F (F B))))) ≤ F^[9] B := (addIdentity_20 _ _ _).trans_le ((g.le _).trans (matrixEqTrace g (j := 5) (k := 9) (by omega) B))
  generalize A 4 _ = Y at n1 ackBound_2 e
  have y : ContainsSpecialLinearImpl Y := le_trans z (by omega)
  refine ⟨τ • N, fun i a => ?_, n2Impl⟩
  have : mulIdentity (cardGt y) r 0 := ⟨show r ≤ Y by omega⟩
  have : mulIdentity (cardGt y) n 0 := ⟨show n ≤ Y by omega⟩
  have : CsImpl ℂ (cardGt y) N 0 := ⟨fun x => n1 x.1 x.2.1⟩
  have evalIdentity_4 : addSubmonoidInProof ℂ ((cardGt y).mvPolynomialInProof_3 99) fun p : Unit × ℂ => (p.2 ^ r * N.det) ^ n - 1 := natDegreeNeEval_2 _ 99
  have : CsImpl ℂ (sAImpl y) τ 2 := ⟨monotoneIterateOfIdLe (ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit ℂ _ ((cardGt y).factorialBoundIdentity 99) (Nat.zero_le _) (subgroupEquivEval _ _ 99) () τ (·.elim)
    (polynomialNotForall evalIdentity_4 (sub_eq_zero.2 dt) ⟨0, by simp [i.pos.ne', n0.ne']⟩)) ((monotoneInProof_9 1 (cardGtMvPolynomial y 99)).trans_eq (addIdentity_20 1 1 Y))⟩
  have : CsImpl ℂ (sAImpl y) (N i a) 0 := ⟨fun _ => n1 i a⟩
  have := K.integralBound (K := ℂ) (sAImpl y) 5 (b := τ * N i a)
  exact impOfNatLe (this ()) e

end PureShimuraBounds.CanonicalModels.MaxSizeSynthInstanceTheory
