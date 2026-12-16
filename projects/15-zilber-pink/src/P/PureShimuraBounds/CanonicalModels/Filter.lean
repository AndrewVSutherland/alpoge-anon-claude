import P.PureShimuraBounds.CanonicalModels.SMemEval
import P.PureShimuraBounds.CanonicalModels.SubgroupEquivAevalIff
import P.PureShimuraBounds.CanonicalModels.TailMetric
import P.PureShimuraBounds.CanonicalModels.EvalDistinct
import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial Filter Topology AlgebraicCoordinates.K
open W (existsFderivContDiff aevalIff_2)
open MaxSizeSynthInstanceTheory (hom)
variable {D : Dt} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {y₀ : MatrixMvPolynomialCondition D.n ℝ}
  {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {𝒞 : MatrixMvPolynomialCondition D.n ℝ → Prop}
open MaxSizeSynthInstanceTheory (subringEqOne ixImpl oneNeZeroZeroLe hb matrixIdentity_152)
open InvariantKernel.J (subMembership_6 maxIdentity)
structure filterInProof_5 : Prop where
  (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) (boundedDegreePolynomial : SubringBaseCondition) (it : mvPolynomialInProof_2.MvPolynomialTopCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (ja : AlgebraicCoordinates.CharZeroMvPolynomialCondition_3)
  (pr : InvariantKernel.ClosureRangeCondition) (id : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) (dg : IsHomogeneousCondition_3) (li : SubringAevalIffCondition)
variable {F : ℕ → ℕ}
theorem impNorm (M3Impl : 3 ∣ M) (h : mvPolynomialInProof_2.submoduleInProof_3 D M η w) : TrdegOverCondition D w η := ⟨h.1, fun j f a =>
  let ⟨_, p1, p2⟩ := (h.2 j f).1 (subringInProof_38 a M3Impl); (hb p1).imp fun _ c y m => (congrArg norm (p2 y m)).trans_le (c _)⟩
theorem subMemSubmodule (g : submoduleCompletion F) {R : ℕ} (z : ContainsSpecialLinearImpl R) : ∃ L : ℕ → ℕ, Monotone L ∧ L 0 = R ∧ (∀ i, L (i + 1) = F (L i)) ∧ (∀ i, ContainsSpecialLinearImpl (L i)) ∧
    (∀ i k, k ≤ 9 → A k (L i) ≤ L (i + 1)) ∧ ∀ i, L i = F^[i] R :=
  ⟨fun i => F^[i] R, fun _ _ h => matrixEqTrace g h R, rfl, fun i => Function.iterate_succ_apply' F i R, fun i => le_trans z (matrixEqTrace g i.zero_le R),
    fun i _ h => ((monotoneIterateOfIdLeLtAckRightLe_2 h _).trans (g.le _)).trans_eq (Function.iterate_succ_apply' F i R).symm, fun _ => rfl⟩
theorem logHeightLeFinrank_2 {e N K : ℕ} (z : ContainsSpecialLinearImpl Z) (a : e ≤ Z) (b : w ≤ Z) (c : r ≤ Z) (d : N ≤ Z) (k : K ≤ Z) : w * (N.factorial ^ 2 * K) ≤ A 1 Z ∧
    e + 1 + 1 ≤ A 1 Z ∧ (e + 1) * (N * (w * (e + 1) + 1) ^ e + 1) ≤ A 1 Z ∧ w * (e + 1) + 1 ≤ A 1 Z ∧ r ^ (e + 1) ≤ A 1 Z ∧
      (r + r) * (w * N) + (w * K + w * K) ≤ A 1 Z ∧ w * K + (N + r ^ K) ≤ A 1 Z :=
  have : mulIdentity (cardGt z) e 0 := ⟨a⟩
  have : mulIdentity (cardGt z) w 0 := ⟨b⟩
  have : mulIdentity (cardGt z) r 0 := ⟨c⟩
  have : mulIdentity (cardGt z) N 0 := ⟨d⟩
  have : mulIdentity (cardGt z) K 0 := ⟨k⟩
  ⟨containsSpecialLinearIntermediate z _, containsSpecialLinearIntermediate z _, containsSpecialLinearIntermediate z _, containsSpecialLinearIntermediate z _, containsSpecialLinearIntermediate z _, containsSpecialLinearIntermediate z _, containsSpecialLinearIntermediate z _⟩
theorem analyticAtLeTrans (H : filterInProof_5) (sumLeMul : SubgroupEquivSubalgebraCondition (A 20)) (g : submoduleCompletion F) : SubringMatrixCondition F := fun D R q hs B b M w r η β m l u v hβ => by
  obtain ⟨L, finsuppAntidiagIffDegree, analyticAtInProof, leCiSupBddAboveRangeLe, factorialBoundIdentity, la, li⟩ := subMemSubmodule g (le_trans q.sd.1 b)
  have lb : ∀ i, B ≤ L i := fun i => analyticAtInProof.ge.trans (finsuppAntidiagIffDegree i.zero_le)
  have sd := fun i => ofNatLeSubsemiringDep q.sd (b.trans (lb i))
  have w1Impl := fun i => (le_of_add_le_left l).trans (lb i)
  have r1 := fun i => (le_of_add_le_right l).trans (lb i)
  have e1 : ∀ i, existsFderivContDiff D ≤ L i := fun i => ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (sd i).2.1.1
  obtain ⟨cd, c⟩ := ex H.colIdentity hβ
  obtain ⟨y₀, c₀⟩ : ∃ y, subgroupEquiv_3 D (L 2) y := by_contra fun n => one_ne_zero (subringEqOne H.lv g q b m (Nat.zero_le _) (subringGtC 1)
    (fun y c => absurd ⟨y, by rwa [leCiSupBddAboveRangeLe, leCiSupBddAboveRangeLe, analyticAtInProof]⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨α, a1, -, finrankEqProd⟩ := sumLeMul D _ y₀ (sd 2) c₀
  replace a1 : subalgebraInProof_3 (L 5) α := subalgebraInProof_36 a1 (by rw [li 5, li 2]; exact (powBoundInProof_5 g (n := 3) (by omega) _).trans_eq (Function.iterate_add_apply F 3 2 B).symm)
  obtain ⟨δ, h⟩ := existsDetNatAbs c H.ja finrankEqProd.1.1 (fun i k => lamDvdS (a1 i k)) (Nat.factorial_pos _)
  have q0 := mul_pos (Nat.pow_pos (n := 2) (L 5).factorial_pos) (detPos_2 (D := D))
  have m1 : subringInProof (M * _) (L 6) := ⟨mul_pos m.1 q0, m.2.1.mul_right _, (logHeightLeFinrank_2 (factorialBoundIdentity 5) (e1 5) (m.2.2.trans (lb 5)) (r1 5) le_rfl
    ((detBound_3 (sd 4)).trans (la 4 1 (by omega)))).1.trans (la 5 1 (by omega))⟩
  generalize (L 5).factorial ^ 2 * _ = q₀ at h q0 m1
  obtain ⟨_, r', η', ⟨a, rfl⟩, l', u', v'⟩ := hs _ (b.trans (lb 6)) _ w m1 u.2.1 (w1Impl 6)
  rw [← leCiSupBddAboveRangeLe] at l'
  have a0 : 0 < a := Nat.pos_of_mul_pos_left u'.2.1
  have a7 : a ≤ L 7 := (Nat.le_mul_of_pos_left a u.2.1).trans (le_of_add_le_left l')
  obtain ⟨-, s1, s2, s3Impl, s4Impl, -⟩ := logHeightLeFinrank_2 (factorialBoundIdentity 8) (e1 8) (w1Impl 8) (r1 8) le_rfl le_rfl
  have dimInProof_3 := la 8 1 (by omega)
  have starIdentity_2 : ∀ k ≤ A 1 (L 9), ∀ f, D.subringInProof_4 (M * q₀) k f → (∀ y, subgroupEquiv_3 D (L 11) y → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun k p f a => by
    rw [leCiSupBddAboveRangeLe, leCiSupBddAboveRangeLe]
    exact subringEqOne H.lv g q (b.trans (lb 9)) (subringInProof_92 m1 (finsuppAntidiagIffDegree (by omega))) (p.trans ((la 9 1 (by omega)).trans_eq (leCiSupBddAboveRangeLe 9))) a
  have im := fun y => imm (y := y) c H.boundedDegreePolynomial m.1 m.2.1 u.2
  have d1 := impNorm m.2.1 u.2
  have t : ∀ f : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ, (∀ i, D.subringInProof_4 (M * q₀) w (f · i)) → TrdegOverCondition D w f → (∀ y, subgroupEquiv_3 D (L 11) y → expAevalIdentity (L 13) (f y)) →
      TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (L 15)) 1 η' fun y i => f y i ^ a := fun f x y z => (oneNeZeroZeroLe H.lv H.boundedDegreePolynomial H.it H.ho (𝒞 := subgroupEquiv_3 D (L 11)) m1.1 (factorialBoundIdentity 14)
    ⟨(le_of_add_le_right l').trans (finsuppAntidiagIffDegree (by omega)), le_trans (by decide) (factorialBoundIdentity 14), (Fintype.card_fin r).trans_le (r1 14)⟩ u'.2
    (fun i => by rw [mul_one, mul_comm w]; exact subringGtPow (x i) a) (by rw [mul_one]; exact mulGtPow_2 y a0)
    (fun k p => starIdentity_2 k ((p.trans (by rw [mul_one]; exact Nat.le_add_left _ _)).trans
      (logHeightLeFinrank_2 (factorialBoundIdentity 9) (e1 9) (w1Impl 9) (r1 9) le_rfl (a7.trans (finsuppAntidiagIffDegree (by omega)))).2.2.2.2.2.1))
    fun x p => ⟨p.1.1, (v' _ (finsuppAntidiagIffDegree (by omega)) x p).mono ((leCiSupBddAboveRangeLe 11).ge.trans (finsuppAntidiagIffDegree (by omega))),
      (powBoundInProof_433 (factorialBoundIdentity 13) (a7.trans (finsuppAntidiagIffDegree (by omega))) (z x p)).mono (la 13 1 (by omega))⟩).mono fun _ p => impOfNatLe p (la 14 4 (by omega))
  obtain ⟨k, mvPolynomialInProof, jt⟩ := valuationLtOne_7 (factorialBoundIdentity 15) a0 ⟨a7.trans (finsuppAntidiagIffDegree (by omega)), (le_of_add_le_right l').trans (finsuppAntidiagIffDegree (by omega))⟩
    (t η (fun i => subringInProof_38 (subringGt_2 u.2 i) (dvd_mul_right _ _)) d1 fun y p => (v _ (lb 11) y p).mono ((leCiSupBddAboveRangeLe 11).ge.trans (finsuppAntidiagIffDegree (by omega))))
    (t (fun y i => δ y ^ w * η (aevalIff_2 α y) i) (fun i => h.isHomogeneousIdentity M w _ (subringGt_2 u.2 i)) (aevalIffGt_3 c H.ja finrankEqProd.1.1 h u.2.1 (fun i => (subringGt_2 u.2 i).1.1) im
      fun M j f p a => (H.dg D w _ η d1).2 _ _ j f (maxIdentity H.lv p) (subMembership_6 a)) fun y p => matrixIdentity_152 ((v _ (lb 12) _ ((subgroupEquivAevalIff H.addBound_3 H.mulVecLinArithmeticAction H.lieClosure (sd 11)
        finrankEqProd.1.1 (subalgebraInProof_36 a1 (finsuppAntidiagIffDegree (by omega))) p).mono (la 11 1 (by omega)))).mono (leCiSupBddAboveRangeLe 12).ge) (pow_ne_zero w (h.ne.1 y p.1.1).1))
  obtain ⟨I₀, n₀⟩ := im y₀ c₀.1.1
  have hMinpolyNatDegree := dimInProof_3.trans (finsuppAntidiagIffDegree (show 9 ≤ 16 by omega))
  refine (sMemEval (𝒞 := subgroupEquiv_3 D (L 11)) (Δ := L 8) c H.id H.pr (factorialBoundIdentity 16) m.1 m.2.1 u.2 h q0 mvPolynomialInProof (c₀.mono (finsuppAntidiagIffDegree (by omega))) finrankEqProd.2.2.1
    (fun f a => H.li D α f a y₀ c₀.1.1 finrankEqProd) I₀ n₀ rfl rfl ⟨s1.trans hMinpolyNatDegree, s2.trans hMinpolyNatDegree, w1Impl 16⟩ ⟨r1 16, s3Impl.trans hMinpolyNatDegree, s4Impl.trans hMinpolyNatDegree⟩
    (fun k n f x y => leCiSupBddAboveRangeLe 7 ▸ q.dim _ (b.trans (lb 7)) _ k n f (memPtsCastLe (maxIdentity H.lv m1.1) ((ixImpl g (sd 6) m1).trans (leCiSupBddAboveRangeLe 6).ge)) (fun i => subMembership_6 (x i)) y)
    (fun k p => starIdentity_2 k (p.trans (logHeightLeFinrank_2 (factorialBoundIdentity 9) (e1 9) (w1Impl 9) (r1 9) (s2.trans dimInProof_3) (s3Impl.trans dimInProof_3)).2.2.2.2.2.1)) fun y p => ⟨p.1.1,
      (jt y p.1.1 ((v' _ (finsuppAntidiagIffDegree (by omega)) y p).mono ((leCiSupBddAboveRangeLe 11).ge.trans (finsuppAntidiagIffDegree (by omega))))).imp fun _ x =>
        ⟨x.1, fun i => impOfNatLe (x.2.1 i) (la 15 3 (by omega)), fun i => impOfNatLe (x.2.2 i) (la 15 3 (by omega))⟩⟩).mono fun _ p => impOfNatLe p ?_
  exact ((addIdentity_20 2 9 _).ge.trans ((monotoneInProof_9 2 (la 16 9 le_rfl)).trans (la 17 2 (by omega)))).trans ((finsuppAntidiagIffDegree (show 18 ≤ 99 by omega)).trans_eq (li 99))
theorem toSubmoduleColIdentity (boundedDegreePolynomial : SubringBaseCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (pr : InvariantKernel.ClosureRangeCondition) (normLeC : SubringBaseCondition_3) (g : submoduleCompletion F) (wr : SubringMatrixCondition F) : CasesZeroCondition_2 F := fun D R q hs B b M m lv m0 mBImpl => by
  obtain ⟨w, r, η, toSubmoduleInProof_3, l, u, v⟩ := hs B b M m lv m0 mBImpl
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := ex colIdentity hβ
  have bindEqAlgebraMap := succHG g B
  obtain ⟨t, Q, t0, e⟩ := wr D R q hs _ (b.trans bindEqAlgebraMap) M w r η β (subringInProof_92 lv bindEqAlgebraMap) l u (v.mono le_rfl bindEqAlgebraMap) hβ
  obtain ⟨n, n1, ι, s, θ, s0, bs, hθ⟩ := evalDistinct_14 normLeC lv.1 lv.2.1 u.2 (Nat.succ_pos _) (Q := Q) (fun I => ⟨(e I).1, fun s =>
    valuationBound_31 (pr D M w r η β I lv.1 lv.2.1 (subringGt_2 u.2) hβ).2.1 (s * t⁻¹) fun y p => by
      rw [show W.pderivDivisibility D β _ y ^ w = _ from (e I).2.2 y p, mul_assoc, inv_mul_cancel_left₀ t0]⟩) fun y p =>
    (imm c boundedDegreePolynomial lv.1 lv.2.1 u.2 p).imp fun I x => right_ne_zero_of_mul (((e I).2.2 y p).symm.trans_ne (pow_ne_zero w x))
  have z : ContainsSpecialLinearImpl (F B) := le_trans (le_trans q.sd.1 b) bindEqAlgebraMap
  have e1 : existsFderivContDiff D ≤ F B := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (ofNatLeSubsemiringDep q.sd (b.trans bindEqAlgebraMap)).2.1.1
  obtain ⟨-, -, -, s3Impl, s4Impl, -⟩ := logHeightLeFinrank_2 z e1 (le_of_add_le_left l) (le_of_add_le_right l) le_rfl le_rfl
  have a1 := CanonicalModels.rBound_3 1 (F B)
  have nn : ∀ x, F^[102] x ≤ casesZero (casesZero F) x := fun x => (matrixEqTrace g (by norm_num) x).trans_eq (congrFun (powLeAck_3 F 2) x).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at n1
  refine ⟨_, n, θ, toSubmoduleInProof_3.mul_right _, ((Nat.add_le_add_left n1 _).trans (logHeightLeFinrank_2 (le_trans z a1) (e1.trans a1) ((le_of_add_le_left l).trans a1)
    ((le_of_add_le_right l).trans a1) s4Impl s3Impl).2.2.2.2.2.2).trans (((addIdentity_20 1 1 _).trans_le ((monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _).trans (g.le _))).trans
      ((matrixEqTrace g (j := 2) (by omega) B).trans (nn B))), bs, fun B' b' y p => ⟨bs.1.1.elim fun _ x => x.1.model.ne y p.1.1, ?_⟩⟩
  obtain ⟨L, finsuppAntidiagIffDegree, -, leCiSupBddAboveRangeLe, factorialBoundIdentity, la, li⟩ := subMemSubmodule g (le_trans (le_trans q.sd.1 b) b')
  obtain ⟨-, σ, hValueNonneg_29, σ1⟩ := v B' b' y p
  have k1Impl : F B ≤ L 1 := (g.mono b').trans_eq (li 1).symm
  have j1Impl := (s3Impl.trans ((monotoneInProof_9 1 k1Impl).trans (la 1 1 (by omega)))).trans (finsuppAntidiagIffDegree (show 2 ≤ 100 by omega))
  have r1 := fun i (x : 1 ≤ i) => (Fintype.card_fin r).trans_le (((le_of_add_le_right l).trans k1Impl).trans (finsuppAntidiagIffDegree x))
  have : ∀ a : _ ⊕ (Fin (w * (existsFderivContDiff D + 1) + 1) → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous (w * (existsFderivContDiff D + 1) + 1) ∧
      matrixInProof_9 (L 101) (a.elim Q fun I => ∏ l, X (I l)) := Sum.rec (fun I => ⟨(e I).1, (e I).1.totalDegree_le.trans (j1Impl.trans (finsuppAntidiagIffDegree (by omega))),
    fun μ => impOfNatLe ((e I).2.1 μ) (((monotoneInProof_20 g 100 b').trans_eq (li 100).symm).trans (finsuppAntidiagIffDegree (by omega)))⟩) fun I => ⟨mvPolynomialIsHomogeneous_16 I, AckLeAckLtAckRightTheory.matrixInProof_46
        (AckLeAckLtAckRightTheory.submoduleMemCard (r1 100 (by omega)) (by simpa using j1Impl) fun l _ => AckLeAckLtAckRightTheory.matrixMvPolynomial_2 (le_trans (by decide) (factorialBoundIdentity 100)) _)
          ((((cardGt (factorialBoundIdentity 100)).mulEqDiagonal 0 8).trans (cardGtMvPolynomial _ 1)).trans (la 100 1 (by omega)))⟩
  refine ⟨σ ^ (w * (existsFderivContDiff D + 1) + 1) * s⁻¹, mul_ne_zero (pow_ne_zero _ hValueNonneg_29) (inv_ne_zero s0), fun i => ?_⟩
  rw [hθ, mul_assoc, inv_mul_cancel_left₀ s0, ← hom (this _).1]
  exact impOfNatLe (aevalInProof_7 (factorialBoundIdentity 101) (r1 101 (by omega)) (this _).2 fun i => impOfNatLe (σ1 i) ((li 1).ge.trans (finsuppAntidiagIffDegree (by omega))))
    (((la 101 1 (by omega)).trans_eq (li 102)).trans (nn B'))
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
