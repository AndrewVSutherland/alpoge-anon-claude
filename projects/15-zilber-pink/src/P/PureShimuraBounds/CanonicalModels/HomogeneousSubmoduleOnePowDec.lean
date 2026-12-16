import P.PureShimuraBounds.CanonicalModels.DotProductBilinSubgroupOf
import P.PureShimuraBounds.CanonicalModels.Submonoid
import P.PureShimuraBounds.CanonicalModels.MatrixIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.BiUnionNeUnivOfTopNotMemFinsetSumTheory
open PureShimura PureShimura.Dt PureShimuraBounds.K MvPolynomial Matrix PureShimura.W.LtPowSelfAddOneLeExpTheory PureShimura.AlgebraicCoordinates.A PureShimura.AlgebraicCoordinates.K PureShimura.InvariantKernel.SubringMvPolynomialCarrier PureShimura.AutomorphicForms.P
open W (Int AlgebraicIndependentIntermediate existsFderivContDiff)
open InvariantKernel.FiniteDimensionalCardInjAckData (arithmeticActionIff)
variable {D : Dt} {M w r j h Δ N δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ}
  {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ}
theorem cIdentity_32 (boundedDegreePolynomial : SubringBaseCondition) (m0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M) (hf : D.subringInProof_4 M 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  obtain ⟨_, θ, _, b⟩ := boundedDegreePolynomial D M m0 maxLeMaxRightMap
  obtain ⟨k, -, hk⟩ := b.full
  obtain ⟨P, p, e⟩ := (hk 0 f).1 hf
  exact ⟨_, fun y m => by rw [e y m, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 p.totalDegree_le), eval_C]⟩
theorem valuationBound {k : ℕ} (detMatrix : ∀ n (f : _ → Fin n → ℂ), (∀ i, D.subringInProof_4 M k (f · i)) → StarIdentityConstantCoeffCondition D f → n ≤ N) : ∃ n ≤ N, (∃ η : _ → Fin n → ℂ,
    (∀ i, D.subringInProof_4 M k (η · i)) ∧ StarIdentityConstantCoeffCondition D η) ∧ ∀ η : _ → Fin n → ℂ, (∀ i, D.subringInProof_4 M k (η · i)) → StarIdentityConstantCoeffCondition D η → ∀ f, D.subringInProof_4 M k f →
      ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i := by
  classical
  let P := fun n => ∃ η : _ → Fin n → ℂ, (∀ i, D.subringInProof_4 M k (η · i)) ∧ StarIdentityConstantCoeffCondition D η
  refine ⟨_, Nat.findGreatest_le (P := P) N, Nat.findGreatest_spec (P := P) N.zero_le ⟨fun _ => 0, (·.elim0), linearIndependent_empty_type⟩,
    fun η a b f hf => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun i (y : D.X) => η y i) (x := fun y => f y)).1 (by_contra fun n => by
    have p : P (_ + 1) := ⟨fun y => Fin.cons (f y) (η y), fun i => by cases i using Fin.cases; exacts [hf, a _], by
      unfold StarIdentityConstantCoeffCondition
      convert LinearIndependent.finCons b n using 1
      funext i
      cases i using Fin.cases <;> rfl⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (p.elim fun g u => detMatrix _ g u.1 u.2) p)
  exact ⟨c, fun y m => by simpa using (congrFun e ⟨y, m⟩).symm⟩
theorem SubmoduleSystemMatrixCondition.wt (S : SubmoduleSystemMatrixCondition D M w z) (boundedDegreePolynomial : SubringBaseCondition) {n : ℕ} {η : _ → Fin n → ℂ} (h0 : 0 < h) (a : ∀ i, D.subringInProof_4 M (w * h) (η · i))
    (b : ∀ f, D.subringInProof_4 M (w * h) f → ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i)
    (dec : ∀ j f, D.subringInProof_4 M (w * j) f → ∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.subringInProof_4 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) :
    mvPolynomialInProof_2.submoduleInProof_3 D M η (w * h) := by
  have p1 : ∀ f, D.subringInProof_4 M (w * h) f → ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 1 ∧ ∀ y ∈ D.X, f y = eval (η y) P := fun f hf =>
    (b f hf).elim fun c e => ⟨_, isHomogeneousInProof_11 (fun p : Unit × _ => c p.2) (), fun y m => (e y m).trans (evalIdentity_88 (fun p : Unit × _ => c p.2) (η y) ()).symm⟩
  have k : ∀ d ≤ h, ∀ φ, D.subringInProof_4 M (w * d) φ → ∀ i (c : MvPolynomial (Fin r) ℂ), c.IsHomogeneous (h - d + h * i) →
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1) ∧ ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P := fun d l φ q i => by
    induction i with
    | zero => exact fun c u => p1 _ (by simpa only [← mul_add, mul_zero, add_zero, Nat.sub_add_cancel l] using subringGtMul (S.ev u) q)
    | succ i ih =>
      intro c u
      rw [← mem_homogeneousSubmodule, mul_add_one, ← add_assoc, ← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
        homogeneousSubmodule_one_pow] at u
      refine Submodule.mul_induction_on (C := fun c => ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1 + 1) ∧
        ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P) u (fun c u c' u' => ?_) fun c c' ⟨P, u, v⟩ ⟨P', u', v'⟩ =>
          ⟨_, u.add u', fun y m => by rw [map_add, add_mul, v y m, v' y m, map_add]⟩
      obtain ⟨⟨P, u, v⟩, P', u', v'⟩ := And.intro (ih c u) (p1 _ (S.ev u'))
      exact ⟨_, u.mul u', fun y m => by rw [map_mul, mul_right_comm, v y m, map_mul, ← v' y m]⟩
  refine ⟨Nat.mul_pos S.finsuppStrictBound h0, fun j f => ⟨fun hf => ?_, fun ⟨P, p, e⟩ => subringInProof_61 (subringGtEval (wt := 1) (by simpa using a) p) e⟩⟩
  obtain _ | j := j
  · exact (cIdentity_32 boundedDegreePolynomial S.m0 S.maxLeMaxRightMap hf).elim fun c e => ⟨C c, isHomogeneous_C _ c, fun y m => (e y m).trans (eval_C c).symm⟩
  obtain ⟨m, d, c, φ, e1, e2⟩ := dec _ f (mul_assoc w h _ ▸ hf)
  choose P u v using fun t => k _ (e1 t).1 _ (e1 t).2.2 j _ (by
    convert (e1 t).2.1 using 1
    have := (e1 t).1
    rw [mul_add_one]; omega)
  exact ⟨_, IsHomogeneous.sum Finset.univ P _ fun t _ => u t, fun y m => by simp only [e2 y m, v _ y m, map_sum]⟩
variable (c : subalgebraInProof_5 D β cd)
include c
theorem SubmoduleSystemMatrixCondition.existsMvPolynomialAeval_2 (S : SubmoduleSystemMatrixCondition D M w z) {A₀ : Matrix (Fin (existsFderivContDiff D + 1)) (Fin r) ℂ} (ind : AlgebraicIndependentIntermediate D.X fun y => A₀ *ᵥ z y)
    (it : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f fun y => A₀ *ᵥ z y) (hf : D.subringInProof_4 M (w * j) f)
    (dg : TotalDegreeTopCondition D.X (valuationSubringInProof_3 j) (fun y o => o.elim (f y) (z y)) (existsFderivContDiff D) Δ) : ∃ n ≤ Δ * (existsFderivContDiff D + 1) ^ existsFderivContDiff D, ∃ p : ℕ → MvPolynomial (Fin r) ℂ,
      (∀ i, (p i).IsHomogeneous ((n - i) * j)) ∧ ∀ y ∈ D.X, f y ^ n + ∑ i : Fin n, eval (z y) (p i) * f y ^ (i : ℕ) = 0 := by
  have subIsSymm := S.subIsSymm hf
  have := c.mvPolynomialEqAdjoin subIsSymm.isHomogeneousIdentity
  let g : Fin (existsFderivContDiff D + 1) → MvPolynomial (Option (Fin r)) ℂ := fun o => ∑ i, C (A₀ o i) * X (some i)
  have g1 : ∀ o, IsWeightedHomogeneous (valuationSubringInProof_3 j) (g o) 1 := fun o => IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ (some i))
  have g2 : (fun y o => eval (fun o : Option _ => o.elim (f y) (z y)) (g o)) = fun y => A₀ *ᵥ z y := by
    funext y o; simp [g, mulVec, dotProduct]
  obtain ⟨-, n, n1, H, finsuppAntidiagIffDegree, natDegreeBound⟩ := aevalEquivEqMinpoly dg _ ((aEqZero_3 g1).2 (g2 ▸ ind)) j (fun o => o.elim (X none) g)
    (fun o => by cases o; exacts [isWeightedHomogeneous_X ℂ _ none, g1 _]) fun T t s => gen T fun o =>
      tMembership_2 (a := 1) (k := valuationSubringInProof_3 j o) g1 ((one_mul (valuationSubringInProof_3 j o)).symm ▸ isWeightedHomogeneous_X ℂ _ o) (by
        rw [g2]; simpa only [eval_X] using it _ _ (subIsSymm.isHomogeneousIdentity o)) t s
  refine ⟨n, n1, fun i => aeval (L fun p => A₀ p.1 p.2) ((optionEquivLeft ℂ _ H).coeff i), fun i => aevalIsHomogeneous _ (finsuppAntidiagIffDegree.co i), fun y m => ?_⟩
  have := (aevalIdentityEqMvPolynomial H _).trans ((evalIdentity_19 _ _ H).symm.trans (evalIff_5.1 ((natDegreeBound H).2 dvd_rfl) (fun o : Option _ => o.elim (f y) (z y)) ⟨y, m, 1, by simp⟩))
  rw [aevalIdentity_2, Polynomial.eval_map, finsuppAntidiagIffDegree.mon.as_sum, finsuppAntidiagIffDegree.deg, show _ ∘ some = _ from congrFun g2 y, Finset.sum_range] at this
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Option.elim, eval_X] at this
  simp only [evalIdentity_66]
  exact this
theorem aevalEqRange {g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : D.OpensDifferentiableAtToMulData f) (b : D.OpensDifferentiableAtToMulData g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, g y ≠ 0 → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  exact (c.vanishingIdealEqIdeal_2 a b fun y m => mul_eq_zero.2 (or_iff_not_imp_right.2 (e y m))).resolve_right fun k => n.elim fun y m => m.2 (k y m.1)
theorem SubmoduleSystemMatrixCondition.addLeVal (S : SubmoduleSystemMatrixCondition D M w z) (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (relIndexNeZero : FixedLocusForms.DifferentiableContinuousCondition) (boundedDegreePolynomial : SubringBaseCondition) (f1 : FixedLocusForms.SubringMatrixCondition_4) {F : ℕ → ℕ} (g : submoduleCompletion F) {B m : ℕ}
    (Q : SubgroupSubgroupOfCarrier F D B) (mBImpl : M ≤ B) (m0 : 0 < m) (m1 : m ≤ B) (w1Impl : w ≤ F^[4] B) (r1 : r ≤ F^[4] B) (va : Val F^[9] D B z) :
    ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ casesZero F B ∧ BaseBaseInjAckData D M w η ∧ Val (casesZero F) D B η := by
  classical
  have factorialBoundIdentity := Q.sd.1
  have up : ∀ j B', B ≤ B' → B ≤ F^[j] B' := fun j B' b => b.trans (matrixEqTrace g j.zero_le B')
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) w 4 := ⟨w1Impl⟩
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) M 0 := ⟨mBImpl⟩
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) m 0 := ⟨m1⟩
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) D.n 0 := ⟨Q.sd.2.1.1⟩
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) (existsFderivContDiff D) 0 := ⟨FixedLocusForms.ModCastBetaReduceTheory.finrankDivLeSelfLe.trans Q.sd.2.1.1⟩
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) (F (F^[2] B)) 3 := ⟨le_rfl⟩
  have SubmoduleValuationConditionCondition := FixedLocusForms.ModCastBetaReduceTheory.maxIdentity (D := D) S.m0 S.maxLeMaxRightMap
  have detMatrix := fun k n (f : _ → Fin n → ℂ) (a : ∀ i, D.subringInProof_4 M k (f · i)) =>
    Q.dim _ (up 2 B le_rfl) _ k n f (memPtsCastLe SubmoduleValuationConditionCondition (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 2)) fun i => arithmeticActionIff.2 (a i)
  have dg : ∀ (σ : Type) wt (u : _ → σ → ℂ), (∀ o, D.subringInProof_4 M (w * wt o) (u · o)) → TotalDegreeTopCondition D.X wt u (existsFderivContDiff D) (F (F^[2] B) * w ^ existsFderivContDiff D) :=
    fun σ wt u a j n P p q => (detMatrix _ n (fun y i => eval (u y) (P i)) (fun i => subringGtEval a (p i)) q).trans (by
      rw [mul_assoc, ← mul_pow, mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left S.finsuppStrictBound _) _))
  obtain ⟨A₀, ind, it⟩ := f1 D M w r z S.m0 S.maxLeMaxRightMap S.finsuppStrictBound S.isHomogeneousIdentity S.valuationLePow
  replace it := fun k f (a : D.subringInProof_4 M (w * k) f) => it _ _ k f SubmoduleValuationConditionCondition (arithmeticActionIff.2 a)
  obtain ⟨δ, 𝒟, naturalInProof_38, d1, d0, nm⟩ := matrixInProof_2.ackGt_34 _ _ _ _ D.X z (fun j j' P P' a b e => c.vanishingIdealEqIdeal_2 (S.ev a).1.1 (S.ev b).1.1 fun y m =>
    (map_mul _ _ _).symm.trans (e y m)) (dg _ 1 z (by simpa using S.isHomogeneousIdentity)) ⟨A₀, ind⟩
  have eq := fun j f (a : D.subringInProof_4 M (w * j) f) => S.existsMvPolynomialAeval_2 c ind it a (dg _ _ _ (S.subIsSymm a).isHomogeneousIdentity)
  have coreInProof_4 : mulIdentity (monoMvPolynomial g factorialBoundIdentity) (F (F^[2] B) * w ^ existsFderivContDiff D * (existsFderivContDiff D + 1) ^ existsFderivContDiff D) 7 := ⟨subgroupEquivEval _ _ 7⟩
  beta_reduce at nm
  generalize F (F^[2] B) * w ^ existsFderivContDiff D * (existsFderivContDiff D + 1) ^ existsFderivContDiff D = n₀ at coreInProof_4 eq nm naturalInProof_38
  have hMulIdentityEqAckMonoRight : mulIdentity (monoMvPolynomial g factorialBoundIdentity) ((ack 5)^[8] (n₀ + existsFderivContDiff D + 16)) 10 := ⟨((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y
    (by omega : 5 ≤ 6)) 8 _).trans ((monotoneIterateOfIdLeLtAckRightLe_2 (by omega : 8 ≤ 9) _).trans ((g.le _).trans ((g.mono (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 9)).trans ((monoMvPolynomial g factorialBoundIdentity).succImpl 9).ge)))⟩
  generalize (ack 5)^[8] (n₀ + existsFderivContDiff D + 16) = N₀ at hMulIdentityEqAckMonoRight nm
  obtain ⟨h, hh⟩ : ∃ h, h = m * (N₀ + 1) := ⟨_, rfl⟩
  have h1 : N₀ < h := hh ▸ Nat.le_mul_of_pos_left _ m0
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) h 12 := ⟨hh ▸ subgroupEquivEval _ _ 12⟩
  have dec : ∀ j f, D.subringInProof_4 M (w * j) f → (∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.subringInProof_4 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) ∧
      ∃ R : MvPolynomial (Fin r) ℂ, R.IsHomogeneous (δ + j) ∧ ∀ y ∈ D.X, eval (z y) R = f y * eval (z y) 𝒟 := fun j f a => by
    obtain ⟨i, P, P', p1, p2, p3Impl, primrecGtPair⟩ := S.aevalDistinct_2 c boundedDegreePolynomial (fun k f a => univInProof_23 (it k f a)) a
    obtain ⟨m, d, e, R, e1, e2⟩ := nm j f i P P' (univInProof_23 (it j f a)) p1 p2 p3Impl primrecGtPair
    choose φ e3Impl e4 using fun t => S.vEqZero c cn subringInProof_501 relIndexNeZero (e1 t).2.2.2.1 d1 d0 (e1 t).2.2.2.2
    have e5 : D.OpensDifferentiableAtToMulData fun y => f y - ∑ t, eval (z y) (e t) * φ t y := (submoduleInProof_44 D).sub_mem a.1.1
      (sumIdentity_5 _ fun t => (subringGtMul (S.ev (e1 t).2.2.1) (e3Impl t)).1).1
    have e6 := fun y m => sub_eq_zero.1 (aevalEqRange c e5 (S.ev d1).1.1 d0 (fun y m n => (mul_eq_zero.1 (aevalEqRange c ((submoduleInProof_44 D).mul_mem e5 (S.ev d1).1.1)
      (S.ev p2).1.1 p3Impl (fun y m n => by
        simp only [Pi.mul_apply, sub_mul, e2 y m n, Finset.sum_mul, e4 _ y m, mul_assoc, sub_self]) y m)).resolve_right n) y m)
    refine ⟨⟨m, d, e, φ, fun t => ⟨(e1 t).1.trans h1.le, (e1 t).2.2.1, e3Impl t⟩, e6⟩, ∑ t, e t * R t, IsHomogeneous.sum _ _ _ fun t _ => ?_,
      fun y m => by simp only [map_sum, map_mul, e6 y m, Finset.sum_mul, e4 _ y m, mul_assoc]⟩
    convert (e1 t).2.2.1.mul (e1 t).2.2.2.1 using 1
    have := (e1 t).2.1
    omega
  obtain ⟨r₀, r2, ⟨specCommRingCat_9, a1, a2⟩, sp⟩ := valuationBound (detMatrix (w * h))
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) r₀ 16 := ⟨r2.trans (subgroupEquivEval _ _ 16)⟩
  choose n n1 p p1 p2 using fun t => eq h _ (a1 t)
  choose R R1Impl R2Impl using fun t => (dec h _ (a1 t)).2
  obtain ⟨N, hN⟩ : ∃ N, N = (n₀ + h + 1) * (n₀ + 1) := ⟨_, rfl⟩
  have : mulIdentity (monoMvPolynomial g factorialBoundIdentity) N 15 := ⟨hN ▸ subgroupEquivEval _ _ 15⟩
  have submoduleMatrix : ∀ t, (δ + h) * n t + (δ + h) + n t < N := fun t => by
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right naturalInProof_38 h) (n1 t), n1 t]
  have N2 : δ + h < N := by nlinarith [Nat.zero_le ((n₀ + h + 1) * n₀)]
  have l : ∀ t, n t ≤ N := fun t => by have := submoduleMatrix t; omega
  obtain ⟨u₁, u1⟩ := pIdentity_34 (N := N) d1 (by omega)
  choose lamSubmodule primrecGtUnpair using fun t => pIdentity_34 (R1Impl t) N2
  choose u₃ wittVector using fun t (i : Fin N) => pIdentity_34 (N := N) (p1 t i) (by
    nlinarith [submoduleMatrix t, Nat.mul_le_mul_right h (Nat.sub_le (n t) i), Nat.zero_le (δ * n t)])
  choose s s0 s1 using fun y : {y // subgroupEquiv_3 D (F (F^[16] B)) y} => (va _ ((up 16 B le_rfl).trans (succHG g _)) y y.2).2
  have logDetEqMax : ∀ j ≤ N, ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j → ((∀ y : D.X, eval (z y) P = 0) ↔ ∀ y, eval (s y • z y) P = 0) :=
    fun j l P a => ⟨fun e y => by rw [mvPolynomialIdentity_11 a, e ⟨y, y.2.1.1⟩, mul_zero], fun e y => Q.subringEqOne _ (up 16 B le_rfl) _ _
      ((Nat.mul_le_mul_left w l).trans (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 16)) _ (memPtsCastLe SubmoduleValuationConditionCondition (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 16)) (arithmeticActionIff.2 (S.ev a)) (fun y m =>
        (mul_eq_zero.1 ((mvPolynomialIdentity_11 a _ _).symm.trans (e ⟨y, m⟩))).resolve_left (pow_ne_zero _ (s0 _))) y y.2⟩
  have t1 := fun t => (le_of_add_le_left (le_of_add_le_left (submoduleMatrix t).le))
  obtain ⟨⟨v₁, v₂, v₃⟩, v1, v2⟩ := (submonoidInProof_10.algebraicIndependentEqZero (l := l) (x := fun y : D.X => z y) (p := (u₁, lamSubmodule, u₃)) ⟨fun e => d0.elim fun y m => m.2 (u1 ▸ e ⟨y, m.1⟩),
    fun a e => funext (Fintype.linearIndependent_iff.1 a2 a (funext fun y => by
      simpa using aevalEqRange c (sumIdentity_26 Finset.univ fun t _ => subringGtMul_2 (a t) (a1 t)).1.1 (S.ev d1).1.1 d0 (fun y m n => mul_right_cancel₀ n (by
        simpa only [primrecGtUnpair, R2Impl _ y m, Finset.sum_mul, mul_assoc, zero_mul] using e ⟨y, m⟩)) y y.2)), fun t y => by
      rw [← zero_mul (eval (z y) 𝒟 ^ n t), ← p2 t y y.2, add_mul, Finset.sum_mul]
      simp only [u1, primrecGtUnpair, R2Impl _ _ y.2, mul_pow]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show mvPolynomialIsHomogeneous_2 ((n t - i) * h) _ = p t i from wittVector t (i.castLE (l t)), ← pow_mul_pow_sub (eval (z y) 𝒟) i.2.le]
      ring⟩ t1 N2.le logDetEqMax).elimBound (R := F^[26] B) ((monoMvPolynomial g factorialBoundIdentity).factorialBoundIdentity 26) ((Fintype.card_fin r).le.trans (r1.trans (matrixEqTrace g (by omega) B)))
    (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 26) (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 26) fun y i => s1 y i.1
  obtain ⟨v3, gLePow, isDedekindDomainHeightOneSpectrum⟩ := v1.algebraicIndependentEqZero (x' := fun y : D.X => z y) t1 N2.le fun j l P a => (logDetEqMax j l P a).symm
  replace v3 : ∃ y ∈ D.X, eval (z y) (mvPolynomialIsHomogeneous_2 δ v₁) ≠ 0 := by simpa using v3
  have v6 : ∀ t, ∀ y ∈ D.X, ∀ τ, eval (z y) (mvPolynomialIsHomogeneous_2 δ v₁) ≠ 0 → eval (z y) (mvPolynomialIsHomogeneous_2 (δ + h) (v₂ t)) = τ * eval (z y) (mvPolynomialIsHomogeneous_2 δ v₁) →
      τ ^ n t + ∑ i : Fin (n t), eval (z y) (mvPolynomialIsHomogeneous_2 ((n t - i) * h) (v₃ t (i.castLE (l t)))) * τ ^ (i : ℕ) = 0 := fun t y m τ a e => by
    refine mul_right_cancel₀ (pow_ne_zero (n t) a) ?_
    rw [zero_mul, ← isDedekindDomainHeightOneSpectrum t ⟨y, m⟩, add_mul, Finset.sum_mul]
    simp only [e, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (eval (z y) (mvPolynomialIsHomogeneous_2 δ v₁)) i.2.le]
    ring
  choose η b1Impl b2Impl using fun t => S.vEqZero c cn subringInProof_501 relIndexNeZero (isHomogeneousTotalDegree _ (v₂ t)) (isHomogeneousTotalDegree _ v₁) v3 (bMemO (fun i => isHomogeneousTotalDegree _ _) fun y m =>
    v6 t y m.1 _ m.2 (div_mul_cancel₀ _ m.2).symm)
  have b3Impl : StarIdentityConstantCoeffCondition D fun y t => η t y := Fintype.linearIndependent_iff.2 fun a e => congrFun (gLePow a fun y => by
    simpa [b2Impl _ _ y.2, ← mul_assoc, ← Finset.sum_mul] using Or.inl (by simpa using congrFun e y))
  have b4Impl := sp _ b1Impl b3Impl
  refine ⟨w * h, r₀, fun y t => η t y, (hh ▸ dvd_mul_right m _ : m ∣ h).mul_left w, subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 99,
    ⟨b3Impl, S.wt boundedDegreePolynomial (by omega) b1Impl b4Impl fun j f a => (dec j f a).1⟩, fun B' b y k => ?_⟩
  obtain ⟨z0, σ, hValueNonneg_29, σ1⟩ := va B' b y k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  obtain ⟨a, e⟩ := b4Impl _ (mul_comm h w ▸ subringGtPow (S.isHomogeneousIdentity i) h)
  have finsuppAntidiagIffDegree : ∀ x j, x ≤ F^[j] B → j ≤ 33 → x ≤ F^[33] B' := fun x j a l => a.trans ((monotoneInProof_20 g j b).trans (matrixEqTrace g l B'))
  refine ⟨fun o => pow_ne_zero h hi (by simp [e y k.1.1, show ∀ t, η t y = 0 from congrFun o]), σ ^ h, pow_ne_zero h hValueNonneg_29, fun t =>
    impOfNatLe (pNeNatDegree (c := fun i : Fin (n t) => v₃ t (i.castLE (l t))) (x := σ • z y) (e := fun i => (n t - i) * h) (le_trans factorialBoundIdentity (up 33 B' b))
      ((Fintype.card_fin r).le.trans (finsuppAntidiagIffDegree _ 4 r1 (by omega))) (finsuppAntidiagIffDegree _ 15 (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 15) (by omega))
      ((l t).trans (finsuppAntidiagIffDegree _ 15 (subgroupEquivEval (monoMvPolynomial g factorialBoundIdentity) _ 15) (by omega))) (fun q => impOfNatLe (v2 (.inr (.inr (t, q.1.castLE (l t), q.2))))
        (finsuppAntidiagIffDegree _ 33 ((mulLePow_15 g 7 _).trans (Function.iterate_add_apply F 7 26 B).ge) le_rfl)) (fun q => impOfNatLe (σ1 q.1) (matrixEqTrace g (by omega) B')) ?_)
      ((mulLePow_15 g 3 _).trans ((Function.iterate_add_apply F 3 33 B').ge.trans (matrixEqTrace g (by omega) B')))⟩
  rw [← mul_zero ((σ ^ h) ^ n t), ← aevalEqRange c ((submoduleInProof_44 D).add_mem (subringGtPow (b1Impl t) (n t)).1.1 (sumIdentity_5 _ fun i => (subringGtMul (S.ev (isHomogeneousTotalDegree _ _))
    (subringGtPow (b1Impl t) _)).1).1) (S.ev (isHomogeneousTotalDegree δ v₁)).1.1 v3 (fun y m a => v6 t y m _ a (b2Impl t y m)) y k.1.1, Pi.add_apply, mul_add,
    Finset.mul_sum, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [mvPolynomialIdentity_11 (isHomogeneousTotalDegree _ _), mul_comm _ h, pow_mul, ← pow_sub_mul_pow (σ ^ h) i.2.le]
  ring
omit c in
theorem pull (boundedDegreePolynomial : SubringBaseCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (relIndexNeZero : FixedLocusForms.DifferentiableContinuousCondition) (f1 : FixedLocusForms.SubringMatrixCondition_4) (zilberPinkConjectureEqToL : IsHomogeneousCondition_3) (addBoundLieClosure : AlgebraicNumbersCondition_3)
    {F : ℕ → ℕ} (g : submoduleCompletion F) : MatrixPullCondition F := by
  intro D R Q s B b M m v m0 m1
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  obtain ⟨Γ, l, k, r, u, S⟩ := s B b M v
  obtain ⟨w, r, z, S, w1Impl, r1, va⟩ := numMemSpan cn subringInProof_501 zilberPinkConjectureEqToL addBoundLieClosure g (ofNatLeSubsemiringDep Q.sd b) v (Q.gen B b M v) l S
  exact S.addLeVal c cn subringInProof_501 relIndexNeZero boundedDegreePolynomial f1 g (Q.mono (fun _ => le_rfl) b) v.2.2 m0 m1 w1Impl r1 va
omit c in
theorem addBoundLieClosure (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) : AlgebraicNumbersCondition_3 := by
  exact fun _ _ _ _ _ => MaxSizeSynthInstanceTheory.subgroupEquivArithmeticAction lv addBound_3 mulVecLinArithmeticAction lieClosure

end PureShimuraBounds.CanonicalModels.BiUnionNeUnivOfTopNotMemFinsetSumTheory
