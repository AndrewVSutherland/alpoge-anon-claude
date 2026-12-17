import P.PureShimuraBounds.CanonicalModels.MatrixIdentity
import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition
import P.PureShimuraBounds.CanonicalModels.LeRpowInvIffOfPosImageEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LeOfAddLeRightLeOfAddLeLeftTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open GaloisActionOnPoints (numberFieldHeight HasDerivAtCondition BsImpl idealMatrix)
open GaloisActionOnPoints.EqOfNhdsWithinFgIffTheory (eventuallyMemNhdsWithinMono mapSubMapOne existsSubringIdeal)
open GaloisActionOnPoints.K (subringEqIdeal idealIdentity_13 subMemIdeal comapIdentity_6 idealIdentity_7)
variable {D : Dt} {K : HasDerivAtCondition D} {c : numberFieldHeight D} {F : ℕ → ℕ} {k a r s w d M R B Z : ℕ} {u u' θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {β β' : FlipCondition D.n ℚ}

theorem rtImpl (p : 0 < a) (t : ℂ) : ∀ᶠ z in 𝓝 t, z ^ a = t ^ a → z = t := by
  have f : ({z | z ^ a = t ^ a} \ {t}).Finite :=
    (Polynomial.nthRoots a (t ^ a)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots p).2 h.1
  filter_upwards [f.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with z h e
  exact by_contra fun n => h ⟨e, n⟩
theorem normedFieldEqNorm (p : 0 < a) (x : Fin r → ℂ) : ‖x‖ ^ a ≤ ‖fun I : Fin a → Fin r => ∏ l, x (I l)‖ := by
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim x 0, norm_zero, zero_pow p.ne']; exact norm_nonneg _
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) a).trans
    (le_of_eq_of_le ?_ (norm_le_pi_norm _ fun _ => i))
  simp
theorem monicXPowAddCTwoNeZero (z : 2 ≤ Z) : IsAlgebraicSubringCondition Z Complex.I :=
  ⟨.X ^ 2 + .C 1, (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, Polynomial.natDegree_X_pow_add_C.trans_le z, fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem prodGt_72 (z : ContainsSpecialLinearImpl Z) (l : a ≤ Z) {x : Fin r → ℂ} (h : expAevalIdentity Z x) : expAevalIdentity (A 1 Z) fun I : Fin a → Fin r => ∏ l, x (I l) := by
  obtain ⟨n, t, t0, h⟩ := h
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine ⟨fun e => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun e fun _ => i), t ^ a, pow_ne_zero _ t0, fun I => ?_⟩
  have := AckLeAckLtAckRightTheory.prodIffFilter (s := Finset.univ) (f := fun l => t * x (I l)) (by simpa using l) fun l _ => h _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact impOfNatLe this (AckLeAckLtAckRightTheory.powBoundUnfold z)
theorem divNeZeroMapNeZero {x : Fin r → ℂ} {σ : ℂ ≃+* ℂ} (f : subgroupRingAut Z σ) (h : expAevalIdentity Z x) : IdealIndRenameBindData (σ ∘ x) x :=
  let ⟨t, t0, h⟩ := h.2
  ⟨σ t / t, div_ne_zero ((map_ne_zero σ).2 t0) t0, funext fun i => show x i = σ t / t * σ (x i) by
    rw [div_mul_eq_mul_div, ← map_mul, f _ (h i), mul_div_cancel_left₀ _ t0]⟩
theorem constantCoeffEqAdd {σ : ℂ ≃+* ℂ} (z : ContainsSpecialLinearImpl Z) (l : r ≤ Z) (f : subgroupRingAut Z σ) (h : ElimCardValuationSubringCondition Z fun p => ∃ y ∈ D.X, IdealIndRenameBindData (u y) p) : ProConditionSubmoduleCondition_2 σ u := fun y m =>
  have e := fun τ f => (ForAllDataInProof.mvPolynomialEqT _ Z _ z ((Fintype.card_fin r).trans_le l) h).2.2 τ f _ ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
  ⟨(e σ f).imp fun x ⟨a, t, t0, b⟩ => ⟨a, t⁻¹, inv_ne_zero t0, by rw [b, inv_smul_smul₀ t0]⟩,
    (e σ.symm fun v a => σ.symm_apply_eq.2 (f v a).symm).imp fun x ⟨a, t, t0, b⟩ => ⟨a, σ t, (map_ne_zero σ).2 t0,
      funext fun i => (σ.symm_apply_eq.1 (congrFun b i)).trans (map_mul σ _ _)⟩⟩
theorem den (h : subalgebraInProof_3 Z β) (i j) : (β i j).den ∣ Z.factorial :=
  Nat.dvd_factorial (β i j).den_pos ((ForAllDataInProof.denIsIntegral Z _ (OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
theorem subgroupEquivMatrix (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) {y} (z : ContainsSpecialLinearImpl Z) (n : D.n ≤ Z) (h : D.subsemiringDep D β) (q : subalgebraInProof_3 Z β) (c : subgroupEquiv_3 D Z y) :
    subgroupEquiv_3 D (A 1 Z) (matrixInProof_4 β *ᵥ y) := by
  obtain ⟨-, -, a, b, -⟩ := mulVecLinArithmeticAction D D _ _ y h (L.submoduleSpanInduction (addBound_3 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩).2.2.2.2.1)
  exact ⟨((lieClosure D).2.1 _ (h.2.2.2 y c.1.1)).2 ((congrArg (D.minpolyIdentity · _) b).trans (a.trans (((lieClosure D).2.1 y c.1.1).1 c.1))),
    MaxSizeSynthInstanceTheory.valuationStrictBound z n (fun x => OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
theorem impTransLe (m : 3 ∣ M) (b : BsImpl M k θ) : TrdegOverCondition D k θ := ⟨b.2.1, fun j f h =>
  let ⟨_, p, e⟩ := b.2.2.2.2 j f (AlgebraicCoordinates.K.subringInProof_38 h m)
  (MaxSizeSynthInstanceTheory.hb p).imp fun _ h y hy => (congrArg _ (e y hy)).trans_le (h _)⟩
theorem aevalIdentity_442 (p : 0 < a) (h : TrdegOverCondition D k u) : TrdegOverCondition D (k * a * 1) (aevalIdentity_18 D a u) := ⟨mul_pos (mul_pos h.1 p) one_pos, fun j f m => by
  rw [mul_one, mul_assoc] at m
  obtain ⟨C, e⟩ := h.2 _ f m
  refine ⟨|C|, fun y hy => (e y hy).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (normedFieldEqNorm p _) j⟩
theorem castGtIdentity_12 (y) : idealMatrix D β k θ y = fun i => (D.castGt ((matrixInProof_4 β).map Complex.ofReal) y ^ k)⁻¹ * θ (matrixInProof_4 β *ᵥ y) i :=
  funext fun _ => div_eq_inv_mul _ _
theorem fderivEqAdd (g : submoduleCompletion F) (t : SubringCardCondition_4 F^[3]) (q : SubgroupSubgroupOfCarrier F D R) (b : R ≤ B) (l : subringInProof M B) {η : MatrixMvPolynomialCondition D.n ℝ → Fin s → ℂ} (e : w = k * a)
    (z : w + s + 1 + r ^ a ≤ B) (bs : BsImpl M w η) (v : Val F D B η) (isHomogeneousIdentity : ∀ i, D.subringInProof_4 M k (u · i)) (zilberPinkConjectureEqToL : TrdegOverCondition D k u) (v' : Val F^[2] D B u) :
    TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (F^[27] B)) 1 η (aevalIdentity_18 D a u) := by
  subst e
  have f : F ≤ F^[3] := matrixEqTrace g (j := 1) (by omega)
  refine (t D R (q.mono f le_rfl) B b M _ _ η 1 _ _ l (by simpa using z) (addLeVal bs) (v.mono f le_rfl) (fun I => ?_)
    (aevalIdentity_442 (Nat.pos_of_mul_pos_left bs.2.1) zilberPinkConjectureEqToL) fun B' b' y c => ?_).mono fun x h =>
      impOfNatLe h (congrFun (Function.iterate_mul F 3 9) B).ge
  · have := AlgebraicCoordinates.K.subringGtInl Finset.univ (F := fun l y => u y (I l)) (a := fun _ => k) fun l _ => isHomogeneousIdentity _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, ← mul_one (k * a)] at this
  have o : B ≤ F^[2] B' := le_trans b' (matrixEqTrace g (j := 0) (by omega) B')
  exact (prodGt_72 (le_trans q.sd.1 (b.trans o)) (le_trans ((Nat.le_mul_of_pos_left a zilberPinkConjectureEqToL.1).trans (by omega)) o) (v' B' b' y c)).mono
    ((MaxSizeSynthInstanceTheory.submoduleMatrix_10 g le_rfl).trans_eq (Function.iterate_succ_apply' F 2 B').symm)

section
variable (cn : AutomorphicForms.BasisAevalIdentityCondition) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (K) (h : D.subsemiringDep D β) (h' : D.subsemiringDep D β') (i : β * β' = 1) (a₁ : ∀ i j, (β i j).den ∣ d)
  (a₂ : ∀ i j, (β' i j).den ∣ d)
include cn hc ce K h h' i a₁ a₂
open PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations in
theorem subringIdeal {f} (m : D.subringInProof_4 M k f) : D.subringInProof_4 (M * (d * d)) k (GaloisActionOnPoints.idealInProof D (matrixInProof_4 β) k f) := by
  refine ⟨GaloisActionOnPoints.K.idealMembership_4 cn hc ce K.toMatrixIsOpenConvexIsConnectedData (comapIdentity_6 h) m.1, fun γ g y hy => ?_⟩
  obtain ⟨δ, g', e⟩ := TransLeTransEqTheory.cjImpl h.2.2.1 ((Set.image_subset_iff.2 h.2.2.2).antisymm fun y m => ⟨_, h'.2.2.2 y m,
    show matrixInProof_4 β *ᵥ matrixInProof_4 β' *ᵥ y = y by rw [mulVec_mulVec, ← mulIdentity_4, i, matrixEqOne, one_mulVec]⟩) i (mul_eq_one_comm.1 i) a₁ a₂ g
  have : AutomorphicForms.idealInProof D γ k (GaloisActionOnPoints.idealInProof D (matrixInProof_4 β) k f) y = GaloisActionOnPoints.idealInProof D (matrixInProof_4 β) k f y := by
    rw [subringEqIdeal, idealIdentity_13 cn _ (idealIdentity_7 cn g) hy, ← e, ← idealIdentity_13 cn _ (comapIdentity_6 h) hy, ← subringEqIdeal]
    exact congrArg (· / _) (existsSubringIdeal cn m g' (h.2.2.2 y hy))
  exact ((div_eq_iff (pow_ne_zero k (AutomorphicForms.P.valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g) hy).1)).1 this).trans (mul_comm _ _)
open PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations in
theorem mulEqOneCommMaxIdentity (lv : PureShimura.F.CanonicalHeightsImpl) (dg : IsHomogeneousCondition_3) (p : 0 < d) (m : TrdegOverCondition D k θ) : TrdegOverCondition D k (idealMatrix D β k θ) := ⟨m.1, fun j f isHomogeneousIdentity => by
  have i' := mul_eq_one_comm.1 i
  refine ((dg D k _ θ m).2 _ _ j _ (InvariantKernel.J.maxIdentity lv (by positivity)) (InvariantKernel.J.subMembership_6 (subringIdeal K cn hc ce h' h i' a₂ a₁ isHomogeneousIdentity))).imp fun C e y hy => ?_
  have e₁ : f y = GaloisActionOnPoints.idealInProof D (matrixInProof_4 β) (k * j) (GaloisActionOnPoints.idealInProof D (matrixInProof_4 β') (k * j) f) y := by
    rw [idealIdentity_13 cn _ (comapIdentity_6 h) hy, ← mulIdentity_4, i', matrixEqOne, subMemIdeal cn hy]
  refine le_of_eq_of_le (congrArg _ (e₁.trans (div_eq_inv_mul _ _))) ?_
  rw [show idealMatrix D β k θ y = (D.castGt ((matrixInProof_4 β).map Complex.ofReal) y ^ k)⁻¹ • θ (matrixInProof_4 β *ᵥ y) from castGtIdentity_12 y, norm_smul, mul_pow, norm_mul, pow_mul, ← inv_pow, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e _ (h.2.2.2 y hy)) (by positivity)⟩
end

variable (matrixIdentityEqToP : GaloisActionOnPoints.LamBijectiveCondition)
include matrixIdentityEqToP
theorem evalGt_24 {t : ℂ} (h : K.idealInProof_4 c k u (t • u)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous 1) (f : P.map (c.σ : ℂ →+* ℂ) = P) :
    K.J c k (fun y => eval (u y) P) (t • fun y => eval (u y) P) := by
  have := (matrixIdentityEqToP D K c).2.2.2.2.1 _ _ _ _ _ P h p
  rw [mul_one, f] at this
  exact eventuallyMemNhdsWithinMono matrixIdentityEqToP this (fun _ _ => rfl) fun x _ => (MaxSizeSynthInstanceTheory.hom p t (u x)).trans (by rw [pow_one]; rfl)
theorem pNeNatDegree (it : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) {τ : ℂ} (p : 0 < a) (t0 : τ ≠ 0) (h : K.idealInProof_4 c k u u') (n : u c.y' ≠ 0) (ho : ∀ i, D.OpensDifferentiableAtToMulData (u · i))
    (v : K.idealInProof_4 c (k * a) (aevalIdentity_18 D a u) (τ • aevalIdentity_18 D a u)) : ∃ t : ℂ, t ≠ 0 ∧ K.idealInProof_4 c k u (t • u) := by
  obtain ⟨o, n⟩ := Function.ne_iff.1 n
  have m := c.ok.2.1
  have J := (matrixIdentityEqToP D K c).2.2.2.1
  have e : ∀ I, ∀ᶠ x in 𝓝[D.X] c.y', aevalIdentity_18 D a u' x I = τ * aevalIdentity_18 D a u x I := fun I => by
    have := (matrixIdentityEqToP D K c).2.2.2.2.1 _ k a u u' (∏ l, X (I l)) h (by
      simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _)
    simp only [map_prod, map_X, eval_X] at this
    exact ((J _ _ _ this).2.2.2.1 _).1 (v I)
  have isUnitComap := ((it D _).2.1 _ m ((it D _).1.1 (ho o) _ m)).1
  have nz := Tendsto.eventually_ne isUnitComap n
  have e0 : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = τ := (e fun _ => o).mp (nz.mono fun x z w => by
    simp only [aevalIdentity_18, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w
    rw [div_pow, w, mul_div_cancel_right₀ _ (pow_ne_zero _ z)])
  have e1 := e0.self_of_nhdsWithin m
  have q : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = (u' c.y' o / u c.y' o) ^ a → u' x o / u x o = u' c.y' o / u c.y' o :=
    Tendsto.eventually (((it D _).2.1 _ m (J _ _ _ (h o)).2.1).1.div isUnitComap n) (rtImpl p _)
  generalize u' c.y' o / u c.y' o = t at e1 q
  have t1 : t ≠ 0 := fun z => t0 (by rw [← e1, z, zero_pow p.ne'])
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 p
  refine ⟨t, t1, fun i => ((J _ _ _ (h i)).2.2.2.1 _).2 ?_⟩
  filter_upwards [e (Fin.cons i fun _ => o), e0, nz, q] with x w finsuppStrictBound z q
  simp only [aevalIdentity_18, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (div_eq_iff z).1 (q (finsuppStrictBound.trans e1.symm))] at w
  exact mul_right_cancel₀ (pow_ne_zero b (mul_ne_zero t1 z)) (w.trans (by rw [← e1]; show _ = t * u x i * _; ring))

theorem injectiveIdentityMvPolynomial (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition)
    (ixImpl : mvPolynomialInProof_2.OneCardCondition) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (el : GaloisActionOnPoints.IsAlgebraicSubDepCondition) (it : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) (differentiableOnGtEval : GaloisActionOnPoints.IntermediateFieldCountableCondition) (pf : GaloisActionOnPoints.submoduleSubmodule_2) (one : ExpArithmeticActionCondition) (dg : IsHomogeneousCondition_3) (containsSpecialLinearLeTrans_2 : SubgroupEquivSubalgebraCondition (A 20))
    (g : submoduleCompletion F) (tiImpl : SubringCardCondition_4 F^[3]) (ac : SubringCoreConditionCondition F) (co : BasisAevalIdentityCondition F) : SubringSubmoduleCompletionCondition F := fun D R Q H K Y smImpl B hB N L σ f => by
  obtain ⟨s, e, injectiveIdentity⟩ : ∃ s : Sc, (∀ j, s.mvPolynomialInProof_3 j = F^[j] B) ∧ ∀ i j, F^[i] (s.mvPolynomialInProof_3 j) = s.mvPolynomialInProof_3 (i + j) :=
    ⟨monoMvPolynomial g (le_trans Q.sd.1 hB), fun _ => rfl, fun i j => (Function.iterate_add_apply F i j B).symm⟩
  replace f : ∀ j ≤ 99 * 99, subgroupRingAut (s.mvPolynomialInProof_3 j) σ := fun j l z h =>
    f z (impOfNatLe h ((s.up l).trans_eq ((e _).trans (congrFun (Function.iterate_mul F 99 99) B))))
  have b : ∀ j, B ≤ s.mvPolynomialInProof_3 j := fun j => (e 0).ge.trans s.up
  have b' : ∀ j, R ≤ s.mvPolynomialInProof_3 j := fun j => le_trans hB (b j)
  have f2 : F ≤ F^[2] := matrixEqTrace g (j := 1) (by omega)
  obtain ⟨c, cm⟩ : ∃ c, subgroupEquiv_3 D (s.mvPolynomialInProof_3 1) c := by_contra fun n => one_ne_zero (Q.subringEqOne B hB (D.subMembership 3) 0 (Nat.zero_le _) (fun _ => 1)
    ⟨le_rfl, by simp, (Subgroup.relIndex_self _).trans_le (L.1.trans_le L.2.2)⟩ (InvariantKernel.J.arithmeticActionIff.2 ⟨(AutomorphicForms.P.subalgebraInProof_6 D).one_mem, fun _ _ _ _ =>
      ((mul_one _).trans (pow_zero _)).symm⟩) (fun y h => (n ⟨y, h.mono (e 1).ge⟩).elim) _ AutomorphicForms.P.mvPolynomialEqSum)
  obtain ⟨α, a1, a2, finrankEqProd⟩ := containsSpecialLinearLeTrans_2 D _ c (ofNatLeSubsemiringDep Q.sd (b' 1)) cm
  replace a1 := subalgebraInProof_36 a1 ((powBoundInProof_5 g (n := 3) (by omega) _).trans_eq (injectiveIdentity 3 1))
  replace a2 := subalgebraInProof_36 a2 ((powBoundInProof_5 g (n := 3) (by omega) _).trans_eq (injectiveIdentity 3 1))
  have h := finrankEqProd.1.1
  have h' := ((el D).2.1 α finrankEqProd.1).1.1
  have i : α * α⁻¹ = 1 := mul_nonsing_inv α (Ne.isUnit fun z => (comapIdentity_6 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _))))
  have : mulIdentity s N 0 := ⟨L.2.2.trans (b 0)⟩
  have L' : subringInProof (N * ((s.mvPolynomialInProof_3 (3 + 1)).factorial * (s.mvPolynomialInProof_3 (3 + 1)).factorial)) (s.mvPolynomialInProof_3 7) :=
    ⟨mul_pos L.1 (by positivity), L.2.1.mul_right _, subgroupEquivEval s _ _⟩
  obtain ⟨w, r, η, wd, sz, ⟨bs, -⟩, v⟩ := H _ (b' 7) _ _ L' (s.mvPolynomialInProof_3 1).factorial_pos (subgroupEquivEval s _ _)
  replace sz := sz.trans_eq (injectiveIdentity 1 7)
  have pyImpl : ∀ {k a t} {u : _ → Fin t → ℂ}, w = k * a → t ≤ F B → (∀ i, D.subringInProof_4 _ k (u · i)) → TrdegOverCondition D k u → Val F^[2] D (s.mvPolynomialInProof_3 11) u →
      TotalDegreeMatrixCondition D (fun z => σ z = z) 1 η (aevalIdentity_18 D a u) := fun {k a t u} singleIdentity l isHomogeneousIdentity zilberPinkConjectureEqToL v' =>
    have : mulIdentity s (w + r) 8 := ⟨sz⟩
    have : mulIdentity s t 1 := ⟨l.trans (e 1).ge⟩
    have : mulIdentity s a 8 := ⟨((Nat.le_mul_of_pos_left a zilberPinkConjectureEqToL.1).trans singleIdentity.ge).trans (le_of_add_le_left sz)⟩
    (fderivEqAdd g tiImpl Q (b' 11) (subringInProof_92 L' s.up) singleIdentity (subgroupEquivEval s _ _) bs (v.mono le_rfl s.up) isHomogeneousIdentity zilberPinkConjectureEqToL v').mono fun z h =>
      f _ (by omega) z (impOfNatLe h (injectiveIdentity 27 11).le)
  have lm : ∀ M, 3 ∣ M → M ∣ N → subringInProof M B := fun M m n => ⟨Nat.pos_of_dvd_of_pos n L.1, m, (Nat.le_of_dvd L.1 n).trans L.2.2⟩
  have pm : ∀ M, 3 ∣ M → M ∣ N → ∃ a, w = Y.w M * a ∧ TotalDegreeMatrixCondition D (fun z => σ z = z) 1 η (aevalIdentity_18 D a (Y.η M)) := fun M m n =>
    have y := smImpl B hB M (lm M m n)
    have z := (Y.bs M (lm M m n).1 m).2
    ((Nat.dvd_factorial z.2.1 ((le_of_add_le_left y.1).trans (e 1).ge)).trans wd).imp fun a singleIdentity => ⟨singleIdentity, pyImpl singleIdentity (le_of_add_le_right y.1)
      (fun i => AlgebraicCoordinates.K.subringInProof_38 (z.2.2.1 i) (n.mul_right _)) (impTransLe m z) (y.2.mono f2 (b 11))⟩
  have b3Impl := (Y.bs 3 three_pos dvd_rfl).2
  have hRLeY := smImpl B hB 3 (lm 3 dvd_rfl L.2.1)
  obtain ⟨ε, subIdentity_4, -⟩ := epImpl D
  obtain ⟨a, rfl, p3Impl⟩ := pm 3 dvd_rfl L.2.1
  have T := one D K _ _ _ b3Impl σ ε α _ a r η c cm.1.1 finrankEqProd subIdentity_4 L'.1 L'.2.1 bs (f 0 (by omega) _ (monicXPowAddCTwoNeZero (le_trans (by decide) (s.factorialBoundIdentity 0))))
    (fun i => f 1 (by omega) _ (OptMemAlgebraicClosureIffTheory.algebraMapIff_2 Complex.ofRealHom (cm.2 (i, ()))))
    (divNeZeroMapNeZero (f _ (by omega)) ((v _ le_rfl c (cm.mono s.up)).mono (injectiveIdentity 1 7).le))
    (constantCoeffEqAdd (s.factorialBoundIdentity _) ((le_of_add_le_right sz).trans s.up) (f _ (by omega))
      (matrixCommuteEq (co D R Q _ (b' _) _ _ _ η (subringInProof_92 L' s.up) sz bs (v.mono le_rfl s.up)) (injectiveIdentity 9 _).le)) p3Impl
    (pyImpl rfl (le_of_add_le_right hRLeY.1) (fun j => subringIdeal K cn hc ce h h' i (den a1) (den a2) (AlgebraicCoordinates.K.subringInProof_38 (b3Impl.2.2.1 j) L.2.1))
      (mulEqOneCommMaxIdentity K cn hc ce h h' i (den a1) (den a2) lv dg (Nat.factorial_pos _) (impTransLe dvd_rfl b3Impl)) fun B' o y c => by
        rw [castGtIdentity_12]
        exact MaxSizeSynthInstanceTheory.matrixIdentity_152 (hRLeY.2 _ (((b 11).trans o).trans (succHG g _)) _ ((subgroupEquivMatrix addBound_3 mulVecLinArithmeticAction lieClosure (le_trans (s.factorialBoundIdentity 11) o)
          (Q.sd.2.1.1.trans ((b' 11).trans o)) h (subalgebraInProof_36 a1 (le_trans s.up o)) c).mono (MaxSizeSynthInstanceTheory.submoduleMatrix_10 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (GaloisActionOnPoints.K.castGtDistinct cn (comapIdentity_6 h) c.1.1).1)))
  suffices valuationLtOne : ∀ d : numberFieldHeight D, d.σ = σ → _ → TwoFamGenSymData K Y N d from fun y m => (T y m).imp (.imp fun d u => ⟨u.1, u.2.1, valuationLtOne d u.1 u.2.2⟩)
    (.imp fun d u => ⟨u.1, u.2.1, valuationLtOne d u.1 u.2.2⟩)
  rintro d rfl ⟨hValuationSubringGtPowerSeries, t, t0, j⟩
  refine ⟨hValuationSubringGtPowerSeries, fun M m n => ?_⟩
  obtain ⟨a', singleIdentity, t₀, P, n0, hP⟩ := pm M m n
  obtain ⟨⟨j', argInProof⟩, z⟩ := Y.bs M (lm M m n).1 m
  have y := smImpl B hB M (lm M m n)
  have rk : ∀ i, GaloisActionOnPoints.CardMonoCondition D (Y.w 3 * j') (Y.η M · i) := fun i => argInProof ▸ (GaloisActionOnPoints.EqOfNhdsWithinFgIffTheory.finrankLeMinpoly cn mulBoundInProof ixImpl (lm M m n).1 (z.2.2.1 i) (one_mem _)).2
  choose u' hu using fun i => (differentiableOnGtEval D K _ _ _ d.ok.1 ((pf D K _ _ _ b3Impl _ d.ok.1 j').1 _ (rk i))).1 d rfl
  rw [← argInProof] at hu
  rw [singleIdentity] at j
  refine (pNeNatDegree matrixIdentityEqToP it (a := a') (τ := d.σ t₀ * t / t₀) (u' := fun y i => u' i y) (Nat.pos_of_mul_pos_left (bs.2.1.trans_eq singleIdentity))
    (div_ne_zero (mul_ne_zero ((map_ne_zero _).2 n0) t0) n0) hu ((dg D _ _ _ (impTransLe m z)).1 _ d.ok.2.1) (fun i => (z.2.2.1 i).1.1)
    fun I => eventuallyMemNhdsWithinMono matrixIdentityEqToP (mapSubMapOne matrixIdentityEqToP (evalGt_24 matrixIdentityEqToP j (hP I).1 (MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans ((hP I).2.1 μ))) t₀)
      (fun x m => ((hP I).2.2 x m).symm) fun x m => ?_).imp fun t' j1Impl => ⟨j1Impl.1, fun γ hγ i => ?_⟩
  · show d.σ t₀ * (t * eval (η x) (P I)) = d.σ t₀ * t / t₀ * aevalIdentity_18 D a' (Y.η M) x I
    rw [(hP I).2.2 x m]; field_simp
  obtain ⟨G, g1, g2⟩ := ac D R Q _ (b' 1) M _ _ _ (subringInProof_92 (lm M m n) (b 1)) (y.1.trans (e 1).ge) (addLeVal z) (y.2.mono le_rfl (b 1)) γ hγ
  have ev : ∀ x ∈ D.X, eval (Y.η M x) (∑ l, C (G i l) * X l) = AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i) x := fun x m => by
    rw [g2 x m]; simp [mulVec, dotProduct]
  refine eventuallyMemNhdsWithinMono matrixIdentityEqToP (evalGt_24 matrixIdentityEqToP j1Impl.2 (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℂ l).C_mul _) ?_) ev fun x m => congrArg (t' * ·) (ev x m)
  simp only [map_sum, map_mul, map_C, map_X]
  exact Finset.sum_congr rfl fun l _ => congrArg (C · * _) (f _ (by omega) _ (impOfNatLe (g1 i l) (injectiveIdentity 9 1).le))

end PureShimuraBounds.CanonicalModels.LeOfAddLeRightLeOfAddLeLeftTheory
