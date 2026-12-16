import P.PureShimuraBounds.CanonicalModels.MulLinearMapHd
import P.PureShimuraBounds.CanonicalModels.MemOfMemNhdsWithinTendstoAt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.MatrixPosDefCondition Function
open W (IsStarProjectionCondition PrimeMatrixCondition existsFderivContDiff aevalIff_2)
open InvariantKernel (isAlgebraicIff mvPowerSeries_2 MatrixZModCondition ModelClosedConditionCondition)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition)
open AutomorphicForms.P (mvPolynomialEqSum arithmeticActionMembership)
open ValInvImpTheory (powIdentity_2 coeffEqSupport finrankEqSubmodule evalGtIdentity traceEqZero)
variable {F : ℕ → ℕ}

theorem memInProof_2 (g : submoduleCompletion F) (dec : MatrixSubalgebraCondition_2 F) {D : Dt} {R : ℕ} (sd : mvPowerSeries_3 D R) : ∃ (m : ℕ) (E : Fin m → Dt) (π : _) (ι : _), commuteInProof D E π ι ∧
    ∀ j, mvPowerSeries_3 (E j) (A 2 (F R)) ∧ subalgebraInProof_3 (F R) (π j) ∧ subalgebraInProof_3 (F R) (ι j) ∧ (E j).n ≤ F R := by
  obtain ⟨m, E, π, ι, a, b⟩ := dec D R sd
  choose a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 using a
  have s := ofNatLeSubsemiringDep sd (succHG g R)
  refine ⟨m, fun j => AutomorphicForms.P.normLeC (mvPolynomialIsHomogeneous_2 (ackBound_2 j) mvPolynomialEqSum), π, ι, ⟨fun j => ⟨fun e => (a2 j).1 ?_, (a2 j).2⟩, fun j => ⟨(ackBound_2 j).1, fun y u =>
    (AutomorphicForms.P.connectedComponentInEqCastGtEq _).ge (mvPolynomialIsHomogeneous_2 (ackBound_2 j) u)⟩, ackBound_3, fun i j => a7 j i, fun y u => (Finset.sum_congr rfl fun j _ =>
      (FixedLocusForms.ModCastBetaReduceTheory.aevalIffIdentity _ _ _).symm).trans (b y u), fun _ => rfl⟩, fun j => ⟨⟨ValInvImpTheory.factorialBound s.1, (ofNatLeSubsemiringDep (a1 j) (rBound_3 2 _)).2.1,
        mulIdentityCast s.1 s.2.1.1 (a3 j) s.2.2⟩, a3 j, a4Impl j, (a1 j).2.1.1⟩⟩
  obtain ⟨v, -, k, -⟩ := ((mvPolynomialIdentity_8 (E j)).2.2.2.2 _ (mvPolynomialIsHomogeneous_2 (ackBound_2 j) mvPolynomialEqSum)).2.2.1 _ mvPolynomialEqSum
  rw [k, show matrixInProof_4 (π j) *ᵥ D.y₀ = 0 from e, mulVec_zero]

variable {D : Dt} {m : ℕ} {E : Fin m → Dt} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {B : ℕ} (cn : AutomorphicForms.BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (g : submoduleCompletion F) (c : commuteInProof D E π ι) (sd : mvPowerSeries_3 D B)
  (h : ∀ j, SubgroupSubgroupOfCarrier F (E j) (F (F B)) ∧ subalgebraInProof_3 (F B) (π j) ∧ subalgebraInProof_3 (F B) (ι j) ∧ (E j).n ≤ F B)
theorem matrixFactorialBound {R} {x : ∀ j, MatrixMvPolynomialCondition (E j).n ℝ} (b : ContainsSpecialLinearImpl R) (l : m ≤ R) (h : ∀ j, MvPolynomialMatrixCondition ℝ (A 2 R) (matrixInProof_4 (ι j) *ᵥ x j)) :
    MvPolynomialMatrixCondition ℝ (A 3 R) (polynomialMvPolynomial_6 ι x) := fun i => by
  have := sumLeCard_6 (f := fun j => (matrixInProof_4 (ι j) *ᵥ x j) i.1) (ValInvImpTheory.factorialBound (j := 2) b) (powIdentity_2 ((Fintype.card_fin _).trans_le l)) fun j => h j i
  rwa [addIdentity_20, ← Finset.sum_apply] at this
section
include cn kroneckerMapEqTrace g c sd h
theorem mvPolynomialEqEval_4 {Γ} (l : MatrixZModCondition D Γ B) (k j) : ∃ (Γ' : _) (T : Finset _) (s : _ → _ → ℂ), MatrixZModCondition (E j) Γ' (F (F B)) ∧ ↑T ⊆ (E j).X ∧
    T.card ≤ F (F (F B)) * (k + 1) ^ existsFderivContDiff (E j) ∧ (∀ t, s t ∈ submoduleInProof_158 (E j) Γ' k) ∧ ∀ f ∈ submoduleInProof_158 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) →
      (fun t => f (polynomialMvPolynomial_6 ι (update x j t))) ∈ submoduleInProof_158 (E j) Γ' k ∧ f (polynomialMvPolynomial_6 ι x) = ∑ t ∈ T, f (polynomialMvPolynomial_6 ι (update x j t)) * s t (x j) := by
  have b := (ofNatLeSubsemiringDep sd (succHG g B)).1
  obtain ⟨Γ', l', t⟩ := c.idealInProof (fun j => factorialMemSubring (h j).2.1) (fun j => factorialMemSubring (h j).2.2.1) cn kroneckerMapEqTrace (Nat.factorial_pos _) l j
  have d := traceEqZero b (j := 0) le_rfl
  replace l' := memPtsCastLe l' (toF g (evalGtIdentity b (powIdentity_2 (succHG g B)) (finrankEqSubmodule b (evalGtIdentity b (coeffEqSupport b (by omega)) (evalGtIdentity b d d))
    (finrankEqSubmodule b (powIdentity_2 (h j).2.2.2) (coeffEqSupport b (by omega))))))
  obtain ⟨T, s, t1, t2, t3Impl, univPiFinset⟩ := aevalIdentity (submoduleInProof_158 (E j) Γ' k) (E j).X fun n f p q => (h j).1.dim _ le_rfl Γ' k n f l' (fun i => equivPerm.2 (p i)) q
  exact ⟨Γ', T, s, l', t1, t2, t3Impl, fun f p x q => ⟨t k f p x q, by simpa only [update_eq_self] using univPiFinset _ (t k f p x q) _ (q j)⟩⟩
theorem nLePow_21 {Γ k n} {f : _ → Fin n → ℂ} (l : MatrixZModCondition D Γ B) (p : ∀ i, mvPowerSeries_2 D Γ 1 k (f · i)) (q : StarIdentityConstantCoeffCondition D f) :
    n ≤ casesZero F B * (k + 1) ^ existsFderivContDiff D := by
  choose Γ' T s _ t1 t2 _ univPiFinset using mvPolynomialEqEval_4 cn kroneckerMapEqTrace g c sd h l k
  have b := ofNatLeSubsemiringDep sd ((succHG g B).trans ((succHG g _).trans (succHG g _)))
  have : LinearIndependent ℂ fun i (t : ∀ j, T j) => f (polynomialMvPolynomial_6 ι fun j => t j) i := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 q a (funext fun y => by
      have w : (∑ i, a i • (f · i)) ∈ submoduleInProof_158 D Γ k := sum_mem fun i _ => Submodule.smul_mem _ _ (equivPerm.1 (p i))
      have := normLePow_3 t1 (f := fun x => (∑ i, a i • (f · i)) (polynomialMvPolynomial_6 ι x)) (fun j x u v => (univPiFinset j _ w x u).2.trans
        (Finset.sum_eq_zero fun t r => mul_eq_zero_of_left (v t r) _)) (fun x u => by
          simpa using congrFun z fun j => ⟨x j, u j⟩) _ fun j => mvPolynomialIsHomogeneous_2 (c.h j) y.2
      simpa [show polynomialMvPolynomial_6 ι (fun j => matrixInProof_4 (π j) *ᵥ y.1) = y from c.p _ y.2] using this)
  have := this.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at this
  refine (this.trans (Finset.prod_le_prod' fun j _ => (Fintype.card_coe _).trans_le (t2 j))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (toFSubmoduleCompletion g (finrankEqSubmodule b.1 (j := 0) le_rfl (c.natAbsLeSubgroup.trans b.2.1.1))) (Nat.pow_le_pow_right k.succ_pos c.pderivGt_4)
theorem valueEqZero_830 {Γ k f} (a : k ≤ B) (l : MatrixZModCondition D Γ B) (p : mvPowerSeries_2 D Γ 1 k f) (q : ∀ y, subgroupEquiv_3 D (casesZero F B) y → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  choose Γ' _ _ t0 _ _ _ univPiFinset using mvPolynomialEqEval_4 cn kroneckerMapEqTrace g c sd h l k
  have e := (succHG g (F B)).trans (succHG g _)
  have b := ofNatLeSubsemiringDep sd ((succHG g B).trans e)
  intro y hy
  rw [← c.p y hy]
  refine normLePow_3 (X := fun j => (E j).X) (T := fun j => {t | subgroupEquiv_3 (E j) (F (F (F B))) t}) (fun j t u => u.1.1) (f := fun x => f (polynomialMvPolynomial_6 ι x))
    (fun j x u v => ?_) (fun x u => q _ ⟨c.filterGt_2 fun j => (u j).1, monotoneIterateOfIdLe (matrixFactorialBound b.1 (c.natAbsLeSubgroup.trans b.2.1.1) fun j =>
      mulIdentityCast b.1 ((h j).2.2.2.trans e) (subalgebraInProof_36 (h j).2.2.1 e) (u j).2) (toFSubmoduleCompletion g (j := 3) le_rfl)⟩) _ fun j => mvPolynomialIsHomogeneous_2 (c.h j) hy
  simpa only [update_eq_self] using (h j).1.subringEqOne _ le_rfl _ k (a.trans ((succHG g B).trans (succHG g _))) _ (t0 j)
    (equivPerm.2 (univPiFinset j f (equivPerm.1 p) x u).1) v _ (u j)
theorem existsSubMembership_5 (psImpl : AutomorphicForms.submoduleInProof_10) (fg : FixedLocusForms.SubringCondition_3) (sr : ∀ j, SubringSubMembershipCondition_2 F (E j) (F (F B))) {M} (lv : subringInProof M B) :
    ∃ Γ ≤ D.subMembership M, ∃ k r u, PullAddSubmonoidCondition (r := r) (casesZero F) D B Γ k u := by
  have b := (ofNatLeSubsemiringDep sd (succHG g B)).1
  have hd := fun j => factorialMemSubring (h j).2.1
  have hd' := fun j => factorialMemSubring (h j).2.2.1
  have d1 : (F B).factorial ≤ A 1 (F B) := traceEqZero b (j := 0) le_rfl
  have d0 := (F B).factorial_pos
  generalize (F B).factorial = d at hd hd' d0 d1
  have inlInr_2 := mul_pos lv.1 (mul_pos d0 d0)
  have d2 : d * d ≤ A 2 (F B) := evalGtIdentity b d1 d1
  have submoduleMatrix : M * (d * d) ≤ A 3 (F B) := evalGtIdentity b (powIdentity_2 (lv.2.2.trans (succHG g B))) d2
  choose Γ l k r u s using fun j => sr j _ le_rfl (M * (d * d) * (d * d)) ⟨mul_pos inlInr_2 (mul_pos d0 d0),
    (lv.2.1.mul_right _).mul_right _, toF g (j := 4) (evalGtIdentity b submoduleMatrix (ValInvImpTheory.up d2))⟩
  choose a ha using fun j => Finset.dvd_prod_of_mem k (Finset.mem_univ j)
  have e3Impl := (succHG g B).trans ((succHG g _).trans (succHG g _))
  have b3Impl := ofNatLeSubsemiringDep sd e3Impl
  have maxLeMaxRightMap : (Finset.univ : Finset (Fin m)).card ≤ F (F (F B)) := (Finset.card_fin m).trans_le (c.natAbsLeSubgroup.trans b3Impl.2.1.1)
  have K0 : 0 < ∏ j, k j := Finset.prod_pos fun j _ => (s j).isHomogeneousIdentity.2.1
  have modelInProof : F (F (F B)) ^ (Finset.univ : Finset (Fin m)).card ≤ A 1 (F (F (F B))) := finrankEqSubmodule b3Impl.1 (j := 0) le_rfl maxLeMaxRightMap
  have K1 := (Finset.prod_le_pow_card _ k _ fun j _ => le_of_add_le_left (s j).sz.2.1).trans modelInProof
  generalize ∏ j, k j = K at ha K0 K1
  have a0 : ∀ j, 0 < a j := fun j => Nat.pos_of_mul_pos_left (K0.trans_eq (ha j))
  have a1 := fun j => (Nat.le_mul_of_pos_left (a j) (s j).isHomogeneousIdentity.2.1).trans ((ha j).ge.trans K1)
  have nz := fun y (hy : y ∈ D.X) j => valueNeZero_274 psImpl (s j).isHomogeneousIdentity.2 (mvPolynomialIsHomogeneous_2 (c.h j) hy)
  have ixImpl := fun j => comapDistinct (S := subgroupInProof (π j)) (K := D.subMembership (M * (d * d))) (fun γ t => (c.totalDegreeIffEval hd hd' lv.2.1 t j).imp fun _ v =>
    ⟨subMembershipLePow lv.2.1 v.1, v.2⟩) (s j).sz.1.2.1.ne'
  have e := (Fintype.equivFin (∀ j, Fin (a j) → Fin (r j))).symm
  have v1 : MatrixZModCondition D (D.subMembership (M * (d * d)) ⊓ ⨅ j, isPullbackSpec (subgroupInProof (π j)) (D.subMembership (M * (d * d))) (Γ j)) (casesZero F B) := by
    have t : (M * (d * d)) ^ D.n ^ 2 ≤ F (F B) :=
      toF g (j := 4) (finrankEqSubmodule b submoduleMatrix (finrankEqSubmodule b (j := 2) (powIdentity_2 (sd.2.1.1.trans (succHG g B))) (coeffEqSupport b (by omega))))
    refine memPtsCastLe (maxIdentitySubgroup (Y := A 1 (F (F (F B)))) inf_le_left ?_ inlInr_2 (lv.2.1.mul_right _))
      (toFSubmoduleCompletion g (j := 2) (evalGtIdentity b3Impl.1 le_rfl (powIdentity_2 (t.trans (succHG g _)))))
    rw [Subgroup.inf_relIndex_left]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (ixImpl j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (ixImpl j).2.trans (s j).sz.1.2.2).trans modelInProof)⟩
  have v2 : Fintype.card (∀ j, Fin (a j) → Fin (r j)) ≤ A 3 (F (F (F B))) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ (A 2 (F (F (F B)))) fun j _ =>
      finrankEqSubmodule b3Impl.1 (powIdentity_2 (le_of_add_le_right (s j).sz.2.1)) (a1 j)).trans (finrankEqSubmodule b3Impl.1 le_rfl (powIdentity_2 maxLeMaxRightMap))
  refine ⟨_, inf_le_left.trans (subMembershipLePow (dvd_mul_right _ _)), K, _, fun y => matrixInProof_26 a (fun j => u j (matrixInProof_4 (π j) *ᵥ y)) ∘ e,
    ⟨v1, toFSubmoduleCompletion g (j := 4) (ValInvImpTheory.ad b3Impl.1 (ValInvImpTheory.up K1) v2), fun B' t y p => ?_⟩,
    ⟨fun i => equivPerm.2 (And.intro ?_ fun γ t y hy => ?_), K0, fun j f p => ?_⟩, fun y hy y' hy' ⟨z, z0, p⟩ => ?_⟩
  · have t1 := g.mono t
    have t3Impl := g.mono (g.mono t1)
    choose n z z0 w using fun j => (s j).sz.2.2 _ (g.mono t1) _ ⟨hcmImpl (c.h j) p.1, monotoneIterateOfIdLe (mulIdentityCast (b.trans t1)
      (sd.2.1.1.trans (t.trans (succHG g _))) (subalgebraInProof_36 (h j).2.1 t1) (monotoneIterateOfIdLe p.2 (succHG g _))) (toF g (j := 2) le_rfl)⟩
    have b' : ContainsSpecialLinearImpl (F (F (F B'))) := b3Impl.1.trans t3Impl
    refine ⟨fun v => matrixNeZero_7 n (e.surjective.injective_comp_right v), _, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
      pow_ne_zero (a j) (z0 j), fun i => ?_⟩
    beta_reduce
    rw [Function.comp_apply, ← matrixIdentity_668 (w := fun j i => z j * u j (matrixInProof_4 (π j) *ᵥ y) i) fun _ _ => rfl]
    exact impOfNatLe (containsSpecialLinearSubalgebra (ValInvImpTheory.factorialBound (j := 1) (ValInvImpTheory.factorialBound (j := 1) b')) (powIdentity_2 (powIdentity_2 (maxLeMaxRightMap.trans t3Impl))) fun j => containsSpecialLinearSubalgebra (ValInvImpTheory.factorialBound (j := 1) b')
      ((Fintype.card_fin _).trans_le ((a1 j).trans (monotoneInProof_9 1 t3Impl))) fun _ => impOfNatLe (w j _) (rBound_3 1 _)) (toFSubmoduleCompletion g (j := 3) (by rw [addIdentity_20, addIdentity_20]))
  · exact AutomorphicForms.P.powGtMem ((AutomorphicForms.P.subalgebraInProof_6 D).prod_mem (t := Finset.univ) fun j _ => (AutomorphicForms.P.subalgebraInProof_6 D).prod_mem (t := Finset.univ) fun t _ =>
      matrixMembership_12 (c.h j) (c.b j) (equivPerm.1 ((s j).isHomogeneousIdentity.1 (e i j t))).1) fun y _ => by simp only [Function.comp_apply, matrixInProof_26, Finset.prod_apply]
  · choose _ δ t1 t2 using fun j => normIff_5.1 (Subgroup.mem_iInf.1 t.2 j)
    rw [c.castGtIdentity_7 t2 hy, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (congrArg _ (ha j)).trans (pow_mul _ _ _)]
    exact matrixIdentity_668 (fun j i => (congrArg (u j · i) (arithmeticActionEqMatrix (t2 j) y).symm).trans
      ((equivPerm.1 ((s j).isHomogeneousIdentity.1 i)).2 _ (t1 j) _ (mvPolynomialIsHomogeneous_2 (c.h j) hy))) _
  · choose Γ' T σ t0 t1 _ t3Impl univPiFinset using mvPolynomialEqEval_4 cn kroneckerMapEqTrace g c sd h (Γ := D.subMembership 3) ⟨le_rfl, by
      rw [Subgroup.relIndex_self]; exact ⟨one_pos, le_trans (by norm_num) sd.1⟩⟩ (K * j)
    choose C hC using fun i t => mulBoundInProof_21 ((fg (E i) _ _ _ _ _ (c.s i) (s i).sz.1 (s i).isHomogeneousIdentity.2.1 (s i).isHomogeneousIdentity.1 (s i).isHomogeneousIdentity.2.2).2 _ _ (a i * j) _
      (t0 i) (by rw [← mul_assoc, ← ha]; exact equivPerm.2 (t3Impl i t)))
    refine ⟨(∑ x ∈ Fintype.piFinset T, ‖f (polynomialMvPolynomial_6 ι x)‖) * ∏ i, ∑ t ∈ T i, |C i t|, fun y hy => ((congrArg (‖f ·‖) (c.p y hy)).ge.trans
      (normLePow t1 (ω := fun i x => (∑ t ∈ T i, |C i t|) * (‖u i x‖ ^ a i) ^ j) (f := fun x => ‖f (polynomialMvPolynomial_6 ι x)‖) (q := (0 ≤ ·))
        (fun i x z v z0 w => ?_) (fun _ _ _ _ => by positivity) (by positivity) (fun x v => Finset.single_le_sum
          (f := fun x => ‖f (polynomialMvPolynomial_6 ι x)‖) (fun _ _ => norm_nonneg _) (Fintype.mem_piFinset.2 v)) _ fun i => mvPolynomialIsHomogeneous_2 (c.h i) hy)).trans ?_⟩
    · rw [(univPiFinset i f p x v).2, Finset.sum_mul, Finset.mul_sum, ← pow_mul]
      exact norm_sum_le_of_le _ fun t r => norm_mul_le_of_le (w t r) ((hC i t _ (v i)).trans (by gcongr; exact le_abs_self _))
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← mul_assoc, e.surjective.pi_norm_comp]
    gcongr
    exact prodLeMatrix (nz y hy)
  choose δ t1 t2 using fun j => (s j).sep _ (mvPolynomialIsHomogeneous_2 (c.h j) hy) _ (mvPolynomialIsHomogeneous_2 (c.h j) hy')
    (cDistinct_2 a0 (nz y hy) z0 (e.surjective.injective_comp_right p) j)
  obtain ⟨γ, v, w⟩ := c.up hd hd' fun j => l j (t1 j)
  exact ⟨γ, ⟨v, Subgroup.mem_iInf.2 fun j => normIff_5.2 ⟨v, _, t1 j, w j⟩⟩, ((c.p _ hy').symm.trans
    (congrArg (polynomialMvPolynomial_6 ι) (funext t2))).trans (c.arithmeticActionIdentity_52 (la v) w hy).symm⟩
end
include cn kroneckerMapEqTrace g in
theorem prodIdentity_2 (psImpl : AutomorphicForms.submoduleInProof_10) (fg : FixedLocusForms.SubringCondition_3) : UpdateFielCondition F := fun dec red hs D R sd => by
  obtain ⟨m, E, π, ι, c, h⟩ := memInProof_2 g dec sd
  have l : ∀ B ≥ R, A 2 (F R) ≤ F (F B) := fun B b => (toF g (j := 2) le_rfl).trans (g.mono (g.mono b))
  have k := fun B (b : B ≥ R) j => And.intro ((hs _ _ (h j).1 (c.s j)).1.mono le_rfl (l B b)) (And.intro (subalgebraInProof_36 (h j).2.1 (g.mono b))
    (And.intro (subalgebraInProof_36 (h j).2.2.1 (g.mono b)) ((h j).2.2.2.trans (g.mono b))))
  exact ⟨⟨sd, fun B b _ _ _ _ => nLePow_21 cn kroneckerMapEqTrace g c (ofNatLeSubsemiringDep sd b) (k B b), fun B b _ _ a _ => valueEqZero_830 cn kroneckerMapEqTrace g c (ofNatLeSubsemiringDep sd b) (k B b) a,
    fun B b M v => subgroupClosureMono ((red D B (ofNatLeSubsemiringDep sd b)).2.2 M v.1 v.2.2) (matrixEqTrace g (j := 1) (k := 99) (by omega) B)⟩,
    fun B b _ => existsSubMembership_5 cn kroneckerMapEqTrace g c (ofNatLeSubsemiringDep sd b) (k B b) psImpl fg fun j => (hs _ _ (h j).1 (c.s j)).2.mono le_rfl (l B b)⟩

end PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
