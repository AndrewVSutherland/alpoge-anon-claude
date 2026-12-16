import P.PureShimuraBounds.SpreadingOutSubrings.Submodule
import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.IntegralShimuraModels.IntegralLieConnections.MvPolynomialAlgebraicNumbers2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.ImpHidingTheory
open MvPolynomial hiding funext
open PureShimura PureShimura.IntegralLieConnections Fintype
open IntegralLieConnections.P (injectiveInProof_4)
open GradedRingModels (subgroupInProof AlgebraicNumbersImpl)
open M (inlEqPow submoduleAddSubmonoid modelInProof_2 ModelElimCondition GeneralPositionImpl)
open AckLeAckLtAckRightTheory (subringMono matrixInProof_46 matrixMvPolynomial_4 matrixMvPolynomial_2 submoduleRename)
open scoped Classical
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R R' b e j n : ℕ} {F : ℕ → ℕ} {x : T.X} {Φ u : T.R} {f : T.F}

theorem algebraMapInProof_2 {G : Subgroup T.G} {z : ℂ} (h : Val G x f z) (q : T.φ f * T.ι u = T.ι Φ) : z * T.ev x u = T.ev x Φ := by
  obtain ⟨_, p, -, g, -, -, -, g0Impl, a, c⟩ := h
  refine mul_right_cancel₀ g0Impl ?_
  rw [mul_right_comm, c, ← map_mul, ← map_mul]
  exact congrArg _ (injectiveInProof_4 (by rw [map_mul, map_mul, ← a, ← q, mul_right_comm]))
theorem mvPolynomialIdentity_8 (h : GeneralPositionImpl x) : ∃ ε, subgroupInProof_4 x ε := by
  obtain ⟨L, ε, a, -⟩ := lMembership_5 T ⊥ x
  have : ∀ f, f ∈ L := fun f => by
    obtain ⟨j, p, g, p1, g1, e⟩ := (T.rangeIff _).1 ⟨f, rfl⟩
    obtain rfl | g0Impl := eq_or_ne g 0
    · rw [(map_eq_zero T.φ).1 (e.trans (by simp))]; exact L.zero_mem
    have := (map_ne_zero_iff _ h).2 g0Impl
    exact ((a f _).1 ⟨j, p, fMemBot_3 p, g, fMemBot_3 g, p1, g1, this, e ▸ div_mul_cancel₀ _ ((map_ne_zero_iff _ injectiveInProof_4).2 g0Impl),
      div_mul_cancel₀ _ this⟩).1
  exact ⟨ε.comp ((RingHom.id _).codRestrict L this), h, fun f => (a f _).2 ⟨this f, rfl⟩⟩
theorem modelInProof_7 (h : modelInProof_2 m R) (l : R ≤ R') : modelInProof_2 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun w a w' a' q => h.2.2.2.2.2 w a w' a' fun P Q p r => q P Q (matrixInProof_46 p l) (matrixInProof_46 r l)⟩
theorem impMatrix (h : submoduleAddSubmonoid m R Φ) (l : R ≤ R') : submoduleAddSubmonoid m R' Φ := h.imp fun _ q => ⟨matrixInProof_46 q.1 l, q.2⟩
theorem algebraMapAlgebraicNumbersGt (h : modelInProof_2 m b) : FactorialBoundContainsSpecialData b fun j => submoduleAddSubmonoid m (A j b) := mvPolynomialMatrix_4 (c := algebraMap AlgebraicNumbersImpl T.R) (ρ := m.z) h.1 h.2.1
theorem valueNeZero_443 (h : T.ev x u ≠ 0) : T.ι u ≠ 0 := (map_ne_zero_iff _ injectiveInProof_4).2 fun z => h (by rw [z, map_zero])
theorem mulNeZeroIffMapMulNe {a : subalgebraInProof_5 m n} (h : a.subalgebraInProof x) : inlEqPow m x (a.I 0) ≠ 0 ∧ T.ev x (m.J a.I) ≠ 0 := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne h)
theorem aevalNeZero {i : m.κ} (z : T.ι (m.z i) ≠ 0) (h : submoduleAddSubmonoid m (A j b) Φ) (d : T.matrixInProof_16 e Φ) :
    ∃ y, T.φ y * T.ι (m.z i) ^ e = T.ι Φ ∧ MvPolynomialCarrier_3 b (algebraicNumbers_6 T) (ringHomMemRange m i) j y := by
  obtain ⟨P, p, rfl⟩ := h
  obtain ⟨h1, h2⟩ := fIdentity_28 d (fun i => matrixMvPolynomial_26 m (homogeneousComponent_isHomogeneous i P))
    (show _ = ∑ i ∈ Finset.range (P.totalDegree + 1), _ by rw [← map_sum, sum_homogeneousComponent])
  have s : ∀ a, (homogeneousComponent e P).coeff a = 0 ∨ (homogeneousComponent e P).coeff a = P.coeff a := fun a => by
    rw [coeff_homogeneousComponent]; split_ifs <;> simp
  refine ⟨mvPolynomialAlgebraicNumbers_2 m i (homogeneousComponent e P), ?_, _, ⟨(Finset.sup_mono fun a v => mem_support_iff.2 fun w => mem_support_iff.1 v
    ((s a).elim id (·.trans w))).trans p.1, fun a => (s a).elim (· ▸ AckLeAckLtAckRightTheory.subringCard (AckLeAckLtAckRightTheory.oneLeR (p.2 a))) (· ▸ p.2 a)⟩, rfl⟩
  rw [mvPolynomialIdentity_264 m i z (homogeneousComponent_isHomogeneous e P), div_mul_cancel₀ _ (pow_ne_zero _ z)]
  by_cases l : e ∈ Finset.range (P.totalDegree + 1)
  · rw [h1 e l, if_pos rfl]
  · rw [h2 l, homogeneousComponent_eq_zero _ _ (by simpa using l), map_zero]
theorem mvPolynomialIdentity_25 (c : m.κ →₀ ℕ) : m.optionEquivLeftEqZero c = aeval m.z (monomial c (1 : AlgebraicNumbersImpl)) := by rw [aeval_monomial, map_one, one_mul]; rfl
theorem matrixMonomial_2 (h : modelInProof_2 m b) {c} (k : c ∈ m.χ) : matrixInProof_9 b (monomial c (1 : AlgebraicNumbersImpl)) :=
  ⟨(isHomogeneous_monomial _ (m.hDegreeEqE.2 c k)).totalDegree_le.trans h.2.2.1, AckLeAckLtAckRightTheory.subringMonomial_2 ((subringMonoSubringGt h.1).valueNonpos (j := 0) (.inr (.inl rfl))) _⟩
theorem matrixInProof_670 (a : subalgebraInProof_5 m n) (h : a.subalgebraInProof x) : T.matrixInProof_16 (T.k * (T.n + 1) + 1) (m.J a.I) := by
  obtain ⟨I, rfl, t, d, ht⟩ := a
  exact matrixInProof_682 m I t (fun b => (ht b).1) fun z => h (by rw [z, mul_zero, map_zero])
theorem dualNumber_4 (g : submoduleCompletion F) (mvPolynomialMemP : M.CardAlgebraicIndependentCondition F) (mulIdentityCard_2 : AlgebraicIndependentAdjoinCondition_2 F) (existsNeZeroInjective : M.GeneralPositionMatrixCondition F) (s : ModelElimCondition m R) (a : subalgebraInProof_5 m n) (h : a.subalgebraInProof x) (i l) : ∃ r,
    T.matrixInProof_16 (T.k * (T.n + 1) + 1) r ∧ submoduleAddSubmonoid m (F^[8] R) r ∧ T.φ (a.d i (ringHomMemRange m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
  obtain ⟨r, r1, r2, addBound⟩ : ∃ r ∈ T.aevalEqU m.Γ, T.matrixInProof_16 (T.k * (T.n + 1) + 1) r ∧ T.φ (a.d i (ringHomMemRange m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
    obtain ⟨I, rfl, t, d, ht⟩ := a
    exact matrixIdentity_627 m I t d (fun b => (ht b).1) (fun i b => (ht b).2 i) x h i l
  obtain ⟨ξ, ge⟩ := (mvPolynomialMemP T m R s.1).2.1
  obtain ⟨ε, p⟩ := mvPolynomialIdentity_8 ge
  have s' := fun j : ℕ => modelInProof_7 s.1 (J.ackBound_7 g j.zero_le R)
  have st := fun j => (Function.iterate_succ_apply' F j R).ge
  have v : a.subalgebraInProof ξ := (map_ne_zero_iff _ ge).2 fun z => h (by rw [z, map_zero])
  have v0 := (mulNeZeroIffMapMulNe v).1
  have o := le_trans (by decide : 1 ≤ 65536) s.1.1
  have t : K.R.subsemiringMvPolynomial R (inlEqPow m ξ) (ε (ringHomMemRange m (a.I 0) l)) :=
    ⟨Polynomial.C (X (a.I 0)) * Polynomial.X + Polynomial.C (-X l), Polynomial.natDegree_linear_le.trans o,
      fun k => by
        rcases k with _ | _ | k
        · simpa using show matrixInProof_9 R (-X l : MvPolynomial m.κ AlgebraicNumbersImpl) from ⟨by simpa using o, fun a => by
            rw [coeff_neg, coeff_X]; exact (subringMonoSubringGt s.1.1).valueNonpos (j := 0) (by split_ifs <;> simp)⟩
        · simpa using matrixMvPolynomial_2 o (a.I 0)
        · simpa [Polynomial.coeff_X] using matrixMvPolynomial_4 (σ := m.κ) (AckLeAckLtAckRightTheory.subringCard (K := AlgebraicNumbersImpl) o), by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg, add_neg_eq_zero, mul_comm]
        simpa only [RingHom.coe_coe, aeval_X, inlEqPow] using algebraMapInProof_2 (p.2 _) ((congrArg (· * _) (ringHomMemRangeEq m (a.I 0) l)).trans
          (div_mul_cancel₀ _ (valueNeZero_443 v0))), fun z => v0 (by simpa using congrArg (·.coeff 1) z)⟩
  obtain ⟨q, q1Impl, q2Impl, q3Impl, q4Impl⟩ : K.R.subsemiringMvPolynomial (F^[3] R) (inlEqPow m ξ) (ε (a.d i (ringHomMemRange m (a.I 0) l))) := K.R.liftMatrixIff (K.R.impMatrix_2
    (mulIdentityCard_2 T m _ (s' 2) ξ ε p n a i _ v (K.R.impMatrix_2 (K.R.mulIdentityValuationSubring s.1.1 s.1.2.1 t) (SiegelSetBounds.powBoundInProof_22 (i := 0) g R))) (st 2)) ()
  obtain ⟨P, p1, p2⟩ := s.2 a.I
  have c := mvPolynomialGtMatrix (K := AlgebraicNumbersImpl) (s' 3).1 (s' 3).2.1
  have w : aeval (inlEqPow m ξ) P = T.ev ξ (m.J a.I) := by rw [p2, mvPolynomialIdentity_253]; rfl
  have B := s.1.1
  refine ⟨r, r2, impMatrix (((existsNeZeroInjective T m _ (s' 7) r).2 ?_).2.2.1 _ ((ValInvImpTheory.ad B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 s.1.2.2.2.2.1) (ValInvImpTheory.ad B (j := 0) s.1.2.2.2.1 o))
    (ValInvImpTheory.powIdentity_2 o)).trans (SiegelSetBounds.powBoundInProof_22 (i := 0) g R)) r2 r1) (st 7), addBound⟩
  rw [Function.iterate_succ_apply']
  refine (existsNeZeroInjective T m _ (s' 6) r).1 ξ ge (K.R.impMatrix_2 (K.R.mulIdentityValuationSubring (s' 4).1 (s' 4).2.1 ⟨q.scaleRoots P, (q.natDegree_scaleRoots P).trans_le
    (q1Impl.trans (J.ackBound_7 g (by decide) R)), fun k => ?_, ?_, fun z => q4Impl (Polynomial.ext fun k => ?_)⟩) (SiegelSetBounds.powBoundInProof_22 g R))
  · exact matrixInProof_46 (q.coeff_scaleRoots P k ▸ c.mul (c.le (i := 0) (q2Impl k)) (c.pow (j := 0) (matrixInProof_46 p1 (J.ackBound_7 g (a := 0) (by decide) R))
      ((Nat.sub_le _ _).trans q1Impl))) (SiegelSetBounds.powBoundInProof_22 g R)
  · rw [← algebraMapInProof_2 (p.2 _) addBound, mul_comm, ← w]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ q3Impl
  · simpa [w, (mulNeZeroIffMapMulNe v).2] using congrArg (·.coeff k) z
section
variable {B σ : Type} [CommRing B] [Fintype σ] {q : Fin 2 → AlgebraicNumbersImpl}
theorem conv (g : ContainsSpecialLinearImpl R') (n : card (Fin 2 ⊕ σ) ≤ R') (l : A j b ≤ R') (h : ∀ z, IsAlgebraicSubringCondition (A j b) z → AnalyticOnNhdBallMapsToKroneckerData R' q z) {c : AlgebraicNumbersImpl →+* B} {ρ : σ → B}
    {y : B} (p : MvPolynomialCarrier_3 b c ρ j y) : AnalyticOnNhdBallMapsToKroneckerData (A 4 R') (Sum.elim (c ∘ q) ρ) y := by
  obtain ⟨P, p, rfl⟩ := p
  obtain ⟨Q, u, v⟩ := (mvPolynomialMatrix_4 (c := algebraMap ℤ B) (ρ := Sum.elim (c ∘ q) ρ) g n).ev (j := 0) (f := c) (g := ρ)
    ((Fintype.card_le_of_injective _ Sum.inr_injective).trans n) (p.1.trans l) (fun a =>
      let ⟨Q, u, v⟩ := h _ (p.2 a)
      (congrArg (MvPolynomialCarrier_3 R' · (Sum.elim (c ∘ q) ρ) 0 _) (RingHom.ext_int _ _)).mp (submoduleRenameEval (c := algebraMap ℤ AlgebraicNumbersImpl) (ρ := q) c Sum.inl_injective
        (fun _ => rfl) ⟨Q, (AnalyticAtCondition_3.matrixIff_20 g).1 u, v⟩))
    fun t => evalHomX g (Sum.inr t)
  exact ⟨Q, (AnalyticAtCondition_3.matrixIff_20 (ValInvImpTheory.factorialBound g)).2 u, v⟩
omit [Fintype σ] in
theorem existsAevalCompAevalApply {ρ : σ → B} {y : B} {S : Subring B} (s : ∀ i, ρ i ∈ S) (h : AnalyticOnNhdBallMapsToKroneckerData R ρ y) : ∃ v : y ∈ S, AnalyticOnNhdBallMapsToKroneckerData R (fun i => (⟨ρ i, s i⟩ : S)) ⟨y, v⟩ := by
  obtain ⟨P, p, rfl⟩ := h
  have e : aeval ρ P = (aeval (fun i => (⟨ρ i, s i⟩ : S)) P).1 := (comp_aeval_apply (f := fun i => (⟨ρ i, s i⟩ : S)) S.subtype.toIntAlgHom P).symm
  exact ⟨(congrArg (· ∈ S) e).mpr (Subtype.prop _), P, p, Subtype.ext e⟩
end
theorem primrecGtEncode (pt : FamIsAlgClosedCondition) (s : modelInProof_2 m b) (a : continuousOnFinsetSum m n) (a0 : T.ev x a.u ≠ 0) (injectiveIdentity : submoduleAddSubmonoid m (A 7 b) a.u) (l : A 10 b ≤ R') {q : Fin 2 → AlgebraicNumbersImpl}
    (k : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, IsAlgebraicSubringCondition R' (q i)) {ρ : Fin 2 ⊕ Option m.κ → a.A}
    (r1 : ∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbersImpl T.R (q i))) (r2 : ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)))
    (addBound : T.φ (ρ (.inr none)) * T.ι a.u = T.ι (m.z (a.I 0) ^ a.e)) : ElimCardValuationSubringCondition R' fun ξ : _ → ℂ => ∃ y : a.A →+* ℂ, ξ = y ∘ ρ := by
  rintro w _ w' ξ h ⟨y, rfl⟩
  obtain ⟨-, ex, al⟩ := (pt T m n).1 a
  obtain ⟨P, p, injectiveIdentity⟩ := injectiveIdentity
  have v : ∀ x ε, a.RelativeInequalityAt x ε → inlEqPow m x (a.I 0) ≠ 0 ∧ (∀ i, ε (ρ (.inl i)) = q i) ∧ (∀ i, ε (ρ (.inr (some i))) * inlEqPow m x (a.I 0) = inlEqPow m x i) ∧
      ε (ρ (.inr none)) * T.ev x a.u = inlEqPow m x (a.I 0) ^ a.e := fun x ε t =>
    have z := (mulNeZeroIffMapMulNe (IntegralLieConnections.P.subalgebraInProof_110 a t.1)).1
    ⟨z, fun i => by simpa using algebraMapInProof_2 (u := 1) (t.2 _) ((congrArg _ T.ι.map_one).trans ((mul_one _).trans (r1 i))), fun i => algebraMapInProof_2 (t.2 _)
      (by rw [r2, div_mul_cancel₀ _ (valueNeZero_443 z)]), (algebraMapInProof_2 (t.2 _) addBound).trans (map_pow _ _ _)⟩
  have euImpl : ∀ x, T.ev x a.u = aeval (inlEqPow m x) P := fun x => by rw [injectiveIdentity, mvPolynomialIdentity_253]; rfl
  obtain ⟨g, x₀, t⟩ := al (fun z => a0 (by rw [z, map_zero])) y
  obtain ⟨z, v1, v2, v3⟩ := v _ _ t
  have e0 : inlEqPow m ((Units.mk0 _ z)⁻¹ • x₀) = g ∘ (y ∘ ρ) ∘ .inr ∘ some := funext fun i => (m.z1Impl i _ _).trans (by
    rw [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ z, mul_comm]; exact (v2 i).symm)
  have i1Impl := Sum.inr_injective (α := Fin 2) |>.comp (Option.some_injective m.κ)
  obtain ⟨x₁, e1⟩ := s.2.2.2.2.2 _ _ _ _ (eqvIntermediateField h g i1Impl ((ValInvImpTheory.powIdentity_2 le_rfl).trans l)) ⟨_, e0⟩
  have h' := eqvIntermediateField h g Function.injective_id le_rfl
  have c := mvPolynomialGtMatrix (K := AlgebraicNumbersImpl) s.1 k
  have o : 1 ≤ A 7 b := ValInvImpTheory.coeffEqSupport s.1 (by decide)
  have u0 : inlEqPow m x₁ (a.I 0) = 1 := (congrFun e1 _).trans (AckLeAckLtAckRightTheory.cIdentity_34 h' (subringMono ((subringMonoSubringGt s.1).valueNonpos (.inr (.inl rfl))) l)
    (mul_right_cancel₀ z ((v2 _).trans (one_mul _).symm)))
  have u1 : g (ξ (.inr none)) * T.ev x₁ a.u = 1 := by
    have := aevalEqZero_92 h' (matrixInProof_46 (c.intermediateFieldGt (c.mul (matrixMvPolynomial_2 o (.inr none)) (submoduleRename i1Impl p)) (c.valueNonpos (.inr (.inl rfl)))) l) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
      refine (congrArg _ ((congrArg (aeval · P) e0.symm).trans ((euImpl _).symm.trans (a.hu.1 _ _)))).trans ((mul_left_comm _ _ _).trans
        ((congrArg _ v3).trans ?_))
      rw [← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ z, one_pow])
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at this
    rwa [euImpl, e1]
  obtain ⟨ε, t⟩ := ex x₁ (right_ne_zero_of_mul_eq_one u1)
  obtain ⟨-, w1Impl, w2Impl, submoduleExpSym⟩ := v _ _ t
  refine ⟨g.symm.toRingHom.comp ε, funext fun i => g.eq_symm_apply.2 ?_⟩
  rcases i with i | _ | i
  · exact (AckLeAckLtAckRightTheory.cIdentity_34 h' (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (algebraMap AlgebraicNumbersImpl ℂ) (sq i)) (v1 i)).trans (w1Impl i).symm
  · exact mul_right_cancel₀ t.1 (u1.trans (submoduleExpSym.trans (by rw [u0, one_pow])).symm)
  · exact (congrFun e1 i).symm.trans ((w2Impl i).symm.trans (by rw [u0, mul_one]))
theorem ring (pt : FamIsAlgClosedCondition) (s : ModelElimCondition m b) (a : subalgebraInProof_5 m n) (h : a.subalgebraInProof x) {c} (k : c ∈ m.χ) (cardBound_4 : T.ev x (m.optionEquivLeftEqZero c) ≠ 0) (impMulDivCan : T.ev x u ≠ 0) {E : ℕ}
    (isUnitDet : T.matrixInProof_16 (E * (T.k * (T.n + 1) + 2)) u) (E1Impl : E ≤ A 1 b) (injectiveIdentity : submoduleAddSubmonoid m (A 6 b) u) (l : A 30 b ≤ R') {q : Fin 2 → AlgebraicNumbersImpl}
    (cd : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, IsAlgebraicSubringCondition R' (q i)) (comapIffValuation : ∀ z, IsAlgebraicSubringCondition (A 30 b) z → AnalyticOnNhdBallMapsToKroneckerData R' q z)
    (du : ∀ i l, ∃ r, T.matrixInProof_16 (T.k * (T.n + 1) + 1) r ∧ submoduleAddSubmonoid m b r ∧ T.φ (a.d i (ringHomMemRange m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r) :
    ∃ (a' : continuousOnFinsetSum m n) (ρ : Fin 2 ⊕ Option m.κ → a'.A) (υ : Option m.κ → T.F), a'.tosubalgebraInProof_5 = a ∧ T.ev x a'.u ≠ 0 ∧ submoduleAddSubmonoid m (A 7 b) a'.u ∧
      ↑a'.cs = Set.range q ∧ MatrixRootCondition (A 4 R') ρ ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbersImpl T.R (q i))) ∧
      (∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ∧ ∀ S, S = MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ →
      (∀ f, S 30 f → ∃ v : f ∈ a'.A, AnalyticOnNhdBallMapsToKroneckerData (A 4 R') ρ ⟨f, v⟩) ∧ (∀ i, S 0 (a.t i) ∧ (∀ t, S 12 (a.d i (ρ t))) ∧ ∀ j f, 12 ≤ j → S j f → S (j + 3) (a.d i f)) ∧
      (∀ f, subringMvPolynomial_3 b m a (submoduleAddSubmonoid m b) f → S 9 f) ∧ ∀ f, T.φ f * T.ι u = T.ι (m.z (a.I 0) * m.J a.I) ^ E → S 3 f := by
  have B := s.1.1
  have B' : ContainsSpecialLinearImpl R' := (ValInvImpTheory.factorialBound B).trans l
  have z0 : T.ι (m.z (a.I 0)) ≠ 0 := valueNeZero_443 (mulNeZeroIffMapMulNe h).1
  have r := algebraMapAlgebraicNumbersGt s.1
  have minpolyIdentity : T.matrixInProof_16 m.e (m.optionEquivLeftEqZero c) := mvPolynomialIdentity_25 c ▸ matrixMvPolynomial_26 m (isHomogeneous_monomial _ (m.hDegreeEqE.2 c k))
  have smImpl : submoduleAddSubmonoid m (A 0 b) (m.optionEquivLeftEqZero c) := ⟨_, matrixMonomial_2 s.1 k, mvPolynomialIdentity_25 c⟩
  have sU : submoduleAddSubmonoid m (A 7 b) (m.z (a.I 0) * m.J a.I * m.optionEquivLeftEqZero c * u) :=
    r.mul (r.le (r.mul (r.mul (j := 0) (evalHomX (c := algebraMap AlgebraicNumbersImpl T.R) B (a.I 0)) (s.2 a.I)) (r.le smImpl))) injectiveIdentity
  have U0Impl : T.ev x (m.z (a.I 0) * m.J a.I * m.optionEquivLeftEqZero c * u) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h cardBound_4) impMulDivCan
  obtain ⟨J, LamAlgebraicNumbersCondition, NumberFieldIsCMCondition⟩ := aevalNeZero (j := 0) z0 (s.2 a.I) (matrixInProof_670 a h)
  obtain ⟨y, y1Impl, y2⟩ := aevalNeZero z0 smImpl minpolyIdentity
  obtain ⟨w, w1Impl, w2Impl⟩ := aevalNeZero z0 injectiveIdentity isUnitDet
  have U1Impl : T.φ (J * y * w) * T.ι (m.z (a.I 0)) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2)) =
      T.ι (m.z (a.I 0) * m.J a.I * m.optionEquivLeftEqZero c * u) := by simp only [map_mul, ← LamAlgebraicNumbersCondition, ← y1Impl, ← w1Impl]; ring
  have U2Impl : J * y * w ≠ 0 := fun z => valueNeZero_443 U0Impl (by rw [← U1Impl, z, map_zero, zero_mul])
  obtain ⟨v, submonoidInProof_8⟩ : ∃ v, v * (J * y * w) = 1 := ⟨_, inv_mul_cancel₀ U2Impl⟩
  have NumberFieldWeierstrassCurveCondition_18 : T.φ v * T.ι (m.z (a.I 0) * m.J a.I * m.optionEquivLeftEqZero c * u) =
      T.ι (m.z (a.I 0) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2))) := by
    rw [← U1Impl, ← mul_assoc, ← map_mul, submonoidInProof_8, map_one, one_mul, map_pow]
  let υ : Option m.κ → T.F := fun t => t.elim v (ringHomMemRange m (a.I 0))
  have n1 := (Fintype.card_le_of_injective _ Sum.inr_injective).trans cd
  have g := mvPolynomialMatrix_4 (c := algebraicNumbers_6 T) (ρ := υ) B n1
  have g0Impl := mvPolynomialMatrix_4 (c := algebraicNumbers_6 T) (ρ := ringHomMemRange m (a.I 0)) B s.1.2.1
  have up : ∀ j f, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) (ringHomMemRange m (a.I 0)) j f → MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ j f := fun j f =>
    submoduleRenameEval (.id _) (Option.some_injective _) fun _ => rfl
  have mvPolynomialInProof_9 : MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 0 v := evalHomX B none
  have hInsertEqImage := g.mul (g.le (g.mul mvPolynomialInProof_9 (up _ _ y2))) (up _ _ w2Impl)
  have pMemIdeal : ∀ {f y' : T.F} {e}, T.φ f * T.φ J ^ e = T.φ y' → f = y' * (v * y * w) ^ e := fun {f y' e} t => by
    rw [← T.φ.injective ((map_mul _ _ _).trans ((congrArg _ (map_pow _ _ _)).trans t)), mul_assoc, ← mul_pow,
      show J * (v * y * w) = 1 by rw [← submonoidInProof_8]; ring, one_pow, mul_one]
  have supportEqUpdate := fun i => valueEqZero_762 (algebraicNumbers_6 T) (a.d i)
  have d1 : ∀ i t, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 8 (a.d i (ringHomMemRange m (a.I 0) t)) := fun i t => by
    obtain ⟨p, p1, p2, p3Impl⟩ := du i t
    obtain ⟨y', primrecGtPair, primrecGt⟩ := aevalNeZero (j := 0) z0 p2 p1
    rw [pMemIdeal (f := a.d i (ringHomMemRange m (a.I 0) t)) (y' := y') (e := 1) (mul_right_cancel₀ (pow_ne_zero _ z0) (by rw [pow_one, mul_assoc, LamAlgebraicNumbersCondition, p3Impl, primrecGtPair])), pow_one]
    exact g.mul (g.le (up _ _ primrecGt)) hInsertEqImage
  have d2 : ∀ i t, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 12 (a.d i (υ t)) := by
    rintro i (_ | t)
    · rw [show a.d i (υ none) = -1 * (v * v) * a.d i (J * y * w) from (a.d i).leibniz_of_mul_eq_one submonoidInProof_8 |>.trans (by
        rw [smul_eq_mul]; ring)]
      exact g.mul (g.le (g.mul (g.valueNonpos (.inr (.inr rfl))) (g.mul mvPolynomialInProof_9 mvPolynomialInProof_9))) (inlIdentityMatrixPderiv B s.1.2.1 g up _ (supportEqUpdate i) (d1 i)
        (g0Impl.le (g0Impl.mul (g0Impl.le (g0Impl.mul NumberFieldIsCMCondition y2)) w2Impl)))
    · exact g.le (d1 i t)
  have d3 : ∀ i t, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 12 (a.d i (Sum.elim (algebraicNumbers_6 T ∘ q) υ t)) := fun i => Sum.rec (fun t => g.valueNonpos (.inl (supportEqUpdate i _))) (d2 i)
  have hContDiffOnEqBy := cd.trans ((ValInvImpTheory.powIdentity_2 le_rfl).trans l)
  have el := fun f (p : MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 30 f) => existsAevalCompAevalApply (fun i => Subring.subset_closure (Set.mem_range_self i)) (conv B' hContDiffOnEqBy l comapIffValuation p)
  have cs : ((Finset.univ.image q : Finset AlgebraicNumbersImpl) : Set AlgebraicNumbersImpl) = Set.range q := by simp
  have cl : ∀ p, submoduleAddSubmonoid m (A 30 b) p → p ∈ Subring.closure (algebraMap AlgebraicNumbersImpl T.R '' (Finset.univ.image q : Finset AlgebraicNumbersImpl) ∪ Set.range m.z) := fun p t =>
    (existsAevalCompAevalApply (Sum.rec (fun i => Subring.subset_closure (.inl ⟨_, cs.ge ⟨i, rfl⟩, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩))
      (conv (c := algebraMap AlgebraicNumbersImpl T.R) (ρ := m.z) B' (le_trans (by simp) hContDiffOnEqBy) l comapIffValuation t)).1
  let a' : continuousOnFinsetSum m n := ⟨a, _, _, Finset.univ.image q, .closure (Set.range (Sum.elim (algebraicNumbers_6 T ∘ q) υ)),
    ⟨matrixInProof_449 (matrixInProof_449 (matrixInProof_449 (m.z1Impl _) (matrixInProof_670 a h)) minpolyIdentity) isUnitDet, c, k, u, rfl, Set.pair_subset (cl _ (r.le injectiveIdentity))
      (cl _ (r.le (i := 0) (s.2 _)))⟩, by
      rw [RingHom.map_closure, cs, ← Set.range_comp, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range, Option.range_eq, Set.union_insert]
      exact congrArg _ (congrArg₂ _ ((eq_div_iff (valueNeZero_443 U0Impl)).2 (NumberFieldWeierstrassCurveCondition_18.trans (map_pow _ _ _))) (congrArg₂ _
        (congrArg _ (funext fun i => algebraicNumbersEqAlgebraMap_3 _)) (congrArg _ (funext (ringHomMemRangeEq m _))))), fun i f p => by
      induction p using Subring.closure_induction with
      | mem f p => obtain ⟨t, rfl⟩ := p; exact (el _ (g.le (d3 i t))).1
      | zero => simp
      | one => simp
      | add f f' _ _ p p' => rw [map_add]; exact add_mem p p'
      | neg f _ p => rw [map_neg]; exact neg_mem p
      | mul f f' t t' p p' => rw [Derivation.leibniz]; exact add_mem (mul_mem t p') (mul_mem t' p)⟩
  refine ⟨a', fun i => ⟨_, Subring.subset_closure ⟨i, rfl⟩⟩, υ, rfl, U0Impl, sU, cs, ⟨ValInvImpTheory.powIdentity_2 hContDiffOnEqBy, eq_top_iff.2 fun f _ =>
    (Subring.mem_map.1 (?_ : f.1 ∈ Subring.map a'.A.subtype _)).elim fun z t => (congrArg (· ∈ _) (Subtype.ext t.2)).mp t.1,
    primrecGtEncode pt s.1 a' U0Impl sU (ValInvImpTheory.powIdentity_2 ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans l)) cd (fun i => subringMono (sq i) (ValInvImpTheory.powIdentity_2 le_rfl))
      (fun _ => algebraicNumbersEqAlgebraMap_3 _) (ringHomMemRangeEq m _) NumberFieldWeierstrassCurveCondition_18⟩, fun _ => algebraicNumbersEqAlgebraMap_3 _, ringHomMemRangeEq m _, ?_⟩
  · rw [RingHom.map_closure, ← Set.range_comp]; exact f.2
  rintro _ rfl
  refine ⟨el, fun i => ⟨T.φ.injective ((a.ht i).1.trans (ringHomMemRangeEq m _ _).symm) ▸ evalHomX B (some _), d3 i, fun j f t =>
    inlIdentityMatrixPderiv B n1 g (fun _ _ => id) _ (supportEqUpdate i) fun p => g.le (d2 i p)⟩, fun f ⟨e, e1, p, _, p2, p1, p3Impl⟩ => ?_, fun f t => ?_⟩
  · obtain ⟨y', primrecGtPair, primrecGt⟩ := aevalNeZero (j := 0) z0 p2 p1
    rw [pMemIdeal (f := f) (y' := y') (e := e) (mul_right_cancel₀ (pow_ne_zero _ z0) (Eq.trans (by rw [← p3Impl, map_mul, ← LamAlgebraicNumbersCondition]; ring) primrecGtPair.symm))]
    exact g.mul (g.le (up _ _ primrecGt)) (g.pow hInsertEqImage (ValInvImpTheory.powIdentity_2 e1))
  · have : f * w = J ^ E := T.φ.injective (mul_right_cancel₀ (pow_ne_zero (E * (T.k * (T.n + 1) + 2)) z0) (by
      rw [map_mul, mul_assoc, w1Impl, t, map_mul, ← LamAlgebraicNumbersCondition, map_pow]; ring))
    rw [show f = J ^ E * (v * J * y) by linear_combination -f * submonoidInProof_8 + v * J * y * this]
    exact g.mul (g.pow (g.le (up _ _ NumberFieldIsCMCondition)) E1Impl) (g.mul (g.mul mvPolynomialInProof_9 (up _ _ NumberFieldIsCMCondition)) (g.le (up _ _ y2)))

end PureShimuraBounds.C.ImpHidingTheory
