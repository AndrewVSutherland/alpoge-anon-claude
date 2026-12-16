import P.SiegelThetaBounds.WronskianDivisibility.ValuationSubmonoidConditionMap
import P.InvariantKernelsAndNorms.FundamentalDomains.EvalIdentity
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix PureShimura.L PureShimura.LT.A Polynomial IntermediateField PureShimuraBounds.W
variable {D : Dt}
theorem _root_.PureShimuraBounds.W.existsTriAevalIff (h : MatrixLieCondition_3 D) : ∃ Z, SpanBoundArithmeticActionCondition D (K := ℂ) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, subIsSymm, r2⟩ := h
  have t := triImpl P
  have isSymmInProof_35 : ∀ i j, A i j = A j i := fun i j => congrFun₂ subIsSymm j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, finsuppStrictBound, p⟩ := P.aevalIff_3.1.pos
    refine absurd ((P.aevalIff_3.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, isSymmInProof_35 j i] at this
    have : A i j ≤ -2 := by have := P.aevalIff_3.1.neg i j d; have := n i j d; omega
    nlinarith [finsuppStrictBound i, finsuppStrictBound j]
  obtain ⟨θ, hEMembership_2, -, hStarIdentity, pl, T, T1, T2Impl⟩ := mvPolynomialIffValuation cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MatrixMvPolynomialCondition D.n ℂ →+ MatrixMvPolynomialCondition D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ submoduleInProof_24 D.L P.e P.f, ∀ y ∈ submoduleInProof_24 D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.mvPolynomialNeAeval F (fun p => n (T2Impl _ m _ m' (p θ hEMembership_2 hStarIdentity)).symm) a b, mulVecDotProductEq_2]
  have pderivGt := massOnePoint t d a (isSymmInProof_35 j i ▸ a)
  generalize hZImpl : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at pderivGt
  have mZ : ∀ p q, Z p q ∈ submoduleInProof_24 D.L P.e P.f ∧ subalgebraInProof E (Z p q) := hZImpl ▸ finCasesPrime (fun x => x ∈ submoduleInProof_24 D.L P.e P.f ∧ subalgebraInProof E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨submoduleMembership_5 i, t.toSubmoduleInProof_2 i⟩ ⟨submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_5 j), (t.toSubmoduleInProof_2 i).colIdentity (t.toSubmoduleInProof_2 j)⟩ ⟨submoduleMembership_9 i, t.memSupportIffCoeffSum i⟩ ⟨submoduleMembership_5 j, t.toSubmoduleInProof_2 j⟩
    ⟨submoduleMembership_11 (submoduleMembership_9 j) (submoduleMembership_9 i), (t.memSupportIffCoeffSum j).colIdentity (t.memSupportIffCoeffSum i)⟩ ⟨submoduleMembership_9 j, t.memSupportIffCoeffSum j⟩
  suffices H : SpanBoundArithmeticActionCondition D fun p q => Φ (Z p q) from ⟨_, H⟩
  refine ⟨pderivGt.map Φ (P := (· ∈ submoduleInProof_24 D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨submoduleMembership_11 a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst hZImpl; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [evalEqCoeff_2]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine aevalIffConMem t P.aevalIff_3.1 isSymmInProof_35 (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, mulVecDotProductEq_2]; exact id' _ m _
    · rw [← t.evalIdentity_22, Submodule.mem_comap, ← one σ m _ (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)) _ (submoduleMembership_5 i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (toCMemIntegralBound.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).starIdentity cm
  · rw [(t.toSubmoduleInProof_2 k).congr h]; exact (al σ m k).1
  · rw [(t.toSubmoduleInProof_2 k).conj h, (t.toSubmoduleInProof_2 k).equivPerm cm, t.starIdentity_2]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2
theorem _root_.PureShimuraBounds.W.toLinMapEqZeroIff {Z} : SpanBoundArithmeticActionCondition D (K := ℂ) Z ↔ ValuationSubmonoidCondition (ad D.L ℂ · *ᵥ ·) Z ∧ ∀ M : FlipCondition D.n ℂ, M *ᵥ Z 0 1 = 0 →
    (∀ b w, M *ᵥ w = 0 → M *ᵥ ad D.L ℂ b *ᵥ w = 0) → M = 0 :=
  ⟨fun h => ⟨h.1, fun M a b => toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 (h.2 _ a b))⟩, fun h => ⟨h.1, fun W a b =>
    let ⟨M, e⟩ := existsMatrix_28 W
    eq_top_iff.2 fun x _ => (e x).1 (by rw [h.2 M ((e _).2 a) fun c w m => (e _).2 (b c w ((e w).1 m)), zero_mulVec])⟩⟩
end PureShimura.InvariantKernel.M
namespace PureShimuraBounds.W
open PureShimura PureShimura.InvariantKernel.M K Polynomial IntermediateField
variable {D : Dt} {R : ℕ}
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
theorem mulIdentityCastGt (coeffEqSign : SubringAddSubmonoidCondition) (b : ContainsSpecialLinearImpl R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R) :
    ElimCardValuationSubringCondition (A 40 R) fun p : Unit × (Fin 3 → Fin 3 → Fin D.n → ℂ) => SpanBoundArithmeticActionCondition D p.2 := by
  have := coeffEqSign.sAImpl b
  have : mulIdentity (sAImpl b) D.n 0 := ⟨l⟩
  have : ∀ i, CsImpl ℂ (sAImpl b) ((D.L.c i).map (Int.cast : ℤ → ℂ)) 1 := fun i => ⟨fun y => (CsImpl.int (E := ℂ) (c := D.L.c i y.1 y.2.1)
    (h := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hc _ _ _))⟩) (i := 0)).al y.2.2⟩
  simp only [toLinMapEqZeroIff, InvariantKernel.M.ValuationSubmonoidCondition, ad]
  exact aMembership_2 (sAImpl b) 40
theorem evalIdentityBound_5 (R : ℕ) : evalIdentity ((R + 1) ^ R * 2 ^ R) ≤ A 30 R := by
  simp only [evalIdentity, toAffinePoint_6]
  exact N.xLePow_2 _
theorem existsPrime (coeffEqSign : SubringAddSubmonoidCondition) (wi : ContainsSpecialLinearElimCard) (rtImpl : SubringContainsSpecialLinear_6) (fl : ContainsSpecialLinearNcardCondition) (li : IsIntegralFactorialCondition) (b : ContainsSpecialLinearImpl R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R)
    (h : InvariantKernel.MatrixLieCondition_3 D) : ∃ r ≤ A 74 R, ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, SpanBoundArithmeticActionCondition D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  obtain ⟨Z, h⟩ := existsTriAevalIff h
  have : mulIdentity (sAImpl b) D.n 0 := ⟨l⟩
  have c : contDiffAtEqFderiv ℂ (Fin 3 → Fin 3 → Fin D.n → ℂ) ≤ A 40 R := subgroupEquivEval (sAImpl b) _ 40
  have c0 : ∀ x, contDiffAtEqFderiv ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  have b1Impl : ContainsSpecialLinearImpl (A 40 R) := b.trans (P.rBound_3 _ _)
  obtain ⟨Z, h, u⟩ := (wi _ _ _ b1Impl (c0 _) c _ (mulIdentityCastGt coeffEqSign b l hc) () () Z h).1
  replace u := rtImpl.1 _ _ _ (b1Impl.trans (P.rBound_3 2 _)) (c0 _) (c.trans (P.rBound_3 2 _)) () Z nofun u
  have b2Impl : ContainsSpecialLinearImpl (A 1 (A 2 (A 40 R))) := (b1Impl.trans (P.rBound_3 _ _)).trans (P.rBound_3 _ _)
  have e : A 74 R = A 30 (A 1 (A 1 (A 2 (A 40 R)))) := by simp only [A, ← Function.iterate_add_apply]
  rw [e]
  generalize A 1 (A 2 (A 40 R)) = R' at u b2Impl
  obtain ⟨-, -, ζ, ⟨Q, q0, q1Impl, q2Impl, q3Impl⟩, i, e, -⟩ := fl R' (.range (LstSubgroupCondition.e (K := ℂ) Z)) b2Impl (Set.forall_mem_range.2 u)
  have d := minpoly.isIntegrallyClosed_dvd i q3Impl
  obtain ⟨r, _, r1, r2, ⟨φ⟩⟩ := supIdentity i ((natDegree_le_of_dvd d q0).trans q1Impl) fun z m =>
    (li _ z ⟨Q, q0, q1Impl, q2Impl, aeval_eq_zero_of_dvd_aeval_eq_zero d m⟩).1
  replace r1 := (P.rBound_3 1 _).trans_lt r1
  refine ⟨r, r2.trans (evalIdentityBound_5 _), ‹_›, (P.starIdentity b2Impl).trans r1.le, _, (SpanBoundArithmeticActionCondition.transitionMapImpl (K := ℚ⟮ζ⟯) (K' := ℂ) (Z := fun p q k =>
    ⟨Z p q k, e.ge (subset_adjoin _ _ ⟨(p, q, k, ()), rfl⟩)⟩) h).up φ, fun p q => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => natAbsIsNonarchimedean ?_ r1⟩
  rw [Function.comp_apply, ← map_natCast φ, ← map_mul]
  exact (isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap _ ℂ _) by
    rw [map_mul, map_natCast]; exact (li _ _ (u (p, q, k, ()))).2.2.2.2.1)).map φ.toIntAlgHom
end PureShimuraBounds.W
