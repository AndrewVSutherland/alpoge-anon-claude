import P.SpecialClosureComplexity.AuxiliaryModularForms.EvalRenameAlgebraicClosure
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.subringInProof
open Matrix MvPolynomial Filter Topology PureShimura.Dt PureShimura.H PureShimura.L PureShimura.AdelicGaloisAction
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval AlgebraicNumbersImpl)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition)
variable {M : ℕ} {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (c₁ : Fin (C.r 3)) (T : Finset (Fin (C.r 3))) (c₀ : Fin (C.r M))

theorem valuationEqOne_45 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) : O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm
    (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O c))))
theorem finrankIdentityBound (O : ValuationSubring ℂ) {κ : Type} [Finite κ] {u : κ → ℂ} (h : u ≠ 0) : ∃ a, u a ≠ 0 ∧ ∀ i, u i / u a ∈ O := by
  obtain ⟨b, b0Impl⟩ := Function.ne_iff.1 h
  haveI : Nonempty κ := ⟨b⟩
  obtain ⟨a, e⟩ := Finite.exists_max fun i => O.valuation (u i)
  have p := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 b0Impl)).trans_le (e b)
  exact ⟨a, O.valuation.ne_zero_iff.1 p.ne', fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact (div_le_one₀ p).2 (e i))⟩

def EEImpl : Set (Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ) := {e | ∃ x ∈ D.X, ∃ γ : Fin 2 → memPts D.n,
  γ 1 * (γ 0)⁻¹ ∉ D.subMembership M ∧ C.θ 3 x c₁ ≠ 0 ∧ (fun i => e (.inl (some i))) = totalDegreeEqAeval (C.θ 3) c₁ x ∧
  e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, γ s ∈ D.subMembership 3 ∧ C.θ M (arithmeticAction (γ s) x) c₀ ≠ 0 ∧
    (fun i => e (.inr (s, i))) = totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction (γ s) x)}
variable {C c₁ T c₀} (M0 : 0 < M) (M3Impl : 3 ∣ M)
include M0 M3Impl
theorem inrNeZero {e} (h : e ∈ EEImpl C c₁ T c₀) : ∃ b, e (.inr (1, b)) - e (.inr (0, b)) ≠ 0 := by
  obtain ⟨x, m, γ, n, -, -, -, a⟩ := h
  by_contra! k
  obtain ⟨β, b, e⟩ := ((C.base M M0 M3Impl).1.sep _ (addSubgroupMembership (a 0).1 m) _ (addSubgroupMembership (a 1).1 m)).1 (lamInProof_9 (a 0).2.1 (a 1).2.1 fun b =>
    (congrFun (a 1).2.2 b).symm.trans ((sub_eq_zero.1 (k b)).trans (congrFun (a 0).2.2 b)))
  have := congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent canonicalHeights dvd_rfl m ⟨(γ 1)⁻¹ * (β * γ 0), mul_mem (inv_mem (a 1).1)
    (mul_mem (subMembershipLePow M3Impl b) (a 0).1)⟩ (by rw [AutomorphicForms.P.arithmeticActionIdentity, AutomorphicForms.P.arithmeticActionIdentity, ← e, arithmeticActionIdentity_2]))
  rw [inv_mul_eq_one.1 this, mul_inv_cancel_right] at n
  exact n b
theorem threePosDvdRflMem (σ : ℂ ≃+* ℂ) (h : ∀ a ∈ AlgebraicNumbersImpl, σ a = a) : ∀ e ∈ EEImpl C c₁ T c₀, (fun j => σ (e j)) ∈ EEImpl C c₁ T c₀ := by
  rintro e ⟨x, m, γ, n, n1, e1, e2, a⟩
  have ex := C.ex M σ M0 M3Impl (h _ (algebraicNumbersMembership C M0 M3Impl))
  obtain ⟨x', u, k1Impl, k2Impl⟩ := ex.1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl (h _ (algebraicNumbersMembership C three_pos dvd_rfl))).2 _ _ _ k1Impl (C.wf _ _ _ _ k1Impl).2.2.1
  have k : ∀ s, ∃ β ∈ D.subMembership 3, expSym M (γ s).1 β.1 ∧ SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ M) σ (arithmeticAction (γ s) x) (arithmeticAction β x') := fun s => by
    obtain ⟨z, v, l1, l2Impl⟩ := ex.1 _ (addSubgroupMembership (a s).1 m)
    obtain ⟨β, b, rfl, l⟩ := (linExpSym C).valuationStrictBound k1Impl (a s).1 l1
    have := expSym_2 (isSymmInProof (expSym_5 l2Impl expSym_3)) (expSym_2 (l M M0) (expSym_5 expSym_3 k2Impl))
    rw [one_mul, mul_one] at this
    exact ⟨β, b, this, ex.2 _ _ _ l1 l2Impl⟩
  choose β b1Impl b2Impl b3Impl using k
  exact ⟨x', j.2.1, β, fun w => n ((subMembershipIff (a 1).1 (a 0).1).2 (expSym_2 (b2Impl 1) (expSym_2 ((subMembershipIff (b1Impl 1) (b1Impl 0)).1 w)
    (isSymmInProof (b2Impl 0))))), (vEqZero_3 j _).2 n1, _root_.funext fun i => (congrArg σ (congrFun e1 i)).trans (mapDivSubMembershipEq j _ i),
    by rw [← map_prod σ, ← map_mul, e2, map_one], fun s => ⟨b1Impl s, (vEqZero_3 (b3Impl s) _).2 (a s).2.1,
      _root_.funext fun i => (congrArg σ (congrFun (a s).2.2 i)).trans (mapDivSubMembershipEq (b3Impl s) _ i)⟩⟩
theorem isClosedInProof_21 (c : MatrixIsOpenConvexIsConnectedData D) (hT : T ∈ C.𝒯 3) : IsClosed (EEImpl C c₁ T c₀) := by
  refine isClosed_iff_ultrafilter.2 fun z 𝒰 le hE => ?_
  obtain ⟨p, hp⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun (e : Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ)
    (p : MatrixMvPolynomialCondition D.n ℝ × (Fin 2 → memPts D.n)) => p.1 ∈ D.X ∧
    p.2 1 * (p.2 0)⁻¹ ∉ D.subMembership M ∧ C.θ 3 p.1 c₁ ≠ 0 ∧ (fun i => e (Sum.inl (some i))) = totalDegreeEqAeval (C.θ 3) c₁ p.1 ∧
    e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, p.2 s ∈ D.subMembership 3 ∧ C.θ M (arithmeticAction (p.2 s) p.1) c₀ ≠ 0 ∧
      (fun i => e (.inr (s, i))) = totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction (p.2 s) p.1))
    (Eventually.mono (f := 𝒰.toFilter) (p := fun e => e ∈ EEImpl C c₁ T c₀) hE fun e he => by
      obtain ⟨x, m, γ, a⟩ := he
      exact ⟨(x, γ), m, a⟩)
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((t _).mul (tendsto_finset_prod T fun i _ => t _)) tendsto_const_nhds (hp.mono fun _ a => a.2.2.2.2.1)
  obtain ⟨g, y, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := memPtsDistinct c (b3Impl C) three_pos 𝒰 (z := fun e => (p e).1) (hp.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl (some i))).congr' (hp.mono fun _ a => a.2.2.2.1)) hT (right_ne_zero_of_mul_eq_one e2)
  choose β b1Impl b2Impl using fun s => idealInclusion M0 𝒰 (g := fun e => (p e).2 s * (g e)⁻¹)
    ((hp.and y2).mono fun _ a => mul_mem (a.1.2.2.2.2.2 s).1 (inv_mem a.2))
  refine ⟨y, y1Impl, β, fun w => ?_, maxInProof, ofRealInv.symm, e2, fun s => ⟨b1Impl s, (mulDistinct_3 c (C.base M M0 M3Impl).1 (addSubgroupMembership (b1Impl s) y1Impl)
    (tendstoGtArithmeticAction (b1Impl s) hRLeY) (x := fun e => arithmeticAction ((p e).2 s) (p e).1) ((hp.and (b2Impl s)).mono fun e a => ⟨(a.1.2.2.2.2.2 s).2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr (s, i))).congr' (hp.mono fun _ a => (a.2.2.2.2.2 s).2.2))).imp_right Eq.symm⟩⟩
  · obtain ⟨e, a, a0, a1⟩ := (hp.and ((b2Impl 0).and (b2Impl 1))).exists
    refine a.2.1 ?_
    convert mul_mem (mul_mem (inv_mem a1) w) a0 using 1
    group
  · have := arithmeticActionInProof_2 (C.base M M0 M3Impl).1 a.2 (addSubgroupMembership (a.1.2.2.2.2.2 s).1 a.1.1)
    rwa [← AutomorphicForms.P.arithmeticActionIdentity, show β s * ((p e).2 s * (g e)⁻¹)⁻¹ * (p e).2 s = β s * g e by group, AutomorphicForms.P.arithmeticActionIdentity] at this
theorem zMembership_30 (cn : BasisAevalIdentityCondition) (c : MatrixIsOpenConvexIsConnectedData D) : ∀ e ∈ EEImpl C c₁ T c₀, ∃ h, eval e h ≠ 0 ∧
    ∀ z, ZcImpl (EEImpl C c₁ T c₀) z → eval z h ≠ 0 → z ∈ EEImpl C c₁ T c₀ := fun e he => by
  have B := (C.base M M0 M3Impl).1
  obtain ⟨b, hb⟩ := inrNeZero M0 M3Impl he
  obtain ⟨x, m, γ, -, -, -, -, a⟩ := he
  choose S s1 s2 using fun s => B.model.aevalIdentity_3 _ (addSubgroupMembership (a s).1 m)
  refine ⟨(∏ s, ∏ i ∈ S s, MvPolynomial.X (.inr (s, i))) * (MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))),
    ?_, fun z hz h => ?_⟩
  · simp only [map_mul, map_prod, map_sub, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i w =>
      (congrFun (a s).2.2 i).trans_ne (div_ne_zero (Finset.prod_ne_zero_iff.1 (s2 s) i w) (a s).2.1)) hb
  simp only [map_mul, map_prod, map_sub, eval_X] at h
  have o : z (.inl (some c₁)) = 1 := by
    simpa only [eval_X, map_one] using hz.eq (MvPolynomial.X (.inl (some c₁))) 1 fun e ⟨x, _, _, _, n, w, _⟩ => by
      rw [eval_X, map_one]; exact (congrFun w c₁).trans (div_self n)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := by
    simpa only [map_mul, map_prod, eval_X, map_one] using hz.eq (MvPolynomial.X (.inl none) *
      ∏ i ∈ T, MvPolynomial.X (.inl (some i))) 1 fun e ⟨x, _, _, _, _, _, w, _⟩ => by
        simpa only [map_mul, map_prod, eval_X, map_one] using w
  have k : ∀ s, ∃ y ∈ D.X, C.θ M y c₀ ≠ 0 ∧ (fun i => z (.inr (s, i))) = totalDegreeEqAeval (C.θ M) c₀ y ∧
      (fun i => z (.inl (some i))) = totalDegreeEqAeval (C.θ 3) c₁ y := fun s => by
    obtain ⟨y, y1Impl, y2, hRLeY⟩ := existsEvalXMapOne B (hz.map (fun i => .inr (s, i)) fun e ⟨x, m, γ, _, _, _, _, a⟩ =>
      ⟨_, addSubgroupMembership (a s).1 m, (a s).2⟩) ⟨_, s1 s, Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) s (Finset.mem_univ _)⟩
    exact ⟨y, y1Impl, y2, hRLeY, (inrIdentity_16 cn c subsemiringDep_6 (fun γ g => ⟨γ, subMembershipLePow M3Impl g, (one_mul _).trans (mul_one _).symm⟩) C M0 M3Impl
      (hz.map (Sum.elim (fun i => .inr (s, i)) fun i => .inl (some i)) fun e ⟨x, m, γ, _, _, w, _, a⟩ =>
        ⟨_, addSubgroupMembership (a s).1 m, (a s).2.1, (a s).2.2, w.trans ((congrArg _ (nIdentity_2 _)).trans
          (invNeZeroDivEqInvMul (arithmeticActionInProof_2 (b3Impl C) (a s).1 m))).symm⟩) y1Impl y2 hRLeY).trans (congrArg _ (nIdentity_2 y))⟩
  choose y y1Impl y2 hRLeY maxInProof using k
  have n : ∀ s, C.θ 3 (y s) c₁ ≠ 0 := fun s => (div_ne_zero_iff.1 (((congrFun (maxInProof s) c₁).symm.trans o).trans_ne one_ne_zero)).1
  choose β b1Impl b2Impl using fun s => ((b3Impl C).sep _ (y1Impl 0) _ (y1Impl s)).1 (lamInProof_9 (n 0) (n s) (congrFun ((maxInProof s).symm.trans (maxInProof 0))))
  refine ⟨y 0, y1Impl 0, β, fun w => right_ne_zero_of_mul h (sub_eq_zero.2 ?_), n 0, maxInProof 0, e2, fun s =>
    ⟨b1Impl s, by rw [← b2Impl]; exact ⟨y2 s, hRLeY s⟩⟩⟩
  have := invNeZeroDivEqInvMul (c₀ := c₀) (arithmeticActionInProof_2 B w (addSubgroupMembership (b1Impl 0) (y1Impl 0)))
  rw [← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right, ← b2Impl, ← b2Impl, ← hRLeY, ← hRLeY] at this
  exact congrFun this b
omit M0 M3Impl

theorem adjoinIffSubmodule (cn : BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) (instValuationSubringMax : MvPolynomialAlgebraicNumbers_2) : PrimeOddCondition := by
  intro D C M M0 M3Impl
  obtain ⟨c, -⟩ := ch D
  choose N inlInr_2 hN using fun t : Fin (C.r 3) × C.𝒯 3 × Fin (C.r M) => instValuationSubringMax _ _ (EEImpl C t.1 t.2.1.1 t.2.2)
    (fun b => MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))) (threePosDvdRflMem M0 M3Impl) fun z hz => by
      simpa only [map_sub, aeval_X] using inrNeZero M0 M3Impl ((totalDegreeIffEval _).2 _ (isClosedInProof_21 M0 M3Impl c t.2.1.2) (zMembership_30 M0 M3Impl cn c) hz)
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => inlInr_2 t, fun x m γ g O c₀ v nb n n' h => by_contra fun w => ?_⟩
  obtain ⟨c₁, k1Impl, k2Impl⟩ := finrankIdentityBound O ((b3Impl C).model.ne x m)
  obtain ⟨T, hT, k3⟩ : ∃ T ∈ C.𝒯 3, 1 ≤ O.valuation (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁) := by
    by_contra! k
    exact nb ⟨c₁, k2Impl, k1Impl, k⟩
  obtain ⟨b, hb⟩ := hN (c₁, ⟨T, hT⟩, c₀) O (valuationEqOne_45 O (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) v)
    (Sum.elim (fun o => o.elim (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁)⁻¹ (totalDegreeEqAeval (C.θ 3) c₁ x))
      fun p => totalDegreeEqAeval (C.θ M) c₀ (![x, arithmeticAction γ x] p.1) p.2)
    ⟨x, m, ![1, γ], fun a => w (by simpa using a), k1Impl, rfl,
      inv_mul_cancel₀ (O.valuation.ne_zero_iff.1 (zero_lt_one.trans_le k3).ne'), Fin.forall_fin_two.2
        ⟨⟨one_mem _, (congrArg (C.θ M · c₀) (AutomorphicForms.P.arithmeticActionEqEval x)).trans_ne n, 
          congrArg (totalDegreeEqAeval (C.θ M) c₀) (AutomorphicForms.P.arithmeticActionEqEval x).symm⟩, g, n', rfl⟩⟩ (by
      rintro ((_ | i) | ⟨s, i⟩)
      · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ k3))
      · exact k2Impl i
      · revert s
        exact Fin.forall_fin_two.2 ⟨(h i).1, Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm
          (add_mem ((O.valuation_le_one_iff _).1 (h i).2.le) (h i).1)⟩)
  rw [map_sub (aeval _), aeval_X, aeval_X] at hb
  exact (h b).2.ne hb

end PureShimura.Z.subringInProof
