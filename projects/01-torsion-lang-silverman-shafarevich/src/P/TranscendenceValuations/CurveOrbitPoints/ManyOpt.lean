import P.TranscendenceValuations.CurveOrbitPoints.AevalMemW
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial hiding funext
open IntermediateField FunctionFieldHeights
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero cardinalLeTrdeg cardinalBound)
open ProjectiveDynamics.FramePlaceDimDimData (Lift MvPolynomialAevalCondition DifferentiableOnIccCondition opt integralElemMemRangeOfAlgClosed)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

structure SubmoduleCondition_9 (f : EncPrimrecCondition κ 2) (Y : Set (ContainsSpecialLinearCardCondition_6 → κ)) : Type where
  A : addSubmonoidInProof κ 2
  B : addSubmonoidInProof κ 2
  z : ContainsSpecialLinearCardCondition_6 → κ
  pAImpl : SubElimCondition f A
  pB : SubElimCondition f B
  deg : A.totalDegree = B.totalDegree
  mem : z ∈ Y
  hAuxBnd : eval (z ∘ .inl) A ≠ 0
  powBoundInProof_14 : eval (z ∘ .inl) B ≠ 0
namespace SubmoduleCondition_9
variable {f : EncPrimrecCondition κ 2} {Y : Set (ContainsSpecialLinearCardCondition_6 → κ)}
def a (t : SubmoduleCondition_9 f Y) : addSubmonoidInProof κ 2 := t.A * C (eval (t.z ∘ .inl) t.B)
def b (t : SubmoduleCondition_9 f Y) : addSubmonoidInProof κ 2 := t.B * C (eval (t.z ∘ .inl) t.A)
def v (f : EncPrimrecCondition κ 2) (Y : Set (ContainsSpecialLinearCardCondition_6 → κ)) (x : Fin 3 → Ω) (t : SubmoduleCondition_9 f Y) : Ω := aeval x t.a / aeval x t.b
theorem aevalEqCoeff (t : SubmoduleCondition_9 f Y) : t.a ≠ 0 := mul_ne_zero t.pAImpl.1.1 (C_ne_zero.2 t.powBoundInProof_14)
theorem differentiableOnIdentity (t : SubmoduleCondition_9 f Y) : t.a.IsHomogeneous t.A.totalDegree ∧ t.b.IsHomogeneous t.A.totalDegree ∧ t.b ≠ 0 :=
  ⟨t.pAImpl.1.2.mul (isHomogeneous_C _ _), by rw [t.deg]; exact t.pB.1.2.mul (isHomogeneous_C _ _),
    mul_ne_zero t.pB.1.1 (C_ne_zero.2 t.hAuxBnd)⟩
theorem ex (denseInProof_3 : SubmoduleCondition_10 Y) {A B : addSubmonoidInProof κ 2} (p : SubElimCondition f A) (q : SubElimCondition f B) (e : A.totalDegree = B.totalDegree) :
    ∃ t : SubmoduleCondition_9 f Y, t.A = A ∧ t.B = B := by
  obtain ⟨z, z1Impl, z2Impl⟩ := denseInProof_3 _ (p.1.mul q.1)
  rw [map_mul] at z2Impl
  exact ⟨⟨A, B, z, p, q, e, z1Impl, left_ne_zero_of_mul z2Impl, right_ne_zero_of_mul z2Impl⟩, rfl, rfl⟩
theorem comapBound [IsAlgClosed κ] (isRelPrimeBind : IsAlgClosedPrimeCondition_6) (denseInProof_3 : SubmoduleCondition_10 Y) {φ : Ω →ₐ[κ] Ω} (l : Lift f.F x φ) : DifferentiableOnIccCondition κ (v f Y x) φ := fun t => by
  obtain ⟨s, eA, eB⟩ := ex denseInProof_3 (pullInProof_9 isRelPrimeBind t.pAImpl) (pullInProof_9 isRelPrimeBind t.pB) (by
    rw [(f.pullEqTotalDegree t.pAImpl.1).2, (f.pullEqTotalDegree t.pB.1).2, t.deg])
  refine ⟨s, eval (t.z ∘ .inl) t.B / eval (t.z ∘ .inl) t.A * (eval (s.z ∘ .inl) s.A / eval (s.z ∘ .inl) s.B), ?_⟩
  have s1 := (map_ne_zero (algebraMap κ Ω)).2 s.hAuxBnd
  have s2 := (map_ne_zero (algebraMap κ Ω)).2 s.powBoundInProof_14
  have s3Impl := (map_ne_zero (algebraMap κ Ω)).2 t.hAuxBnd
  have s4Impl : aeval x s.B ≠ 0 := (map_ne_zero_iff _ l.ind).2 s.pB.1.1
  have cardGt : φ (aeval x t.A) = aeval x s.A := (l.ev _).trans (congrArg (aeval x) eA.symm)
  have synthInstanceCheckSynthOrder : φ (aeval x t.B) = aeval x s.B := (l.ev _).trans (congrArg (aeval x) eB.symm)
  simp only [v, a, b, map_div₀, map_mul, aeval_C, AlgHom.commutes, Algebra.smul_def, cardGt, synthInstanceCheckSynthOrder]
  field_simp
theorem adjoinEqTop (hx : AlgebraicIndependent κ x) (many : IsClosedIsOpenCondition f) (denseInProof_3 : SubmoduleCondition_10 Y) : ∃ s : Fin 3 → SubmoduleCondition_9 f Y,
    ∀ (n : Fin 3 → ℤ) (c : κ), ∏ i, v f Y x (s i) ^ n i = algebraMap κ Ω c → n = 0 := by
  obtain ⟨E, e1, e2⟩ := iEqJ_12 many
  have finrankEqSubmodule : ∀ i n, SubElimCondition f (E i ^ n) ∧ (E i ^ n).totalDegree = (E i).totalDegree * n := fun i n =>
    have := SubfieldWittVectorCondition.totalDegreeEqM ((e1 i).2.1.2.pow n) (pow_ne_zero n (e1 i).1.ne_zero)
    ⟨⟨this.1, fun E' p q => (e1 i).2.2 E' p (p.dvd_of_dvd_pow q)⟩, this.2⟩
  choose s hA hB using fun i : Fin 3 => ex denseInProof_3 (finrankEqSubmodule (i.1 + 1) (E 0).totalDegree).1 (finrankEqSubmodule 0 (E (i.1 + 1)).totalDegree).1
    (by rw [(finrankEqSubmodule _ _).2, (finrankEqSubmodule _ _).2, mul_comm])
  have d0 : (E 0).totalDegree ≠ 0 := fun z => (e1 0).1.2.1 (by
    have z0 := (e1 0).1.ne_zero
    obtain ⟨c, hc⟩ : ∃ c, E 0 = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 z⟩
    rw [hc] at z0 ⊢
    exact (C_ne_zero.1 z0).isUnit.map C)
  have le := valueNonpos_19 hx (fun i => (s i).a) (fun i => (s i).b) (fun i => E (i.1 + 1)) (fun i => ⟨(s i).aevalEqCoeff, (e1 _).1, by
      have : E (i.1 + 1) ∣ (s i).A := by rw [hA]; exact dvd_pow_self _ d0
      exact this.mul_right _⟩) fun i j => ⟨fun z => by
      have : E (i.1 + 1) ∣ (s j).A := ((s j).powBoundInProof_14.isUnit.map C).dvd_mul_right.1 z
      rw [hA] at this
      exact Fin.ext (Nat.succ_injective (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))), fun z => by
      have : E (i.1 + 1) ∣ (s j).B := ((s j).hAuxBnd.isUnit.map C).dvd_mul_right.1 z
      rw [hB] at this
      exact Nat.succ_ne_zero _ (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))⟩
  refine ⟨s, fun n c e => funext fun i => le_antisymm (le n c e i) (neg_nonpos.1 (le (-n) c⁻¹ ?_ i))⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
  exact congrArg Inv.inv e
theorem pts (hx : AlgebraicIndependent κ x) {kt : Subfield κ} (denseInProof_3 : SubmoduleCondition_10 Y) (tt : submoduleInProof_26 f kt Y) : MvPolynomialAevalCondition kt (v f Y x) := fun P Q p q => by
  obtain ⟨N, D, n, -, a2, a3, a4Impl, ackBound_2⟩ := evalIdentity_295 hx a b _ differentiableOnIdentity P
  obtain ⟨N', D', n', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := evalIdentity_295 hx a b _ differentiableOnIdentity Q
  replace a4Impl : aeval (v f Y x) P * aeval x D = aeval x N := a4Impl
  replace b4Impl : aeval (v f Y x) Q * aeval x D' = aeval x N' := b4Impl
  obtain rfl : N = 0 := hx (by rw [← a4Impl, p, zero_mul, map_zero])
  have d0 : aeval x D' ≠ 0 := (map_ne_zero_iff _ hx).2 b3Impl
  have n0 : N' ≠ 0 := fun z => mul_ne_zero q d0 (by rw [b4Impl, z, map_zero])
  obtain ⟨z, z1Impl, z2Impl⟩ := denseInProof_3 _ (SubfieldWittVectorCondition.totalDegreeEqM ((a2.mul b2Impl).mul b1Impl) (mul_ne_zero (mul_ne_zero a3 b3Impl) n0)).1
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at z2Impl
  refine ⟨_, fun t => ?_, (mul_eq_zero.1 ((ackBound_2 _ z2Impl.1.1).trans (map_zero _))).resolve_right z2Impl.1.1,
    left_ne_zero_of_mul ((pointSubmoduleLePow _ z2Impl.1.2).trans_ne z2Impl.2)⟩
  simp only [a, b, map_mul, eval_C]
  exact tt _ _ t.pAImpl t.pB t.deg z z1Impl _ t.mem
end SubmoduleCondition_9

theorem logEvalIff_2 : PullCondition_7 := fun isRelPrimeBind log evalIff_7 κ _ _ _ f d2 kt Y hc many denseInProof_3 tt => by
  obtain ⟨Ω, _, _, _, x, hx, alg⟩ := existsIsAlgClosedAlgebraic κ
  obtain ⟨φ, -, hφ⟩ := isRelPrimeBind.2 κ Ω f d2 x hx alg
  have l1 := hφ 1
  rw [pow_one] at l1
  have l : Lift f.F x φ := by
    have l2Impl := l1
    rw [show (f.pow 1).F = f.F from funext fun i => EncPrimrecCondition.ackMembershipEqA _] at l2Impl
    exact l2Impl
  obtain ⟨W, submoduleExpSym, submoduleInProof_20, finsuppStrictBound⟩ := aevalMemW (κ := κ) (hx.ne_zero 0)
  have mvPolynomialIff := SubmoduleCondition_9.comapBound isRelPrimeBind denseInProof_3 l
  obtain ⟨s, ind⟩ := SubmoduleCondition_9.adjoinEqTop hx many denseInProof_3
  have pt := SubmoduleCondition_9.pts hx denseInProof_3 tt
  have v0 : ∀ t, SubmoduleCondition_9.v f Y x t ≠ 0 := fun t =>
    div_ne_zero ((map_ne_zero_iff _ hx).2 t.aevalEqCoeff) ((map_ne_zero_iff _ hx).2 t.differentiableOnIdentity.2.2)
  have w2Impl : adjoin κ (Set.range (SubmoduleCondition_9.v f Y x)) ≤ W := adjoin_le_iff.2 (by
    rintro _ ⟨t, rfl⟩
    exact finsuppStrictBound _ _ _ t.differentiableOnIdentity.1 t.differentiableOnIdentity.2.1)
  generalize SubmoduleCondition_9.v f Y x = v at mvPolynomialIff ind pt v0 w2Impl
  have fin : ∀ u ∈ adjoin κ (Set.range v), Transcendental κ u → IsAlgebraic κ⟮u⟯ (φ u) → AddSubmonoidIsHomogeneousCondition_2 f := fun u u1 primrecGtUnpair wittVector =>
    evalIff_7 κ Ω f d2 1 x φ u one_pos ⟨l1, isAlgebraic_algebraMap (⟨u, submoduleExpSym (w2Impl u1)⟩ : adjoin κ (totalDegreeEqAeval x)), primrecGtUnpair, wittVector⟩ (submoduleExpSym (w2Impl u1))
  by_cases c : ∀ r ∈ totalDegreeEqAeval x, IsAlgebraic (adjoin κ (Set.range v)) r
  · exact (log κ _ _ Ω kt f.d f.F x φ v hc ⟨d2, f.hom, f.hYEqZero⟩ l c pt mvPolynomialIff
      ((trdeg_le_of_injective (inclusion w2Impl) (inclusion_injective w2Impl)).trans submoduleInProof_20) ⟨s, fun i => v0 _, ind⟩).imp_right
      fun ⟨u, u1, primrecGtUnpair, wittVector, _⟩ => fin u u1 primrecGtUnpair wittVector
  push Not at c
  obtain ⟨_, ⟨i, j, rfl⟩, c⟩ := c
  have u1 : v (s 0) ∈ adjoin κ (Set.range v) := subset_adjoin _ _ ⟨_, rfl⟩
  have primrecGtUnpair : φ (v (s 0)) ∈ adjoin κ (Set.range v) := by
    obtain ⟨t, c, e⟩ := mvPolynomialIff (s 0)
    rw [e]
    exact IntermediateField.smul_mem _ (subset_adjoin κ (Set.range v) (Set.mem_range_self t))
  have wittVector : Transcendental κ (v (s 0)) := fun z => by
    obtain ⟨c, e⟩ := integralElemMemRangeOfAlgClosed (algebraMap κ Ω) z.isIntegral
    simpa using congrFun (ind ![1, 0, 0] c (by simp [Fin.prod_univ_three, e])) 0
  generalize v (s 0) = u at u1 primrecGtUnpair wittVector
  refine .inr (fin _ u1 wittVector (by_contra fun n => ?_))
  have i2Impl : AlgebraicIndependent κ fun o : Option Unit => o.elim (φ u) fun _ => u :=
    opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 wittVector) (by rwa [Set.range_const])
  have le : adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u) ≤ adjoin κ (Set.range v) :=
    adjoin_le_iff.2 (by rintro _ ⟨_ | _, rfl⟩; exacts [primrecGtUnpair, u1])
  have r : x i / x j ∈ W := by simpa only [aeval_X] using finsuppStrictBound _ _ _ (isHomogeneous_X κ i) (isHomogeneous_X κ j)
  refine notAlgebraicIndependent_6 W submoduleInProof_20 _ (by simp) ?_ (opt (a := x i / x j) i2Impl fun q => c (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u)).toSubalgebra)
    (B := (adjoin κ (Set.range v)).toSubalgebra) le q))
  rintro (_ | _ | _)
  exacts [r, w2Impl primrecGtUnpair, w2Impl u1]

end
end ProjectiveDynamics.CurveOrbitUltraproduct
