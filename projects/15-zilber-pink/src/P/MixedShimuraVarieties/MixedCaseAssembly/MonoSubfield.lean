import P.MixedShimuraVarieties.MixedCaseAssembly.AevalEqZero

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem algebraicNumbersEqN (hR : ratFuncAlgebraicClosure) {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) :
    finrankLeMinpoly F.AlgebraicNumbersImpl (fun o : Option (Fin n) => o.elim 1 κ) = n := by
  have y0Impl : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have f := (hR _ _ F.AlgebraicNumbersImpl _ _ y0Impl y0Impl).1 none one_ne_zero
  refine le_antisymm ?_ ((f n).2 ⟨some, ?_⟩)
  · by_contra hn
    obtain ⟨j, hj⟩ := (f (n + 1)).1 (by omega)
    have i1Impl : Function.Injective j := fun a b e => hj.injective (by simp only [e])
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨i1Impl, by simp⟩).2 none
    exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
  · have : AlgebraicIndependent F.AlgebraicNumbersImpl κ := h.algebraicClosure
    simpa using this

theorem monoSubfield (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) : IsAlgClosedAlgCondition := by
  intro g
  refine PrimesPminLogPminData.mono (b.extInProof_13 g) ?_
  rintro M hM ⟨c, 𝒯, hg⟩ r 𝔲 D n subInProof_188 D' κ hu k1Impl K w k2Impl k4 k5 hw
  choose ρ hρ using inlIdentityIdentity_2 (r := r) (n := n)
  choose ι complexInProof_18 ι2 using inlIdentityEqZero (r := r) n
  have tm : ∀ (E : Subfield ℂ), (∀ j, κ j ∈ E) → ∀ (k : ℕ) (o : Ox (r + n)),
      ∏ j, ex ((inlIdentity o (Fin.natAdd r j) : ℂ) * (w k j * inlIdentity o (Fin.natAdd r j)) / 2) ∈ E := fun E hE k o =>
    prod_mem fun j _ => by
      rcases inlIdentityIdentity_3 o (Fin.natAdd r j) with h | h
      · simp [h, ex]
      · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k)
  have valuationBound : ∀ T ∈ detEqUniv g r, ∀ w : Fin n → ℂ, supIdentity T w ∈ detEqUniv g (r + n) := fun T hT w =>
    (distBoundEqMorGt l (pullEqMorGt l (finrankStrictBound r n) hT).1 (isSymm_diagonal _)).1
  refine ⟨fun k => ⟨fun i => (ρ i.1, i.2), _, fun i => tm K k4 k i.1, fun T hT => ⟨valuationBound T hT _, fun i =>
    supIdentityEqInlIdentity l b.hB1 hT (w k) (hρ i.1) i.2⟩⟩, fun T hT => ?_⟩
  let E : Fin n → subalgebraInProof_3 (r + n) ℚ := fun j => single (Fin.natAdd r j) (Fin.natAdd r j) 1
  have contDiffAtInProof : ∀ w : Fin n → ℂ, diagonal (Fin.addCases (fun _ => 0) w) = ∑ j, w j • matrixInProof_12 (matrixInProof_4 (E j)) := fun w => by
    ext a a'
    simp only [E, matrixInProof_12, matrixInProof_4, Matrix.sum_apply, Matrix.smul_apply, map_apply, single_apply, diagonal_apply, smul_eq_mul]
    induction a using Fin.addCases with
    | left a => simp [(castAddNeNatAdd_3 _ _).symm]
    | right a =>
      rw [Finset.sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
      by_cases h : Fin.natAdd r a = a'
      · subst h; simp
      · simp [h]
  have submoduleZMod : Module.finrank ℚ (Submodule.span ℚ (Set.range E)) = n := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine Fintype.linearIndependent_iff.2 fun a e i => ?_
    have := congrFun (congrFun e (Fin.natAdd r i)) (Fin.natAdd r i)
    simpa [E, Matrix.sum_apply, single_apply] using this
  have toNNRealInProof : ∀ S ∈ Submodule.span ℚ (Set.range E), S.IsSymm ∧ finrankStrictBound r n * S * (finrankStrictBound r n)ᵀ = 0 := fun S hS => by
    refine Submodule.span_induction (p := fun S _ => S.IsSymm ∧ finrankStrictBound r n * S * (finrankStrictBound r n)ᵀ = 0) ?_ (by simp)
      (fun _ _ _ _ x y => ⟨x.1.add y.1, by rw [Matrix.mul_add, Matrix.add_mul, x.2, y.2, add_zero]⟩)
      (fun a _ _ x => ⟨x.1.smul a, by rw [Matrix.mul_smul, Matrix.smul_mul, x.2, smul_zero]⟩) hS
    rintro _ ⟨j, rfl⟩
    refine ⟨transpose_single _ _ _, ?_⟩
    rw [mulEqSubmatrix_2 (castAddIdentity_2 n)]; ext a a'; simp [E, single_apply, (castAddNeNatAdd_3 _ _).symm]
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := pullEqMorGt l (finrankStrictBound r n) hT
  have A0Impl := (((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  refine ⟨fun k' => ⟨?_, ?_⟩, ?_⟩
  · have hX := valuationBound T hT (w k')
    obtain ⟨c₀, h₀⟩ := ((b.extInProof_2 g r M c 𝒯 hg).off T hT).2 none
    have y0Impl : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
    have hDetIdentityIdentity_6 : ∀ j, κ j ∈ detIdentity_2 F.AlgebraicNumbersImpl (D'.θ (supIdentity T (w k'))) := fun j => by
      let o : Ox (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
      have v1 : ∀ i, inlIdentity o (Fin.castAdd n i) = inlIdentity none i := fun i => by simp [o, inlIdentity, castAddNeNatAdd_3]
      have := detIdentityMembership_2 D' F.AlgebraicNumbersImpl hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
        ⟨by simp, fun S' hS' => by
          obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mulEqCastAdd (castAddIdentity_2 n), mulEqCastAdd (castAddIdentity_2 n)]
          simp only [v1]; rfl⟩
      simp only [aevalEqZero, Finsupp.prod_single_index, pow_zero, pow_one] at this
      rw [supIdentityEqInlIdentity l b.hB1 hT _ v1, supIdentityEqInlIdentity l b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
        Finset.prod_eq_single j (fun j' _ h => by simp [o, inlIdentity, h, ex]) (by simp)] at this
      have e1 : inlIdentity o (Fin.natAdd r j) = 1 := by simp [o, inlIdentity]
      simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
      simp only [inlIdentity, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
        Finset.prod_const_one, div_one] at this
      simpa using sub_mem this (natCast_mem _ k')
    have algebraMapAddApply : ∀ E : Subfield ℂ, (∀ j, κ j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 κ / o'.elim 1 κ : ℂ) ∈ E :=
      fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
    generalize hK₀ : detIdentity_2 F.AlgebraicNumbersImpl (fun o : Option (Fin n) => o.elim 1 κ) = K₀
    have padicAlgCl_21 : ∀ j, κ j ∈ K₀ := fun j => by
      have := algebraMapMembership_2 F.AlgebraicNumbersImpl (fun o : Option (Fin n) => o.elim 1 κ) none (some j)
      rw [hK₀] at this; simpa using this
    have aMemIntermediateField_2 : K₀ ≤ K := by
      rw [← hK₀]
      exact sup_le (algebraicClosureLeMvPolynomial K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact algebraMapAddApply K k4 _ _))
    have r1 := (k.hRK _ _ F.AlgebraicNumbersImpl _ _ y0Impl (D'.evalIffFilter hX)).2.1
    have r2 := (k.hRK _ _ F.AlgebraicNumbersImpl _ _ (D'.evalIffFilter hX) y0Impl).2.2.1.1 fun o o' => isAlgebraicInProof_5 (algebraMapAddApply _ hDetIdentityIdentity_6 _ _)
    have addBound : finrankLeMinpoly K₀ (D.θ T) ≤ finrankLeMinpoly K₀ (D'.θ (supIdentity T (w k'))) := unfoldAlgebraicIndependentLe k.hRK (D'.evalIffFilter hX) (D.evalIffFilter hT) fun i i' => by
      have := detIdentityMembership_2 D' K₀ hX (mapDomainInProof_3 (fun x => (ι x.1, x.2)) (fun S' hS' => by
        obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
        exact ⟨S, hS, fun x => by rw [mulEqCastAdd (castAddIdentity_2 n)]; simp only [complexInProof_18]⟩) (D.hom i' i))
      have e : ∀ x : elimAddCases g r M, co M (supIdentity T (w k')) (ι x.1, x.2) = co M T x := fun x => by
        rw [supIdentityEqInlIdentity l b.hB1 hT _ (complexInProof_18 x.1)]; simp [ι2, ex]
      simp only [castSuccIdentity, e] at this
      exact isAlgebraicInProof_5 this
    have zMod_4 : finrankLeMinpoly K₀ (D'.θ (supIdentity T (w k'))) ≤ finrankLeMinpoly K₀ (D.θ T) := unfoldAlgebraicIndependentLe k.hRK (D.evalIffFilter hT) (D'.evalIffFilter hX) fun i i' => by
      have := detIdentityMembership_2 D K₀ hT (mapDomainInProof_3 (fun x => (ρ x.1, x.2)) (fun S hS =>
        ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [mulEqCastAdd (castAddIdentity_2 n)]; simp only [hρ]⟩) (D'.hom i' i))
      have e : co M (supIdentity T (w k')) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => supIdentityEqInlIdentity l b.hB1 hT _ (hρ x.1) x.2
      have arithmeticSchemeSetting : ∀ β, aevalEqZero (fun x : elimAddCases g (r + n) M => ∏ j, ex ((inlIdentity x.1 (Fin.natAdd r j) : ℂ) *
          (w k' j * inlIdentity x.1 (Fin.natAdd r j)) / 2)) β ∈ detIdentity_2 K₀ (D.θ T) := fun β =>
        prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ detIdentity_2 K₀ _) (tm K₀ padicAlgCl_21 k' x.1)) _
      simp only [castSuccIdentity] at this
      refine isAlgebraicInProof_5 ?_
      change aevalEqZero _ _ / aevalEqZero _ _ ∈ _
      rw [e, toNatIdentity_2, toNatIdentity_2, mul_div_mul_comm]
      exact mul_mem this (div_mem (arithmeticSchemeSetting _) (arithmeticSchemeSetting _))
    have hboundaryEq := ((k.hRK _ _ K₀ _ _ (D.evalIffFilter hT) (D.evalIffFilter hT)).2.2.2 K aMemIntermediateField_2).2 fun t ht =>
      isAlgebraicAdjoin_3 (Subfield.closure_le.2 (Set.range_subset_iff.2 padicAlgCl_21)) (k5 t ht)
    have hideal : D'.aevalLeMul (supIdentity T (w k')) = finrankLeMinpoly F.AlgebraicNumbersImpl (D'.θ (supIdentity T (w k'))) :=
      (((b.conjInProof_4 g (r + n) M c 𝒯 hg subInProof_188 D').2.1 F.AlgebraicNumbersImpl).2.2 _ hX).2.2.1 inferInstance
    rw [algebraicNumbersEqN k.hRK k1Impl, hK₀] at r1
    omega
  · obtain ⟨-, q1Impl, -, -, q2Impl⟩ := (l.conjInProof_21 g r (r + n) (finrankStrictBound r n)).1 T hT
    obtain ⟨q3Impl, -, q4Impl⟩ := q2Impl _ (A0Impl.inlEqMvPolynomial l)
    have q5 := q4Impl ⊥ ((matrixBound_15 bot_le).trans le_sup_right) (by simp)
    obtain ⟨-, u1, primrecGtUnpair, wittVector⟩ := ((l.extInProof_3 g (r + n)).2.2 _ p1).2.2.2.2.2 _ fun S hS => (toNNRealInProof S hS).1
    obtain ⟨s1, s2⟩ := ((l.extInProof_12 g (r + n) _ _ u1).2.2.2.1 _ q3Impl).2.2.2.2 fun A hA => normalizerBound l _ (q3Impl.2.1 A hA)
    have B1Impl : IntegralIdentityLogCondition (detNeAlgebraMap g (Submodule.span ℚ (Set.range E)) ⊔ natDegreeNeEval_2 (finrankStrictBound r n) (lieInProof_2 𝔲 T)) (pull (finrankStrictBound r n) T) :=
      ((l.extInProof_3 g (r + n)).2.2 _ p1).1.up (q1Impl.le.trans ((lieSubalgebraLieSpanMonoLe _ le_sup_left).trans le_sup_right)) s1.2.1
    have B2Impl : IntegralIdentityLogCondition _ (supIdentity T (w k')) := B1Impl.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le_sup_left _ (by
      rw [wittVector]
      refine ⟨_, ?_, rfl⟩
      rw [contDiffAtInProof]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨E j, Submodule.subset_span ⟨j, rfl⟩, by ext; simp [matrixInProof_12, matrixInProof_4]⟩)))
    have m1 := minpolyIdentityBound (sup_le (B2Impl.subDepLeU l) (le_trans (fun A hA => by
      obtain ⟨S', hS', rfl⟩ := ((l.extInProof_7 g (r + n)).2.2.1 subInProof_188 A).1 hA
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, S, (le_sup_right : _ ≤ lieInProof_2 𝔲 T)
        (((l.extInProof_7 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩), by rw [Matrix.zero_mul]⟩) le_sup_right) :
          lieInProof_2 subInProof_188 (supIdentity T (w k')) ≤ _) (supIdentity T (w k'))
    have prodEqMul := B1Impl.minpolyIdentityIdentity l B2Impl
    rw [primrecGtUnpair, submoduleZMod] at s2
    exact m1.trans (prodEqMul.le.trans (by omega))
  · obtain ⟨k', hk⟩ := submoduleLeSum G l p1 D'.symm E (linearIndependentGt_7 k1Impl hw) fun k => by rw [← contDiffAtInProof]; exact isSymm_diagonal _
    rw [← contDiffAtInProof] at hk
    have hX := valuationBound T hT (w k')
    obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := distBoundEqMorGt l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) (w k')))
    have back : pull (finrankStrictBound r n)ᵀ (supIdentity T (w k')) = T := by
      have e1 : matrixInProof_4 (finrankStrictBound r n)ᵀ = (matrixInProof_4 (finrankStrictBound r n))ᵀ := rfl
      have e2 : matrixInProof_12 (matrixInProof_4 (finrankStrictBound r n))ᵀ = (matrixInProof_12 (matrixInProof_4 (finrankStrictBound r n)))ᵀ := rfl
      have e3Impl : (diagonal (Fin.addCases (fun _ => 0) (w k')) : Pt (r + n)).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0 := by
        ext a a'; simp [diagonal_apply]
      rw [pull, supIdentity, c2, c3Impl, ofNatCond, p2, p3Impl, primrecGtPair, e1, e2, transpose_transpose, Matrix.mul_assoc (morGt T), mulEqOne_80 (matrixEqCastAdd n),
        Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, mulEqS (matrixEqCastAdd_2 n), mulEqSubmatrix_2 (matrixEqCastAdd_2 n), e3Impl, add_zero]
      exact ((l.extInProof_8 g r).1 T hT).1
    obtain ⟨-, q1Impl, -, -, q2Impl⟩ := (l.conjInProof_21 g (r + n) r (finrankStrictBound r n)ᵀ).1 _ hX
    have q4Impl := (q2Impl _ ((((l.extInProof_3 g (r + n)).2.2 _ hX).2.2.2.2.2 subInProof_188 D'.symm).1.inlEqMvPolynomial l)).2.2 _ hk fun S hS => (toNNRealInProof S hS).2
    rw [back] at q1Impl q4Impl
    have m1 := minpolyIdentityBound (sup_le (q1Impl.le.trans (lieSubalgebraLieSpanMonoLe _ le_sup_left)) (fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((l.extInProof_7 g r).2.2.1 𝔲 A).1 hA
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, _, (le_sup_right : _ ≤ lieInProof_2 subInProof_188 _)
        (((l.extInProof_7 g (r + n)).2.2.1 subInProof_188 _).2 ⟨_, (hu _).2 ⟨S, hS, rfl⟩, rfl⟩), by
          rw [Matrix.zero_mul, transpose_transpose, mulEqS (castAddIdentity_2 n)]⟩) :
          lieInProof_2 𝔲 T ≤ natDegreeNeEval_2 (finrankStrictBound r n)ᵀ (lieInProof_2 subInProof_188 (supIdentity T (w k')))) T
    rw [submoduleZMod] at q4Impl
    exact ⟨k', (Nat.add_le_add_right m1 n).trans q4Impl⟩
end OptimalSubvarieties
