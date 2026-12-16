import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.SpecialClosureComplexity.AuxiliaryModularForms.ToFilterTendstoPiNhds
import P.SiegelModularVarieties.AnalyticZeroLoci.EventuallyCongrMono
import P.MixedShimuraVarieties.MixedSiegelBounds.TransApplyRingEquiv
import P.SiegelModularVarieties.TangentSpaceHeights.NoneLogHeight
import P.SiegelModularVarieties.TangentSpaceHeights.LogHeightEventuallyLeNhds
import P.SiegelModularVarieties.AnalyticGerms.MatrixMatrixCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.NumberFieldFinrankCondition_4
open Filter MvPolynomial Height PureShimura PureShimura.Z.subringInProof PureShimura.Z.TotalDegreeCondition
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht NotInPrimeSubalgebraCondition submoduleField mulDivMulLeftEq simpAllOneNeZero subNeIffGt valueNonneg_2)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition (decreasingByInProof decreasingByNonneg decreasingByIdentity decreasingByBound)
variable {κ : Type} [Fintype κ]

section
variable {k : snocLast} [NumberField k] (x y : k)
theorem finrankStrictBound : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem mulLeftMulAssoc : decreasingByInProof (x * y) ≤ decreasingByInProof x + decreasingByInProof y := (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrankStrictBound.le).trans_eq (add_div _ _ _)
theorem decreasingByBound_2 : decreasingByInProof (x / y) ≤ decreasingByInProof x + decreasingByInProof y := by
  rw [div_eq_mul_inv]
  exact (mulLeftMulAssoc _ _).trans_eq (by simp only [decreasingByInProof, logHeight₁_inv])
theorem decreasingByLeLog : decreasingByInProof (x + y) ≤ Real.log 2 + decreasingByInProof x + decreasingByInProof y := (div_le_div_of_nonneg_right (logHeight₁_add_le x y) finrankStrictBound.le).trans_eq (by
  rw [NumberField.totalWeight_eq_finrank, add_div, add_div, mul_div_cancel_left₀ _ finrankStrictBound.ne']; rfl)
end
theorem decreasingByLeCard_2 (h0 : submoduleField) (P : MvPolynomial κ ℚ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : snocLast) [NumberField k] (w : κ → k),
    decreasingByInProof (aeval w P) ≤ c * (ht w + 1) := by
  have l := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C q =>
    haveI : NumberField (⊥ : snocLast) := {}
    refine ⟨decreasingByInProof (q : (⊥ : snocLast)), decreasingByNonneg _, fun k _ w => (decreasingByIdentity h0 (by simp)).trans_le (le_mul_of_one_le_right (decreasingByNonneg _) ?_)⟩
    linarith [valueNonneg_2 w]
  | add p q hp hq =>
    obtain ⟨⟨c, c0, hp⟩, c', c1, hq⟩ := And.intro hp hq
    refine ⟨Real.log 2 + c + c', by linarith, fun k _ w => ?_⟩
    rw [map_add]
    nlinarith [decreasingByLeLog (aeval w p) (aeval w q), hp k w, hq k w, valueNonneg_2 w]
  | mul_X p i hp =>
    obtain ⟨c, c0, hp⟩ := hp
    refine ⟨c + 1, by linarith, fun k _ w => ?_⟩
    rw [map_mul, aeval_X]
    linarith [mulLeftMulAssoc (aeval w p) (w i), hp k w, decreasingByBound w i]
theorem decreasingByLeAdd_2 (h0 : submoduleField) (A : ℕ → MvPolynomial κ ℚ) (n : ℕ) : ∃ c : ℝ, ∀ (k : snocLast) [NumberField k] (w : κ → k) (x : k),
    aeval w (A n) ≠ 0 → ∑ i ∈ Finset.range (n + 1), aeval w (A i) * x ^ i = 0 → decreasingByInProof x ≤ c * (ht w + 1) := by
  choose c c0 hc using fun i => decreasingByLeCard_2 h0 (A i)
  cases n with
  | zero => exact ⟨0, fun k _ w x a b => (a (by simpa using b)).elim⟩
  | succ n =>
    refine ⟨n * Real.log 2 + ∑ i ∈ Finset.range (n + 1), (c i + c (n + 1)), fun k _ w x a b => ?_⟩
    have := div_le_div_of_nonneg_right (OptimalSubvarieties.ThetaGaloisOrbits.K.logHeightLeLog_2 (x := x) (n := n) (c := fun i => aeval w (A i) / aeval w (A (n + 1))) (by
      rw [Finset.sum_range_succ] at b
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left b, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (finrankStrictBound (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ finrankStrictBound.ne', Finset.sum_div] at this
    rw [add_mul, Finset.sum_mul]
    exact this.trans (add_le_add (le_mul_of_one_le_right (mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))
      (by linarith [valueNonneg_2 w])) (Finset.sum_le_sum fun i _ => (decreasingByBound_2 _ _).trans
        ((add_le_add (hc i k w) (hc _ k w)).trans_eq (add_mul _ _ _).symm)))

theorem sMemIntermediateField (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (k : snocLast) [NumberField k] {t : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ t = t) : t ∈ k := by
  have al : ∀ a ∈ k, IsAlgebraic ℚ a := fun a m => IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : k))
  have a1 : IsAlgebraic k t := (G.f.coeffX_4 k.toSubfield (SiegelModularVarieties.hPowIdentity_8.countableInProof_2 _ al)).2.1 t
    ((Set.countable_singleton t).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have a2 : ∀ _ : Unit, IsAlgebraic ℚ t := fun _ => a1.restrictScalars ℚ
  have := OptimalSubvarieties.ThetaGaloisOrbits.numberFieldIntermediateField k a2
  have a3 := OptimalSubvarieties.ThetaGaloisOrbits.valuationIffTotalDegree (SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff G.f.coeffX_5) k a2 (c := 1) ((Set.ncard_le_ncard (t := {fun _ => t})
    (by rintro _ ⟨σ, s, e⟩; exact e.trans (funext fun _ => h σ s))).trans_eq (Set.ncard_singleton _))
  exact (IntermediateField.eq_of_le_of_finrank_le le_sup_left (a3.trans_eq (one_mul _))).ge (OptimalSubvarieties.ThetaGaloisOrbits.adjoinIffMvPolynomial k _ ())

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {M : ℕ} (M0 : 0 < M) (M3Impl : 3 ∣ M)
include M3Impl in
theorem subMembershipLePow : D.subMembership M ≤ D.subMembership 3 := fun _ g => subMembershipMembership_2 g fun i j => (Int.natCast_dvd_natCast.2 M3Impl).trans (zModEqOne g i j)
include M0 M3Impl
theorem transitionMapImpl {σ : ℂ ≃+* ℂ} (powMemAddSubmonoid : σ (C.ζ 3) = C.ζ 3) (wittVectorLow : σ (C.ζ M) = C.ζ M) {y y' : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (e : rtImpl (C.θ M y') = fun i => σ (rtImpl (C.θ M y) i)) : rtImpl (C.θ 3 y') = fun i => σ (rtImpl (C.θ 3 y) i) := by
  obtain ⟨x, u, a, b⟩ := (C.ex M σ M0 M3Impl wittVectorLow).1 y m
  have c := (C.ex M σ M0 M3Impl wittVectorLow).2 _ _ _ a b
  have B := (C.base M M0 M3Impl).1
  obtain ⟨γ, g, rfl⟩ := (B.sep x c.2.1 y' m').1 (simpAllOneNeZero (B.model.ne x c.2.1) (e.trans (subNeIffGt c).symm))
  rw [mulDivMulLeftEq (arithmeticActionInProof_2 (b3Impl C) (subMembershipLePow M3Impl g) c.2.1), subNeIffGt ((C.ex 3 σ three_pos dvd_rfl powMemAddSubmonoid).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1)]

theorem addBound_530 (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (subMembership : Z.SubringSubCondition) : ∃ c : ℝ, ∀ y (k : snocLast) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k) ξ,
    (∀ i, (η i : ℂ) = rtImpl (C.θ M y) i) → SubalgebraNumberFieldCondition_2 C y k ξ → ht η ≤ c * (ht ξ + 1) := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose y k existsNumberFieldFinrank η ξ hη hξ h using fun m : ℕ => h m
  have B := (C.base M M0 M3Impl).1
  have m := fun m => (hξ m).1.1
  obtain ⟨⟨c₀, c₁, T⟩, n⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ p : _ × _ × _, C.θ M (y j) p.1 ≠ 0 ∧ C.θ 3 (y j) p.2.1 ≠ 0 ∧ p.2.2 ∈ C.𝒯 M ∧ ∏ i ∈ p.2.2, C.θ M (y j) i ≠ 0 from
    .of_forall fun j =>
      let ⟨c₀, u⟩ := Function.ne_iff.1 (B.model.ne _ (m j))
      let ⟨c₁, v⟩ := Function.ne_iff.1 ((b3Impl C).model.ne _ (m j))
      let ⟨T, w⟩ := B.model.aevalIdentity_3 _ (m j)
      ⟨(c₀, c₁, T), u, v, w⟩)
  obtain ⟨s, Q, hQ⟩ := SiegelModularVarieties.CountImpl.mvPolynomialIff_9 {P : MvPolynomial (Fin (C.r M) ⊕ Fin (C.r 3)) ℂ | ∀ e, (∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧
    e ∘ .inl = totalDegreeEqAeval (C.θ M) c₀ x ∧ e ∘ .inr = totalDegreeEqAeval (C.θ 3) c₁ (H.valuationStrictBound D 1 x)) → eval e P = 0}
  obtain ⟨z, l⟩ := (a.k.conjInProof_10 _ (Subfield.closure (Set.range fun p : _ × _ => (Q p.1).coeff p.2)) (hyperfilter ℕ)
    (fun j => Sum.elim (totalDegreeEqAeval (C.θ M) c₀ (y j)) (totalDegreeEqAeval (C.θ 3) c₁ (y j))) (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.countable_range _).le_aleph0 le_rfl)))).1
  have zc := (hQ z).1 fun i => (l _ fun d => Subfield.subset_closure ⟨(i, d), rfl⟩).2 (n.mono fun j u =>
    (hQ _).2 (fun P v => v _ ⟨_, m j, u.1, rfl, by rw [nIdentity_2]; rfl⟩) i)
  obtain ⟨p, p1, p2, p3Impl⟩ := existsEvalXMapOne B (c₀ := c₀) (ZcImpl.map zc .inl fun e ⟨x, u1, primrecGtUnpair, wittVector, _⟩ => ⟨x, u1, primrecGtUnpair, wittVector⟩)
    ⟨T, n.exists.elim fun _ u => u.2.2.1, (prodIffFilter l T .inl).2 (n.mono fun j u => Finset.prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 u.2.2.2 i hi) u.1)⟩
  have primrecGtPair := inrIdentity_16 b.cone (b.subringInProof_26 D).choose subsemiringDep_6 (fun γ g => ⟨γ, subMembershipLePow M3Impl g, by rw [one_mul, mul_one]⟩) C M0 M3Impl zc p1 p2 p3Impl
  rw [nIdentity_2] at primrecGtPair
  have primrecGt : C.θ 3 p c₁ ≠ 0 := fun e => by
    simpa [totalDegreeEqAeval, e] using (congrFun primrecGtPair c₁).symm.trans ((filterIff_2 l (.inr c₁)).2 (n.mono fun j u => div_self u.2.1))
  choose c hc using fun j => show ∃ c : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), decreasingByInProof (η i (j, c₀)) ≤ c * (ht (ξ i) + 1) by
    obtain ⟨P, P0, e⟩ := (subMembership D C M 0 Fin.elim0 c₀ ⟨M0, ⟨1, by simpa using M3Impl, fun i => i.elim0⟩, fun i => i.elim0⟩ p p1 p2).2
      c₁ (.inl j) primrecGt
    choose A hA using fun i => (Algebra.adjoin_range_eq_range_aeval ℚ _).le (P.coeff i).2
    replace hA : ∀ i, aeval (z ∘ .inr) (A i) = P.coeff i := fun i => (congrArg (aeval · _) primrecGtPair).trans (hA i)
    have l' := fun R : MvPolynomial _ ℚ => isAlgebraicIffElim.1 l (map (algebraMap ℚ _) R)
    simp only [aeval_map_algebraMap] at l'
    obtain ⟨c, hc⟩ := decreasingByLeAdd_2 a.h0 (fun i => rename (·, c₁) (A i)) P.natDegree
    have ev : ∀ i t, ((aeval (ξ i) (rename (·, c₁) (A t)) : k i) : ℂ) = aeval (totalDegreeEqAeval (C.θ 3) c₁ (y i)) (A t) := fun i t => by
      rw [aeval_rename]
      exact (comp_aeval_apply _ (k i).val _).trans (congrArg (aeval · _) (funext fun u => (hξ i).2 _))
    refine ⟨c, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.2 (mt (l' (rename .inr (A P.natDegree))).2 (by
      rw [aeval_rename, hA]; exact fun u => P0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext u)))),
      (l' (∑ t ∈ Finset.range (P.natDegree + 1), rename .inr (A t) * X (.inl j) ^ t)).1 (by
        simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, hA]
        rw [Polynomial.aeval_eq_sum_range] at e
        exact (congrFun p3Impl j).symm.subst (motive := fun u => ∑ t ∈ _, (P.coeff t : ℂ) * u ^ t = 0) e)] with i u v
    refine hc _ _ _ (fun w => u ?_) (Subtype.ext ?_)
    · rw [aeval_rename, Sum.elim_comp_inr, ← ev, w]
      rfl
    · simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_comp_inr, ← ev, Sum.elim_inl,
        show totalDegreeEqAeval (C.θ M) c₀ (y i) j = rtImpl (C.θ M (y i)) (j, c₀) from rfl] at v
      push_cast
      simpa only [hη, aeval_rename] using v
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ e : Fin (C.r M) × Fin (C.r M), (c e.1 + c e.2))
  obtain ⟨i, u, v, w⟩ := ((eventually_all.2 hc).and (n.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)))).exists
  refine h i (le_trans ?_ (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.2 w)) (by linarith [valueNonneg_2 (ξ i)])))
  rw [OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition.logIdentity_2, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show η i e = η i (e.1, c₀) / η i (e.2, c₀) from Subtype.ext (by
    push_cast; rw [hη, hη, hη]; exact (div_div_div_cancel_right₀ v.1 _ _).symm), add_mul]
  exact (decreasingByBound_2 _ _).trans (add_le_add (u _) (u _))

omit M0 M3Impl in
theorem subMembershipBound (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (subMembership : Z.SubringSubCondition) (adjoinIffSubmodule : Z.PrimeOddCondition) : NumberFieldValuationSubringCondition_4 := fun D C M M0 M3Impl => by
  obtain ⟨c, hc⟩ := addBound_530 C M0 M3Impl a b subMembership
  obtain ⟨N, inlInr_2, hN⟩ := adjoinIffSubmodule D C M M0 M3Impl
  haveI : NumberField (⊥ : snocLast) := {}
  have := OptimalSubvarieties.ThetaGaloisOrbits.numberFieldIntermediateField ⊥ (η := ![C.ζ 3, C.ζ M]) (Fin.forall_fin_two.2 ⟨(C.base 3 three_pos dvd_rfl).2, (C.base M M0 M3Impl).2⟩)
  obtain ⟨N', submoduleMatrix, aIdentity_10⟩ := OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData.aIdentity_10 (⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ![C.ζ 3, C.ζ M]))
  refine ⟨c, N * N', Nat.mul_pos inlInr_2 submoduleMatrix, fun y m k _ η powMemAddSubmonoid wittVectorLow hη => ⟨?_, fun y' m' O v ⟨σ, s, e⟩ => ⟨⟨σ, s, transitionMapImpl C M0 M3Impl
    (aIdentity_10 O σ (valuationEqOne_45 O (dvd_mul_left _ _) v) s _ (OptimalSubvarieties.ThetaGaloisOrbits.adjoinIffMvPolynomial _ _ 0))
    (aIdentity_10 O σ (valuationEqOne_45 O (dvd_mul_left _ _) v) s _ (OptimalSubvarieties.ThetaGaloisOrbits.adjoinIffMvPolynomial _ _ 1)) m m' e⟩, ?_⟩⟩⟩
  · have u : ∀ i, rtImpl (C.θ 3 y) i ∈ k := fun i => sMemIntermediateField a.G k fun σ s => (congrFun (transitionMapImpl C M0 M3Impl (s _ powMemAddSubmonoid) (s _ wittVectorLow) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    have w : SubalgebraNumberFieldCondition_2 C y k fun i => ⟨_, u i⟩ := ⟨⟨m, inferInstance, powMemAddSubmonoid, fun i j => u (i, j)⟩, fun _ => rfl⟩
    exact ⟨_, w, hc y k η _ hη w⟩
  rintro nb ⟨γ, g, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := finrankIdentityBound O ((C.base M M0 M3Impl).1.model.ne x m)
  refine ⟨γ, hN x m γ g O t (valuationEqOne_45 O (dvd_mul_right _ _) v) nb t1 (fun u => ?_) fun i => ⟨t2 i, ?_⟩, x, rfl, rfl⟩
  · simpa [rtImpl, u, t1] using congrFun e (t, t)
  · rw [show totalDegreeEqAeval (C.θ M) t (arithmeticAction γ x) i = _ from congrFun e (i, t)]
    exact s _ (hη (i, t) ▸ IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)

end MixedShimura.NumberFieldFinrankCondition_4
