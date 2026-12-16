import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.TransitionMap2
import P.TranscendenceValuations.TranscendenceBasisExistence.IsDiscreteValuationRingTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.CeilDivLeIffLeMulPowLePowLeft
set_option autoImplicit false

namespace UniformPoints.TrivExistsEqSuccOfNeZeroTheory.C
open Set Submodule IntermediateField UniformBounds UniformPoints.C UniformBoundedness.ReductionModP.J

variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K] {μ : ValuationSubring K → ℕ}
omit [Algebra F L] in
theorem pp (φ : K →+* L) (ψ : L →+* F) : pull (pull μ φ) ψ = pull μ (ψ.comp φ) := funext fun O => by
  by_cases h : ∀ a, ψ a ∈ O
  · exact (if_pos h).trans (if_pos fun a => h (φ a)).symm
  · exact if_neg h
section
variable (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c')
include hc
theorem comapInProof_3 {O : ValuationSubring L} (comapInProof : KillKillData F O) (n : ¬ ∀ a, φ a ∈ O) : KillKillData k (O.comap φ) :=
  have := comapInProof.1
  ⟨(topInProof_67.sumMemSubmodule_2 φ O).resolve_left n, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ comapInProof.2 c'⟩
theorem singleMembership (h : AddSubgroupEncardCondition k μ) : AddSubgroupEncardCondition F (pull μ φ) := h.elim fun T h => ⟨T.map ⟨φ, φ.injective⟩, fun O comapInProof q => by
  by_cases t : ∀ a, φ a ∈ O
  · exact if_pos t
  · exact (if_neg t).trans (h _ (comapInProof_3 φ hc comapInProof t) fun a m => q _ (Finset.mem_map_of_mem _ m))⟩
end

variable [CharZero k] [CharZero F] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
  (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition)
include vEqZero valuationIff uniformBounds in
theorem pullMembership_5 (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_9 : SubmoduleSubalgebraCondition_2) {z' : σ → L} (f : subringInProof_4 z D) (f' : subringInProof_4 z' D') (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ submoduleInProof_30 D μ m) :
    φ g ∈ submoduleInProof_30 D' (pull μ φ) m := subset_span fun O comapInProof π un => by
  by_cases t : ∀ a, φ a ∈ O
  · exact triv f φ (topInProof_67.matrixMvPolynomial φ cm) t un.2.1 g _
  · rw [show pull μ φ O = μ (O.comap φ) from if_neg t]
    exact up vEqZero valuationIff uniformBounds uniformBounds_2 f f' φ (topInProof_67.matrixMvPolynomial φ cm) comapInProof un (comapInProof_3 φ hc comapInProof t) le_rfl (isAlgClosedIsLocalRing _ _)
      ((((uniformPoints_9 k K f.fg σ z D f).1 μ m).1 g).1 h _ (comapInProof_3 φ hc comapInProof t))

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (addBound_2 : topInProof_67.TorsionValuationSubringCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (ge : NumberFieldHeightOneSpectrum k K)
  (fr : LeadInlCarrier F j) (f : subringInProof_4 z D) (f' : subringInProof_4 (j ∘ z) D')
include addBound_2 evalEqSum ge fr f f'
omit [CharZero F] in
theorem nontrivialTensorProduct [IsAlgClosed F] {V : Submodule F L} (fVImpl : V.FG) (hV : ∀ α : L →+* L, (∀ a, α (j a) = j a) →
    (∀ c, ∃ c', α (algebraMap F L c) = algebraMap F L c') → (∀ b x, D' b (α x) = α (D' b x)) → ∀ w ∈ V, α w ∈ V) {g : L} (h : g ∈ V) :
    g ∈ span F (j '' {a | j a ∈ V}) := by
  have cF := zeroLocusGt k F
  obtain ⟨-, -, ex⟩ := evalEqSum.1 k F L K j f.fg ge fr
  have cm := (addBound_2 k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ V, α s w ∈ V := fun s => hV (α s : L →+* L) (a1 s) (fun c => ⟨_, a2 s c⟩) fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have lieLeNorm : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have sAImpl : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have morSubalgebraEndGt : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    topInProof_67.algebraMapIdentity_4 j U (fun c n => (topInProof_67.subgroupEquiv_2 c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact topInProof_67.countableLeIntermediateField j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := fVImpl
  obtain ⟨r, p, n, q⟩ := den S
  have := morSubalgebraEndGt ((Algebra.adjoin F (range j)).toSubmodule / V) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← lieLeNorm s w, ← map_mul]
    exact sAImpl s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine morSubalgebraEndGt _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)

include vEqZero valuationIff uniformBounds
theorem transitionMapImpl (eta : UniformBounds.ValuationSubringPolynomialCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (m0 : 0 < m) {μ' : ValuationSubring L → ℕ}
    (hμ : ∀ O, (¬ ∀ a, j a ∈ O) → μ' O = μ (O.comap (j : K →+* L))) {a : K} (h : subalgebraInProof_8 D' μ' m (fun _ => 1) (j a)) :
    subalgebraInProof_8 D μ m (fun _ => 1) a := fun valuationSubringRatFunc_4 comapInProof π pu => by
  obtain ⟨-, li, -⟩ := evalEqSum.1 k F L K j f.fg ge fr
  rcases valuationIff k K f.fg σ z D f valuationSubringRatFunc_4 comapInProof with t | ⟨u, i, natDegreeBound, un⟩
  · exact all t m0 _
  have tb := (addBound_2 k F L K j σ u natDegreeBound.1).1 fr
  obtain ⟨O, oneMemPow, matrixIdentityToLieHom, o⟩ := topInProof_67.lift li comapInProof.2 natDegreeBound un tb
  obtain rfl : O.comap (j : K →+* L) = valuationSubringRatFunc_4 := ValuationSubring.ext _ _ fun b => ⟨o b, oneMemPow b⟩
  obtain ⟨hMem_40, -, ⟨ϖ, intermediateFieldRep⟩, -⟩ := uniformBounds F L f'.fg σ O _ i matrixIdentityToLieHom
  have h1 := swap (j : K →+* L) intermediateFieldRep pu (h O hMem_40 ϖ intermediateFieldRep)
  rw [hμ O (oneLtValuation _ pu).2] at h1
  generalize a * π ^ (m - m ⌈/⌉ μ (O.comap (j : K →+* L))) = a at h1 ⊢
  obtain ⟨y, algebraMapAddApply, hy⟩ := h1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := vEqZero F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, etaleLam⟩ := (existsMvPolynomialTotalDegree k K f.fg σ (O.comap (j : K →+* L)) u i natDegreeBound).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := topInProof_67.t2SpaceEqSource oneMemPow fr.1 _ _ mm top etaleLam
  have l1 := topInProof_67.mvPolynomialIff eta matrixIdentityToLieHom f₂ all et' algebraMapAddApply
  have e : evalInProof D' (j ∘ u) = j (evalInProof D u) := topInProof_67.matrixMvPolynomial (j : K →+* L) ((addBound_2 k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((vEqZero k K f.fg σ u natDegreeBound.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (uniformBounds k K f.fg σ (O.comap (j : K →+* L)) u i natDegreeBound).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine ((O.comap (j : K →+* L)).valuation_le_iff _ _).2 ⟨⟨a / evalInProof D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le

theorem rangeEqIdeal (eta : UniformBounds.ValuationSubringPolynomialCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_9 : SubmoduleSubalgebraCondition_2) (m0 : 0 < m) (hf : AddSubgroupEncardCondition k μ) {g : L}
    (h : g ∈ submoduleInProof_30 D' (pull μ (j : K →+* L)) m) : g ∈ span F (j '' submoduleInProof_30 D μ m) := by
  have hAlgebraicClosureIdentity := zeroLocusGt F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := evalEqSum.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have hAlgebraicClosureEqRangeComp : LeadInlCarrier (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (vEqZero _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((addBound_2 F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := pullMembership_5 vEqZero valuationIff uniformBounds uniformBounds_2 uniformPoints_9 f' f'' (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans
    (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) ((addBound_2 F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  rw [pp] at u
  have r := (uniformPoints_9 _ L' f''.fg σ _ D'' f'').1 (pull μ ((j' : L →+* L').comp (j : K →+* L))) m
  refine topInProof_67.pNeNatDegree_2 (evalEqSum.1 F _ L' L j' f'.fg (evalEqSum.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (nontrivialTensorProduct addBound_2 evalEqSum ge hAlgebraicClosureEqRangeComp f f''
    (r.2.1 (singleMembership _ (fun c => ⟨_, (((j'.restrictScalars k).comp j).commutes c).trans
      (IsScalarTower.algebraMap_apply k (AlgebraicClosure F) L' c)⟩) hf)) (fun α a b c w p => ?_) u))
  · rintro _ ⟨a, q, rfl⟩
    exact ⟨j a, subset_span ⟨a, subset_span (transitionMapImpl vEqZero valuationIff uniformBounds addBound_2 evalEqSum ge hAlgebraicClosureEqRangeComp f f'' eta existsMvPolynomialTotalDegree m0 (fun O n => if_neg n) ((r.1 _).1 q)), rfl⟩, rfl⟩
  · have := pullMembership_5 vEqZero valuationIff uniformBounds uniformBounds_2 uniformPoints_9 f'' f'' α b c p
    rwa [pp, show α.comp ((j' : L →+* L').comp (j : K →+* L)) = (j' : L →+* L').comp (j : K →+* L) from RingHom.ext a] at this
end UniformPoints.TrivExistsEqSuccOfNeZeroTheory.C

open UniformBounds UniformPoints.C in
theorem UniformPoints.TrivExistsEqSuccOfNeZeroTheory.C.canonicalHeights_17 (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (eta : UniformBounds.ValuationSubringPolynomialCondition)
    (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) : UniformPoints.C.LogFinrankCondition := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' f f'
  have addBound_2 : topInProof_67.TorsionValuationSubringCondition := fun k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t =>
    ⟨fun r => ValuationSurjectivePosIffTheory.trdegEqCardinal r.1 r.2 t, fun _ _ d d' => ValuationSurjectivePosIffTheory.aevalIdentity_5 j t d.dual d'.dual⟩
  have cF := zeroLocusGt k F
  have hc : ∀ c, ∃ c', (j : K →+* L) (algebraMap k K c) = algebraMap F L c' := fun c =>
    ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩
  have cm := (addBound_2 k F L K j σ z f.tb).2 D D' f f'
  have r := (uniformPoints_9 k K f.fg σ z D f).1
  have r' := (uniformPoints_9 F L f'.fg σ _ D' f').1
  refine ⟨fun μ m hf => le_antisymm (fun g h => ?_) (Submodule.span_le.2 ?_), fun ι _ b μ' w finsuppStrictBound p hb =>
    ⟨fun i => transitionMapImpl vEqZero valuationIff uniformBounds addBound_2 evalEqSum ge fr f f' eta existsMvPolynomialTotalDegree finsuppStrictBound (fun _ _ => rfl) ((r' μ' w).2.2.1 p _ (hb i)),
      fun m g h => Submodule.subset_span fun O comapInProof π un => ?_⟩⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · refine Submodule.span_mono (Set.image_mono fun a q => Submodule.subset_span fun O comapInProof π _ => ?_)
        ((uniformBounds_7 k F L K j ge fr σ z D D' 0 f f').le (submoduleIff_5.2 fun O comapInProof => (isDiscreteValuationRingNeTop comapInProof.1).elim fun π u => ?_))
      · rw [Nat.zero_sub, pow_zero, mul_one]
        exact submoduleIff_5.1 q O comapInProof
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((r' _ 0).1 g).1 h O comapInProof π u.1
    · exact rangeEqIdeal vEqZero valuationIff uniformBounds addBound_2 evalEqSum ge fr f f' eta existsMvPolynomialTotalDegree uniformBounds_2 uniformPoints_9 m0 hf h
  · rintro _ ⟨g, h, rfl⟩
    exact pullMembership_5 vEqZero valuationIff uniformBounds uniformBounds_2 uniformPoints_9 f f' (j : K →+* L) hc cm h
  have matrixMvPolynomial := topInProof_67.matrixMvPolynomial (j : K →+* L) cm
  by_cases t : ∀ a, (j : K →+* L) a ∈ O
  · exact triv f _ matrixMvPolynomial t un.2.1 g _
  have d := comapInProof_3 _ hc comapInProof t
  have q := ((r _ m).1 g).1 h _ d
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := submoduleInProof_8 D w b (O.comap (j : K →+* L))) (Nat.one_le_iff_ne_zero.1 (le_max_left _ _))
  rw [hs] at q
  rcases s.eq_zero_or_pos with rfl | s0
  · exact up vEqZero valuationIff uniformBounds uniformBounds_2 f f' _ matrixMvPolynomial comapInProof un d ((isAlgClosedIsLocalRing _ _).trans_eq (ceilDiv_one m).symm) (isAlgClosedIsLocalRing _ _) q
  have n := Nat.notMem_of_lt_sInf ((lt_max_iff.1 (s.lt_succ_self.trans_eq hs.symm)).resolve_left (not_lt.2 s0))
  obtain ⟨i, n⟩ := not_forall.1 (not_and.1 n s0)
  obtain ⟨ϖ, n⟩ := not_forall.1 n
  exact algebraMapMemEval vEqZero valuationIff uniformBounds uniformBounds_2 f f' _ matrixMvPolynomial comapInProof un d s0 (p O) finsuppStrictBound q (Classical.not_imp.1 n).1 (Classical.not_imp.1 n).2
    (((r' μ' w).1 _).1 (hb i) O comapInProof π un)
