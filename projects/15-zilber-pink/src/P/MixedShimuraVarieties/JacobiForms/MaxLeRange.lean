import P.MixedShimuraVarieties.MixedLieSubalgebras.MvPolynomialEqEval

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

theorem overMonomial {σ : Type} (K : Subfield ℂ) (β : σ →₀ ℕ) : Over K (monomial β 1) :=
  specIff.2 ⟨monomial β 1, by simp⟩
theorem bindMonomialSubset {A κ ι : Type} (θ : A → κ → ℂ) {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) (K : Subfield ℂ) :
    F.mvPolynomialIsHomogeneous_3 (fun T => optionEquivLeftEqZero α (θ T)) K ⊆ F.mvPolynomialIsHomogeneous_3 θ K := by
  rintro _ ⟨k, P, a, b, rfl⟩
  exact ⟨_, bind₁ (fun i => monomial (α i) 1) P, a.aeval _ fun i => isHomogeneous_monomial _ (h i),
    overBind b _ fun i => overMonomial K _, funext fun T => by simp only [evalIdentity_8, evalEqMul, one_mul]; rfl⟩
theorem kMembership_5 {κ ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {K : Subfield ℂ} {x : κ → ℂ}
    (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) : optionEquivLeftEqZero α x i / optionEquivLeftEqZero α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [invNeZeroDivEqInvMul_2 (powNeZeroDegreeIdentity h (x := fun k => x k / x c) ⟨x c, hc, funext fun k => (mul_div_cancel₀ _ hc).symm⟩)]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
theorem degreeEqN (D : distLeAdd g r M 𝔲) : ∃ N, ∀ i, degree (D.α i) = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
open Classical in
theorem coeffEqEval {H ι : Type} [Monoid H] (s : Finset ι) (a : ι → ℂ) (ψ : ι → H →* ℂ) (h : ∀ x, ∑ i ∈ s, a i * ψ i x = 0)
    (f) (hf : f ∈ s.image ψ) : ∑ i ∈ s with ψ i = f, a i = 0 :=
  linearIndependent_iff'.1 (linearIndependent_monoidHom H ℂ) _ (fun f => ∑ i ∈ s with ψ i = f, a i) (funext fun x => by
    rw [Finset.sum_apply, Pi.zero_apply, ← h x, ← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem ψ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]) f hf
def maxLeRange (𝔲 : Sub r) (β : elimAddCases g r M →₀ ℕ) : Multiplicative (submoduleMatrix_6 ℂ 𝔲) →* ℂ where
  toFun S := ex (powBoundInProof_16 β S.toAdd.1)
  map_one' := (congrArg ex (map_zero _)).trans oneIdentity
  map_mul' _ _ := (congrArg ex (map_add _ _ _)).trans (addEqMul _ _)
theorem degreeIffExpIdentity {β β' : elimAddCases g r M →₀ ℕ} (d : degree β = degree β') (h : maxLeRange 𝔲 β = maxLeRange 𝔲 β') : DegreeSumCondition 𝔲 β β' :=
  degreeIff_5.2 ⟨d, fun S m => by_contra fun n => by
    obtain ⟨k, hk⟩ := expIdentity_7 (DFunLike.congr_fun h (.ofAdd ⟨_, Submodule.subset_span
      ⟨_, 𝔲.smul_mem (mvPolynomialEqEval_3 β S - mvPolynomialEqEval_3 β' S)⁻¹ m, rfl⟩⟩))
    simp only [toAdd_ofAdd, powBoundIdentity_4, ← linearMapCompApplyEq, map_smul, smul_eq_mul] at hk
    rw [← Rat.cast_sub, ← sub_div, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 n)] at hk
    have : (1 : ℚ) = 2 * k := by
      have : (1 / 2 : ℚ) = k := by exact_mod_cast hk
      linarith
    norm_cast at this
    omega⟩
theorem rEqZero_11 {σ τ : Type} {K : Subfield ℂ} {b : σ → ℂ} (hb : AlgebraicIndependent K b) {R : MvPolynomial (τ ⊕ σ) ℂ}
    (o : Over K R) (h : ∀ t : τ → ℂ, (∀ i, t i ≠ 0) → eval (Sum.elim t b) R = 0) : R = 0 := by
  obtain ⟨Q, rfl⟩ := specIff.1 o
  let Φ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ (MvPolynomial σ K) :=
    eval₂Hom (RingHom.comp C C) (Sum.elim X fun i => C (X i))
  have e1 : (eval₂Hom (rename (R := K) Sum.inr).toRingHom fun i => X (Sum.inl i)).comp Φ = RingHom.id _ :=
    ringHom_ext (fun a => by simp [Φ]) (by rintro (i | i) <;> simp [Φ])
  have e2 : ∀ t, ((eval t).comp (map (aeval b).toRingHom)).comp Φ = (eval (Sum.elim t b)).comp (map K.subtype) :=
    fun t => ringHom_ext (fun a => by simp [Φ]; rfl) (by rintro (i | i) <;> simp [Φ])
  have : Φ Q = 0 := map_injective (aeval b).toRingHom hb (by
    rw [map_zero]
    exact funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun t ht =>
      (RingHom.congr_fun (e2 t) Q).trans ((h t fun i => ht i trivial).trans (map_zero _).symm))
  rw [show Q = 0 from (RingHom.congr_fun e1 Q).symm.trans (by rw [RingHom.comp_apply, this, map_zero]), map_zero]
theorem degreeDistinct_2 {κ ι : Type} [Fintype ι] (A B : ι → κ →₀ ℕ) (h : ∀ i, degree (A i) = degree (B i)) :
    ∃ (α : Option ι → κ →₀ ℕ) (N : ℕ), (∀ i, degree (α i) = N) ∧ ∀ x, (∀ i, finsuppAntidiagIffDegree x (B i) ≠ 0) →
      optionEquivLeftEqZero α x none ≠ 0 ∧ ∀ i, optionEquivLeftEqZero α x (some i) / optionEquivLeftEqZero α x none = finsuppAntidiagIffDegree x (A i) / finsuppAntidiagIffDegree x (B i) := by
  classical
  refine ⟨fun o => o.elim (∑ i, B i) fun i => A i + ∑ j ∈ Finset.univ.erase i, B j, degree (∑ i, B i), ?_, fun x n =>
    ⟨(sumEqProd_2 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩⟩
  · rintro (_ | i)
    · rfl
    · change degree (_ + _) = _
      rw [map_add, h, ← map_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · change finsuppAntidiagIffDegree x (_ + _) / finsuppAntidiagIffDegree x (∑ i, B i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), addEqMul_7, addEqMul_7,
      mul_div_mul_right _ _ ((sumEqProd_2 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i))]
theorem algebraicNumbersEqN (hR : ratFuncAlgebraicClosure) (K : Subfield ℂ) {n : ℕ} {y : Option (Fin n) → ℂ} (h : y none = 1) : finrankLeMinpoly K y ≤ n := by
  have c : y none ≠ 0 := h ▸ one_ne_zero
  have y0Impl : y ≠ 0 := fun e => c (congrFun e _)
  obtain ⟨j, hj⟩ := ((hR _ _ K y y y0Impl y0Impl).1 none c _).1 le_rfl
  simpa [Nat.lt_succ_iff] using Fintype.card_lt_of_injective_of_notMem j (fun a b e => hj.injective (by simp only [e]))
    (b := none) fun ⟨i, e⟩ => hj.transcendental i (by simpa only [e, div_self c] using isAlgebraic_one)

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b1Impl : B1Impl)
include G b1Impl in
theorem algebraicNumbers_11 {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯) (b : OffMonoBaseVarTData g r M 𝒯) (commuteRefl : ValuationConditionLieCondition)
    (D : distLeAdd g r M 𝔲) {W : Set (Pt (g + r))} (h : ∀ T ∈ W, ∃ 𝔥, IntegralIdentityLogCondition 𝔥 T ∧ submoduleSubmodule 𝔥 T ⊆ W) : F.MvPolynomialIsHomogeneousCondition_9 D.θ F.AlgebraicNumbersImpl W := by
  obtain ⟨N, hN⟩ := degreeEqN D
  refine algebraicNumbers_5 G.f.subgroupInProof_21 (fun i T a => (h T a).elim fun _ a => (matrixGt_41 b1Impl a.1.1 _).continuousAt.continuousWithinAt)
    (fun T a => (h T a).elim fun _ a => D.evalIffFilter a.1.1) fun T a => ?_
  obtain ⟨𝔥, a, s⟩ := h T a
  refine closure_mono (fun x m => ?_) (commuteRefl g r M c 𝒯 hg 𝔥 T a)
  exact ⟨s m.1, kMembership_5 hN (finsuppSupportedIUnionNe b m.1.1) m.2⟩

include G l k b1Impl in
theorem algebraicNumbersAlgebraicNumbers (submoduleInProof_8 : MBImpl) (commuteRefl : ValuationConditionLieCondition) : SubringMonomialIsOfFinAdCondition := by
  intro g r M c 𝒯 hg 𝔲 D
  classical
  have b := submoduleInProof_8 g r M c 𝒯 hg
  obtain ⟨N, hN⟩ := degreeEqN D
  have d0 : F.MvPolynomialIsHomogeneousCondition_9 D.θ F.AlgebraicNumbersImpl (detEqUniv g r) :=
    algebraicNumbers_11 G b1Impl hg b commuteRefl D fun T h => ⟨_, ((l.extInProof_3 g r).2.2 T h).1, fun _ a => a.1⟩
  have pu : ∀ T ∈ detEqUniv g r, ∀ x ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) T, IdealIndRenameBindData (D.θ T) (D.θ x) := fun T h x a =>
    (D.sep T h x a.1).2 (xMembership _ a)
  refine ⟨d0, fun K => ⟨bindMonomialSubset _ hN K, fun W => ⟨?_, ?_⟩, fun T hT => ?_⟩, fun γ hγ => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    exact ⟨⟨𝒮, s.trans (bindMonomialSubset _ hN K), rfl⟩, fun T h x a =>
      ⟨a.1, fun f m => (evalIff_2 (s m) (pu T h.1 x a)).2 (h.2 f m)⟩⟩
  · rintro ⟨⟨𝒮, s, e⟩, st⟩
    refine ⟨{f ∈ F.mvPolynomialIsHomogeneous_3 D.θ K | ∀ x ∈ W, f x = 0}, fun _ h => h.1, Set.Subset.antisymm
      (fun x h => ⟨(e.le h).1, fun f a => a.2 x h⟩) fun x h => e.ge ⟨h.1, fun f hf => ?_⟩⟩
    obtain ⟨m, P, hP, o, rfl⟩ := s hf
    have ev : ∀ y, eval y P = ∑ β ∈ P.support, P.coeff β * finsuppAntidiagIffDegree y β := fun y => eval_eq _ _
    have derivationSubmodule : ∀ β ∈ P.support, degree β = m := fun β a => by_contra fun n => mem_support_iff.1 a (hP.coeff_eq_zero n)
    refine (ev _).trans ((Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem (maxLeRange 𝔲)) _).symm.trans
      (Finset.sum_eq_zero fun f memSupportIffCoeffSum => ?_))
    obtain ⟨δ, n, n0, hj⟩ := D.gen x h.1 (P.support.filter fun β => maxLeRange 𝔲 β = f) fun β a β' a' =>
      degreeIffExpIdentity ((derivationSubmodule _ (Finset.mem_filter.1 a).1).trans (derivationSubmodule _ (Finset.mem_filter.1 a').1).symm)
        ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 a').2.symm)
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.evalIffFilter h.1)
    have : Nonempty (Fin D.n) := ⟨i₀⟩
    choose! j hj using hj
    have e1 : ∀ y, eval (D.θ y) (∑ β ∈ P.support with maxLeRange 𝔲 β = f, C (P.coeff β) * ∏ i, X (j β i)) =
        (∑ β ∈ P.support with maxLeRange 𝔲 β = f, P.coeff β * finsuppAntidiagIffDegree (co M y) β) * finsuppAntidiagIffDegree (co M y) δ := fun y => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β a => ?_
      rw [mul_assoc, ← addEqMul_7, hj β a, sumEqProd_2, map_mul, eval_C, map_prod]
      simp only [eval_X]; rfl
    refine (mul_eq_zero.1 ((e1 x).symm.trans (h.2 _ ⟨⟨n, _, IsHomogeneous.sum _ _ _ fun β _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (j β i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _) _,
      specIff.2 ⟨∑ β ∈ P.support with maxLeRange 𝔲 β = f, C ⟨P.coeff β, o β⟩ * ∏ i, X (j β i), by simp⟩, rfl⟩,
      fun y hy => (e1 y).trans (mul_eq_zero_of_left (coeffEqEval _ _ _ (fun S => ?_) f memSupportIffCoeffSum) _)⟩))).resolve_right (supportIff_2.2 n0)
    rw [← (e.le (st y hy ((submoduleSubmoduleEqSubmodule l D.symm (e.le hy).1).ge ⟨_, S.toAdd.2, rfl⟩))).2 _ hf, ev]
    exact Finset.sum_congr rfl fun β _ => by
      rw [distBoundEqPowBound l b1Impl (e.le hy).1 (isSymmInProof_3 D.symm S.toAdd.2), mul_assoc, mul_comm (finsuppAntidiagIffDegree _ _)]; rfl
  · have x0 := finsuppSupportedIUnionNe b hT
    have t0 := D.evalIffFilter hT
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 t0
    choose cc hcc using (b.off T hT).2
    obtain ⟨Z, hZImpl⟩ := existsMatrixMulVecMulVec D.symm cc
    replace hZImpl := hZImpl T hT hcc
    have up : finrankLeMinpoly K (co M T) ≤ finrankLeMinpoly K (D.θ T) + Module.finrank ℚ 𝔲 := by
      let y : Option _ → ℂ := fun o => o.elim 1 fun i => finsuppAntidiagIffDegree (co M T) (Z.β i) / finsuppAntidiagIffDegree (co M T) (Z.β' i)
      have := (unfoldAlgebraicIndependentLe k.hRK (x := y) (fun e => one_ne_zero (congrFun e none)) x0 (zeroLocusGtEval D Z hZImpl le_sup_left
        fun i => (div_one (y (some i))).subst (motive := (· ∈ detIdentity_2 (detIdentity_2 K (D.θ T)) y)) (detIdentityMembership _ y none (some i)))).trans
          (algebraicNumbersEqN k.hRK (detIdentity_2 K (D.θ T)) rfl)
      have := (k.hRK _ _ K _ _ t0 x0).2.1
      omega
    refine ⟨unfoldAlgebraicIndependentLe k.hRK x0 t0 fun i j => isAlgebraicIffAlgebraicClosure (kMembership_5 hN x0 (detIdentityMembership K _) i j), up, fun a =>
      eq_of_forall_le_iff fun n => ((((G.f.binaryPolynomial _ _ _ _ _ D.model).2 d0 K a T hT).2 c₀ hc).2 n).trans
        ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc n).symm, fun s => up.antisymm ?_⟩
    obtain ⟨j, hj⟩ := ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc _).1 le_rfl
    obtain ⟨α, n, hn, hα⟩ := degreeDistinct_2 (Sum.elim Z.β fun i => D.α (j i)) (Sum.elim Z.β' fun _ => D.α c₀) (by
      rintro (i | i)
      exacts [Z.deg i, (D.hom _ _).1])
    have a0 := (hα (co M T) (by rintro (i | i); exacts [(hZImpl.2 i).2, hc])).1
    have y0Impl : optionEquivLeftEqZero α (co M T) ≠ 0 := fun e => a0 (congrFun e _)
    obtain ⟨S, h1, h2⟩ := powBoundIdentity_7 Z
    rw [add_comm]
    refine (((k.hRK _ _ K _ _ y0Impl y0Impl).1 none a0 _).2 ⟨fun i => some (finSumFinEquiv.symm i),
      AlgebraicIndependent.comp (x := fun i => optionEquivLeftEqZero α (co M T) (some i) / optionEquivLeftEqZero α (co M T) none)
        (aEqZero_3.2 fun R o e => rEqZero_11 hj o fun t ht => ?_) _ finSumFinEquiv.symm.injective⟩).trans
      (unfoldAlgebraicIndependentLe k.hRK x0 y0Impl fun i j => isAlgebraicIffAlgebraicClosure (kMembership_5 hn x0 (detIdentityMembership K _) i j))
    choose a ha using fun i => (⟨_, logEqZ (div_ne_zero (ht i) (div_ne_zero (hZImpl.2 i).1 (hZImpl.2 i).2))⟩ : ∃ a, ex a = _)
    have m := (h1 _).2 ⟨a, rfl⟩
    have matrixInProof_8 := distBoundEqPowBound (M := M) l b1Impl hT (isSymmInProof_3 D.symm m)
    have w := (submoduleSubmoduleEqSubmodule l D.symm hT).ge ⟨_, m, rfl⟩
    obtain ⟨a1, a2⟩ := hα (co M (T + distBound_6 g (∑ j, a j • S j))) (by
      rintro (i | i) <;> rw [matrixInProof_8]
      exacts [mul_ne_zero (valueNeZero _) (hZImpl.2 i).2, mul_ne_zero (valueNeZero _) hc])
    rw [← evalEqZero_38 (X := detEqUniv g r) (θ := fun x => optionEquivLeftEqZero α (co M x)) ⟨w.1, fun f h => (s w).2 f (bindMonomialSubset _ hn K h)⟩
      a1 some o e]
    congr 2
    funext i
    refine .symm ((a2 i).trans ?_)
    rcases i with i | i
    · rw [Sum.elim_inl, Sum.elim_inl, matrixInProof_8, matrixInProof_8, h2, add_comm, addEqMul, mul_assoc, mul_div_mul_left _ _ (valueNeZero _),
        mul_div_assoc, ha]
      exact div_mul_cancel₀ _ (div_ne_zero (hZImpl.2 i).1 (hZImpl.2 i).2)
    · exact invNeZeroDivEqInvMul_2 (pu T hT _ w) _ _
  · have fwd : ∀ γ, baseVarInProof γ → ∀ f ∈ D.isHomogeneousIdentity, ∃ f' ∈ D.isHomogeneousIdentity, ∀ T ∈ detEqUniv g r, f T = 0 ↔ f' (arithmeticActionImpl γ.1 T) = 0 := by
      rintro γ hγ _ ⟨m, P, hP, -, rfl⟩
      obtain ⟨e, e0, h⟩ := b.mono
      obtain ⟨π, ζ, h1, h2, h3⟩ := h γ hγ
      choose ι hι using D.perm (π none)
      refine ⟨_, ⟨_, bind₁ (fun i => C (finsuppAntidiagIffDegree ζ (D.α i))⁻¹ * X (ι i)) P, hP.aeval _ fun i => isHomogeneous_C_mul_X _ _,
        fun _ => trivial, rfl⟩, fun T hT => ?_⟩
      obtain ⟨s, -, hs⟩ := h3 T hT
      have s0 : s ≠ 0 := fun z => finsuppSupportedIUnionNe b (arithmeticActionMembership G l hγ hT) (funext fun i => by
        simpa [z] using hs (i.1, (π i.1).symm i.2))
      have : (fun i => eval (D.θ (arithmeticActionImpl γ.1 T)) (C (finsuppAntidiagIffDegree ζ (D.α i))⁻¹ * X (ι i))) = s ^ N • D.θ T := funext fun i => by
        rw [map_mul, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (supportIff_2.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
        change finsuppAntidiagIffDegree _ _ = _ * (_ * finsuppAntidiagIffDegree _ _)
        rw [hι, mapDomainIdentity, ← hN i, ← degreeIdentity_5, ← mulIdentity_147]
        congr 1
        funext k
        rw [← h2 k.1]
        exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
      simp only [evalIdentity_8, this, mvPolynomialIdentity_2 hP]
      simp [s0]
    refine ⟨fun T T' h => ⟨h.1, h.2 ▸ arithmeticActionMembership G l hγ h.1⟩, fun T h => ⟨_, h, rfl⟩, fun T h =>
      ⟨_, arithmeticActionMembership G l (baseVarInProof_3 l hγ) h, by simpa using (arithmeticActionIdentity_2 G l (baseVarInProof_3 l hγ) h).symm⟩, fun f h =>
        (fwd γ hγ f h).imp fun f' a => ⟨a.1, fun T T' h => h.2 ▸ a.2 T h.1⟩, fun f h =>
        (fwd _ (baseVarInProof_3 l hγ) f h).imp fun f' a => ⟨a.1, fun T T' h => ?_⟩⟩
    rw [h.2, a.2 _ (arithmeticActionMembership G l hγ h.1), arithmeticActionIdentity_2 G l hγ h.1]

end OptimalSubvarieties.C
