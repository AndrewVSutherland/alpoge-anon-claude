import P.TranscendenceValuations.TranscendenceBasisExistence.GeneralPositionUniformBounds
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.TranscendenceBasisExistence.SumAlgEquivAlgebraicIndepOn
set_option autoImplicit false

noncomputable section
namespace UniformPoints.MapEvalPushNegTheory.Y
open MvPolynomial Set IntermediateField GT UniformBounds

theorem lift' {k L S ι : Type} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S] (x : ι → L) (top : adjoin k (range x) = ⊤) (w : ι → S)
    (h : ∀ P : MvPolynomial ι k, aeval w P = 0 ↔ aeval x P = 0) : ∃ g : L →ₐ[k] S, ∀ m, g (x m) = w m := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let f : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) := (aeval x).codRestrict _ fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have hf : Function.Surjective f := fun ⟨a, m⟩ => by
    rw [Algebra.adjoin_range_eq_range_aeval] at m
    obtain ⟨P, rfl⟩ := m
    exact ⟨P, rfl⟩
  have ap := AlgHom.liftOfSurjective_apply f hf (aeval w) fun P m => (h P).2 (congrArg Subtype.val m)
  have inj : Function.Injective (AlgHom.liftOfSurjective f hf (aeval w) fun P m => (h P).2 (congrArg Subtype.val m)) :=
    (injective_iff_map_eq_zero _).2 fun a z => by
      obtain ⟨P, rfl⟩ := hf a
      exact Subtype.ext ((h P).1 (ap P ▸ z))
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let j : adjoin k (range x) →ₐ[k] S := IsFractionRing.liftAlgHom inj
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have hj : ∀ m, j ⟨x m, subset_adjoin k _ ⟨m, rfl⟩⟩ = w m := fun m => by
    have e : (⟨x m, subset_adjoin k _ ⟨m, rfl⟩⟩ : adjoin k (range x)) = algebraMap (Algebra.adjoin k (range x)) _ (f (X m)) := Subtype.ext (aeval_X x m).symm
    rw [e, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact (ap _).trans (aeval_X _ _)
  exact ⟨j.comp ((IntermediateField.equivOfEq top.symm).toAlgHom.comp IntermediateField.topEquiv.symm.toAlgHom), fun m => hj m⟩

theorem evalEqZero_7 {L : Type} [Field L] {O : ValuationSubring L} (f : Polynomial L) (n : ℕ) (hn : f.natDegree ≤ n) (hc : ∀ i, f.coeff i ∈ O) (h1 : O.valuation (f.coeff n) = 1) {z : L}
    (hz : f.eval z = 0) : z ∈ O := by
  by_contra nz
  have z0 : z ≠ 0 := fun e => nz (e ▸ O.zero_mem)
  have v : O.valuation z⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 z0))]
    exact not_le.1 fun l => nz ((O.valuation_le_one_iff _).1 l)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.sum_range_succ] at hz
  have e : f.coeff n = -∑ i ∈ Finset.range n, f.coeff i * z⁻¹ ^ (n - i) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    have := congrArg (· * z⁻¹ ^ n) hz
    simp only [zero_mul, add_mul, Finset.sum_mul] at this
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ z0, one_pow, mul_one] at this
    rw [← this]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    have l := (Finset.mem_range.1 hi).le
    rw [mul_assoc, ← Nat.sub_add_cancel l, pow_add z⁻¹, Nat.add_sub_cancel, mul_left_comm (z ^ i), mul_comm (z ^ i), ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one]
  refine (lt_irrefl (1 : O.ValueGroup)) ?_
  rw [e, Valuation.map_neg] at h1
  refine h1.symm.trans_lt (Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_)
  rw [mul_comm]
  refine IntermediateFieldAllSubringXData.small ?_ (hc i)
  rw [map_pow]
  exact pow_lt_one₀ zero_le' v (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))

theorem generalType_8 (sub : GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : SubringContainsSpecialLinear_2) {k F' L' S N π : Type} [Field k] [CharZero k] [Field F'] [Field L'] [Field S] [Field N] [Algebra k F'] [Algebra F' L'] [Algebra k L']
    [IsScalarTower k F' L'] [Algebra k S] [Algebra N S] (p : π → F') (adjoinRange_34 : adjoin k (range p) = ⊤) (g : L' →ₐ[k] S) (hk : ∀ c : k, IsAlgebraic N (algebraMap k S c))
    (hp : ∀ l, IsAlgebraic N (g (algebraMap F' L' (p l)))) (fg : IntermediateFieldCharZeroCondition N S) (al : Algebra.IsAlgebraic (adjoin N (range g)) S) (gt : GeneralType F' L') : GeneralType N S := by
  have := zeroLocusGt k F'
  have := zeroLocusGt k S
  have : CharZero N := ((algebraMap N S).charZero_iff (algebraMap N S).injective).2 inferInstance
  letI : Algebra F' S := (g.toRingHom.comp (algebraMap F' L')).toAlgebra
  let g' : L' →ₐ[F'] S := { g.toRingHom with commutes' := fun _ => rfl }
  let M : IntermediateField F' S := adjoin F' (range (algebraMap N S))
  letI : Algebra N M := ((algebraMap N S).codRestrict M fun c => subset_adjoin F' _ ⟨c, rfl⟩).toAlgebra
  haveI : IsScalarTower N M S := .of_algebraMap_eq fun _ => rfl
  have le : M.toSubfield ≤ (algebraicClosure N S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 (union_subset ?_ (range_subset_iff.2 fun c => (algebraicClosure N S).algebraMap_mem c))
    have : (adjoin k (range p)).toSubfield ≤ (algebraicClosure N S).toSubfield.comap (algebraMap F' S) := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (union_subset (range_subset_iff.2 fun c => mem_algebraicClosure_iff.2 ?_) (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (hp l)))
      have e : algebraMap F' S (algebraMap k F' c) = algebraMap k S c := (congrArg g (IsScalarTower.algebraMap_apply k F' L' c).symm).trans (g.commutes c)
      exact e ▸ hk c
    exact range_subset_iff.2 fun c => this (adjoinRange_34 ▸ mem_top : c ∈ adjoin k (range p))
  have elimInProof_8 : Algebra.IsAlgebraic N M := ⟨fun x => (isAlgebraic_algebraMap_iff (A := S) (algebraMap M S).injective).1 (mem_algebraicClosure_iff.1 (le x.2))⟩
  have a1 : GeneralType M S := sub F' M S L' g' gt (IntermediateFieldAllSubringXData.intermediateFieldInProof_45 fg) ⟨fun x => IntermediateFieldAllSubringXData.up (A := adjoin N (range g)) (adjoin M (range g')) (fun a =>
    (adjoin_le_iff (T := (adjoin M (range g')).restrictScalars N)).2 (fun y hy => subset_adjoin M _ hy) a.2) (al.isAlgebraic x)⟩
  refine totalDegreeIffEval N M S S (AlgHom.id N S) fg ⟨top_unique fun x _ => subset_adjoin M _ ⟨x, rfl⟩, ?_⟩ a1
  have z : Algebra.trdeg N M = 0 := by
    first
    | exact Algebra.trdeg_eq_zero_iff.2 elimInProof_8
    | exact trdeg_eq_zero_iff.2 elimInProof_8
    | exact Algebra.trdeg_eq_zero
    | exact trdeg_eq_zero
  rw [← trdeg_add_eq N M (A := S), z, zero_add]
end UniformPoints.MapEvalPushNegTheory.Y
end

noncomputable section
namespace UniformPoints.MapEvalPushNegTheory.Y
open MvPolynomial Set IntermediateField UniformBounds

theorem valuationLtOne_25 {k F F' π : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Finite π] (k₂ : IntermediateField k F) (η : π → F) (p : π → F')
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0)
    (h2 : ∀ c ∈ k₂, ∃ r s : MvPolynomial π k, aeval p s ≠ 0 ∧ c * aeval η s = aeval η r)
    (ne : ∃ P : MvPolynomial π k, aeval p P = 0 ∧ aeval η P ≠ 0) :
    ∃ (A : Subalgebra k₂ F) (a : F), A.FG ∧ a ∈ A ∧ a ≠ 0 ∧ a⁻¹ ∉ A ∧ ∀ O : ValuationSubring F, (A : Set F) ⊆ O → O.valuation a < 1 →
      (∀ l, η l ∈ O) ∧ ∀ P : MvPolynomial π k, aeval p P = 0 → O.valuation (aeval η P) < 1 := by
  classical
  have singleIdentity : ∀ P : MvPolynomial π k, aeval (algebraMap F' (AlgebraicClosure F') ∘ p) P = algebraMap F' (AlgebraicClosure F') (aeval p P) := fun P => aeval_algebraMap_apply _ _ _
  have H := fun P m => (singleIdentity P).trans (by rw [h0 P (congrArg Subtype.val (m : (aeval η : _ →ₐ[k] F).rangeRestrict P = 0)), map_zero])
  obtain ⟨V, l, φ, e, z⟩ := ValuationHeightToolkit.valuationIff_8 (aeval η : _ →ₐ[k] F).range.toSubring
    (AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) (aeval (algebraMap F' (AlgebraicClosure F') ∘ p)) H).toRingHom
  have rangeIff_2 : ∀ P : MvPolynomial π k, aeval η P ∈ V := fun P => l (⟨P, rfl⟩ : aeval η P ∈ (aeval η : _ →ₐ[k] F).range)
  have key : ∀ P : MvPolynomial π k, φ ⟨aeval η P, rangeIff_2 P⟩ = algebraMap F' (AlgebraicClosure F') (aeval p P) := fun P =>
    (e ((aeval η : _ →ₐ[k] F).rangeRestrict P)).trans ((AlgHom.liftOfSurjective_apply _ _ _ H P).trans (singleIdentity P))
  have s1 : ∀ P : MvPolynomial π k, aeval p P = 0 → V.valuation (aeval η P) < 1 := fun P q => (z ⟨_, rangeIff_2 P⟩).1 ((key P).trans (by rw [q, map_zero]))
  have s2 : ∀ P : MvPolynomial π k, aeval p P ≠ 0 → V.valuation (aeval η P) = 1 := fun P q => le_antisymm ((V.valuation_le_one_iff _).2 (rangeIff_2 P))
    (not_lt.1 fun lt => q ((map_eq_zero (algebraMap F' (AlgebraicClosure F'))).1 ((key P).symm.trans ((z ⟨_, rangeIff_2 P⟩).2 lt))))
  have kV : ∀ c ∈ k₂, c ∈ V := fun c hc => by
    obtain ⟨r, s, s0, q⟩ := h2 c hc
    have := congrArg V.valuation q
    rw [map_mul, s2 s s0, mul_one] at this
    exact (V.valuation_le_one_iff _).1 (this.trans_le ((V.valuation_le_one_iff _).2 (rangeIff_2 r)))
  obtain ⟨G, hG⟩ : (RingHom.ker (aeval p : MvPolynomial π k →ₐ[k] F')).FG := IsNoetherian.noetherian _
  have mG : ∀ g ∈ G, aeval p g = 0 := fun g hg => RingHom.mem_ker.1 (hG.le (Ideal.subset_span hg))
  obtain ⟨g₁, m₁, n₁⟩ : ∃ g ∈ G, aeval η g ≠ 0 := by
    by_contra no
    push_neg at no
    obtain ⟨P, q, n⟩ := ne
    have : Ideal.span (G : Set (MvPolynomial π k)) ≤ RingHom.ker (aeval η : MvPolynomial π k →ₐ[k] F) := Ideal.span_le.2 fun g hg => RingHom.mem_ker.2 (no g hg)
    exact n (RingHom.mem_ker.1 (this (hG.ge (RingHom.mem_ker.2 q))))
  obtain ⟨g₀, m₀, valuationBound⟩ := G.exists_max_image (fun g => V.valuation (aeval η g)) ⟨g₁, m₁⟩
  have pa := (zero_lt_iff.2 ((Valuation.ne_zero_iff V.valuation).2 n₁)).trans_le (valuationBound g₁ m₁)
  have a0 := (Valuation.ne_zero_iff _).1 pa.ne'
  have mulBoundInProof := s1 g₀ (mG g₀ m₀)
  have zMod_34 := rangeIff_2 g₀
  generalize aeval η g₀ = a at valuationBound pa a0 mulBoundInProof zMod_34
  have BallEvalCondition_2 : ∀ x ∈ Algebra.adjoin k₂ (range η ∪ insert a ((fun g => aeval η g / a) '' (G : Set (MvPolynomial π k)))), x ∈ V := fun x u => by
    refine Algebra.adjoin_induction ?_ (fun x => kV x x.2) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) u
    rintro _ (⟨i, rfl⟩ | rfl | ⟨g, hg, rfl⟩)
    · simpa using rangeIff_2 (X i)
    · exact zMod_34
    · rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ pa]; exact valuationBound g hg
  refine ⟨Algebra.adjoin k₂ (range η ∪ insert a ((fun g => aeval η g / a) '' (G : Set (MvPolynomial π k)))), a,
    Subalgebra.fg_def.2 ⟨_, (finite_range η).union ((G.finite_toSet.image _).insert a), rfl⟩, Algebra.subset_adjoin (.inr (mem_insert _ _)), a0,
    fun u => mulBoundInProof.ne (IntermediateFieldAllSubringXData.detNeAlgebraMap a0 zMod_34 (BallEvalCondition_2 _ u)), fun O canInProof s' => ?_⟩
  · have hη : ∀ i, η i ∈ O := fun i => canInProof (Algebra.subset_adjoin (.inl ⟨i, rfl⟩))
    have hk : ∀ c : k, algebraMap k F c ∈ O := fun c => by
      rw [IsScalarTower.algebraMap_apply k k₂ F]
      exact canInProof (Subalgebra.algebraMap_mem _ _)
    refine ⟨hη, fun P q => ?_⟩
    have endInProof_4 : P ∈ Submodule.span (MvPolynomial π k) (G : Set (MvPolynomial π k)) := hG.ge (RingHom.mem_ker.2 q)
    refine Submodule.span_induction (p := fun P _ => O.valuation (aeval η P) < 1) (fun g hg => ?_) (by simp) (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) endInProof_4
    · have := IntermediateFieldAllSubringXData.small s' (canInProof (Algebra.subset_adjoin (.inr (mem_insert_of_mem _ ⟨g, hg, rfl⟩))))
      rwa [mul_div_cancel₀ _ a0] at this
    · rw [map_add]; exact Valuation.map_add_lt _ hx hy
    · rw [smul_eq_mul, map_mul, mul_comm]; exact IntermediateFieldAllSubringXData.small hx (IntermediateFieldAllSubringXData.evalEqMatrix hk hη c)
end UniformPoints.MapEvalPushNegTheory.Y
end

noncomputable section
namespace UniformPoints.MapEvalPushNegTheory.Y
open MvPolynomial Set IntermediateField UniformBounds

section ev
variable {A B L ν : Type} [CommRing A] [Field B] [Field L] [Algebra B L]
theorem aevalEqOptionEquivLeft {k : Type} [Field k] [Algebra k L] (ζ : ν → L) (θ : L) (Q : MvPolynomial (Option ν) k) :
    aeval (fun o : Option ν => o.elim θ ζ) Q = (optionEquivLeft k ν Q).eval₂ (aeval ζ : MvPolynomial ν k →ₐ[k] L).toRingHom θ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, aeval_X]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem optionEquivLeftEqAeval_2 (c : A →+* B) (y : ν → L) (θ : L) (R : MvPolynomial (Option ν) A) :
    (optionEquivLeft A ν R).eval₂ ((aeval y : MvPolynomial ν B →ₐ[B] L).toRingHom.comp (map c)) θ = aeval (fun o : Option ν => o.elim θ y) (map c R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.eval₂_mul, hp, map_X, aeval_X]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem contDiffAtEqFderiv_2 (c : A →+* B) (R : MvPolynomial (Option ν) A) : (optionEquivLeft A ν R).map (map c) = optionEquivLeft B ν (map c R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp, map_X]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
end ev

variable {k F L F' L' σ π : Type} [Field k] [Field F] [Field L] [Field F'] [Field L'] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] {O : ValuationSubring L}

theorem valuationIffAeval {y : σ → L} {η : π → F} {y' : σ → L'} {p : π → F'}
    (G : ∀ P : MvPolynomial σ F, O.valuation (aeval y P) = P.support.sup fun α => O.valuation (algebraMap F L (P.coeff α))) (algebraicIndependent_60 : AlgebraicIndependent F' y')
    (d : ∀ P : MvPolynomial π k, O.valuation (algebraMap F L (aeval η P)) < 1 ↔ aeval p P = 0) (b : MvPolynomial (σ ⊕ π) k) :
    O.valuation (aeval (Sum.elim y (algebraMap F L ∘ η)) b) < 1 ↔ aeval (Sum.elim y' (algebraMap F' L' ∘ p)) b = 0 := by
  rw [IntermediateFieldAllSubringXData.aevalIdentity_294, IntermediateFieldAllSubringXData.aevalIdentity_294, G]
  generalize sumAlgEquiv k σ π b = B
  have e1 : aeval y' (map (aeval p : _ →ₐ[k] F').toRingHom B) = 0 ↔ ∀ α, aeval p (B.coeff α) = 0 :=
    ⟨fun h α => (coeff_map (aeval p : _ →ₐ[k] F').toRingHom B α).symm.trans (congrArg (·.coeff α) (algebraicIndependent_iff.1 algebraicIndependent_60 _ h)), fun h => by
      rw [show map (aeval p : _ →ₐ[k] F').toRingHom B = 0 from MvPolynomial.ext _ _ fun α => by rw [coeff_map]; exact h α, map_zero]⟩
  rw [e1]
  refine ⟨fun h α => (d _).1 ?_, fun h => Finset.sup_induction (p := (· < 1)) (lt_of_le_of_lt bot_le zero_lt_one) (fun _ a _ b => max_lt a b) fun α _ => ?_⟩
  · by_cases m : α ∈ (map (aeval η : _ →ₐ[k] F).toRingHom B).support
    · have : O.valuation (algebraMap F L ((map (aeval η : _ →ₐ[k] F).toRingHom B).coeff α)) < 1 :=
        (Finset.le_sup (f := fun α => O.valuation (algebraMap F L ((map (aeval η : _ →ₐ[k] F).toRingHom B).coeff α))) m).trans_lt h
      rwa [coeff_map] at this
    · have := notMem_support_iff.1 m
      rw [coeff_map] at this
      rw [show aeval η (B.coeff α) = 0 from this, map_zero, map_zero]
      exact zero_lt_one
  · rw [coeff_map]
    exact (d _).2 (h α)

theorem valuationLtOne_7 {ν : Type} (hk : ∀ c : k, algebraMap k L c ∈ O) {ζ : ν → L} {ζ' : ν → L'} (hζ : ∀ i, ζ i ∈ O) (LE : ∀ b : MvPolynomial ν k, O.valuation (aeval ζ b) < 1 ↔ aeval ζ' b = 0)
    {θ : L} {θ' : L'} (R : Polynomial (MvPolynomial ν k)) {e : ℕ} (hd : R.natDegree ≤ e) (tendstoGtAtTop : R.eval₂ (aeval ζ : _ →ₐ[k] L).toRingHom θ = 0)
    (submoduleSubsetSpan : R.eval₂ (aeval ζ' : _ →ₐ[k] L').toRingHom θ' = 0) (finrankIdentity_2 : R.map (aeval ζ' : _ →ₐ[k] L').toRingHom ≠ 0)
    (aevalEqZero : ∀ f : Polynomial L', f ≠ 0 → (∀ i, f.coeff i ∈ adjoin k (range ζ')) → f.eval θ' = 0 → e ≤ f.natDegree) :
    θ ∈ O ∧ ∀ Q : Polynomial (MvPolynomial ν k), Q.eval₂ (aeval ζ' : _ →ₐ[k] L').toRingHom θ' = 0 → O.valuation (Q.eval₂ (aeval ζ : _ →ₐ[k] L).toRingHom θ) < 1 := by
  have matrixSumApply : ∀ b : MvPolynomial ν k, aeval ζ' b ∈ adjoin k (range ζ') := fun b => by
    have : (aeval ζ' : _ →ₐ[k] L').range ≤ (adjoin k (range ζ')).toSubalgebra := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact Algebra.adjoin_le (subset_adjoin k _)
    exact this ⟨b, rfl⟩
  have de : (R.map (aeval ζ' : _ →ₐ[k] L').toRingHom).natDegree = e :=
    le_antisymm (Polynomial.natDegree_map_le.trans hd) (aevalEqZero _ finrankIdentity_2 (fun i => by rw [Polynomial.coeff_map]; exact matrixSumApply _) (by rw [Polynomial.eval_map]; exact submoduleSubsetSpan))
  have ce : aeval ζ' (R.coeff e) ≠ 0 := fun z => finrankIdentity_2 (Polynomial.leadingCoeff_eq_zero.1 (by rw [Polynomial.leadingCoeff, de, Polynomial.coeff_map]; exact z))
  have hθ : θ ∈ O := evalEqZero_7 (R.map (aeval ζ : _ →ₐ[k] L).toRingHom) e (Polynomial.natDegree_map_le.trans hd) (fun i => by rw [Polynomial.coeff_map]; exact IntermediateFieldAllSubringXData.evalEqMatrix hk hζ _)
    (by rw [Polynomial.coeff_map]; exact le_antisymm ((O.valuation_le_one_iff _).2 (IntermediateFieldAllSubringXData.evalEqMatrix hk hζ _)) (not_lt.1 fun l => ce ((LE _).1 l))) (by rw [Polynomial.eval_map]; exact tendstoGtAtTop)
  refine ⟨hθ, fun Q q0 => ?_⟩
  obtain ⟨S, _, _, φ, -, -, hc, ev⟩ := IntermediateFieldAllSubringXData.finrankBound (σ := ν) hk
  have hc' : ∀ c : k, φ ⟨algebraMap k L c, hk c⟩ = algebraMap k S c := fun c => (hc c).elim fun _ h => h
  let adjoinRange_26 : ν → adjoin k (range ζ') := fun i => ⟨ζ' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have c'' : ∀ b : MvPolynomial ν k, ((aeval adjoinRange_26 b : adjoin k (range ζ')) : L') = aeval ζ' b := fun b => (aeval_algebraMap_apply L' adjoinRange_26 b).symm
  obtain ⟨g, hg⟩ := lift' adjoinRange_26 (IntermediateFieldAllSubringXData.gen ζ') (fun m => φ ⟨ζ m, hζ m⟩) fun P => (ev ζ hζ P).trans ((LE P).trans
    ⟨fun h => Subtype.ext ((c'' P).trans h), fun h => (c'' P).symm.trans (congrArg Subtype.val h)⟩)
  have gc : g.toRingHom.comp (aeval adjoinRange_26 : _ →ₐ[k] adjoin k (range ζ')).toRingHom = (aeval fun m => φ ⟨ζ m, hζ m⟩ : MvPolynomial ν k →ₐ[k] S).toRingHom :=
    congrArg AlgHom.toRingHom (MvPolynomial.algHom_ext (f := g.comp (aeval adjoinRange_26)) (g := aeval fun m => φ ⟨ζ m, hζ m⟩) fun i => by simp [hg])
  let ψ : MvPolynomial ν k →+* O := (aeval ζ : _ →ₐ[k] L).toRingHom.codRestrict O (IntermediateFieldAllSubringXData.evalEqMatrix hk hζ)
  have pc : φ.comp ψ = (aeval fun m => φ ⟨ζ m, hζ m⟩ : MvPolynomial ν k →ₐ[k] S).toRingHom := RingHom.ext fun b => (IntermediateFieldAllSubringXData.evalEqZero_8 hk φ hc' ζ hζ b).symm
  have co : ∀ T : Polynomial (MvPolynomial ν k), ((T.eval₂ ψ ⟨θ, hθ⟩ : O) : L) = T.eval₂ (aeval ζ : _ →ₐ[k] L).toRingHom θ := fun T =>
    (Polynomial.hom_eval₂ T ψ O.subtype ⟨θ, hθ⟩).trans (congrArg (fun h => T.eval₂ h θ) (RingHom.ext fun _ => rfl))
  have primrecGtUnpair_2 : ∀ T : Polynomial (MvPolynomial ν k), φ (T.eval₂ ψ ⟨θ, hθ⟩) = (T.map (aeval adjoinRange_26 : _ →ₐ[k] adjoin k (range ζ')).toRingHom).eval₂ g.toRingHom (φ ⟨θ, hθ⟩) := fun T => by
    rw [Polynomial.hom_eval₂, pc, Polynomial.eval₂_map, gc]
  have up : ∀ T : Polynomial (MvPolynomial ν k), (T.map (aeval adjoinRange_26 : _ →ₐ[k] adjoin k (range ζ')).toRingHom).eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = T.eval₂ (aeval ζ' : _ →ₐ[k] L').toRingHom θ' := fun T => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun h => T.eval₂ h θ') (RingHom.ext c'')
  obtain ⟨q', hq⟩ : ∃ q', q' = Q.map (aeval adjoinRange_26 : _ →ₐ[k] adjoin k (range ζ')).toRingHom := ⟨_, rfl⟩
  obtain ⟨r', hr⟩ : ∃ r', r' = R.map (aeval adjoinRange_26 : _ →ₐ[k] adjoin k (range ζ')).toRingHom := ⟨_, rfl⟩
  have hFinrankIdentityDistinct : r' ≠ 0 := fun z => finrankIdentity_2 (by
    have : R.map (aeval ζ' : _ →ₐ[k] L').toRingHom = r'.map (algebraMap (adjoin k (range ζ')) L') := by
      rw [hr, Polynomial.map_map]
      exact congrArg (fun h => R.map h) (RingHom.ext fun b => (c'' b).symm)
    rw [this, z, Polynomial.map_zero])
  have rr : r'.eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = 0 := hr ▸ (up R).trans submoduleSubsetSpan
  have qq : q'.eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = 0 := hq ▸ (up Q).trans q0
  have fractionRingAlgebraMap : r'.natDegree ≠ 0 := fun z => by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero z
    have h0 : algebraMap (adjoin k (range ζ')) L' (r'.coeff 0) = 0 := by
      have := rr
      rw [hC, Polynomial.eval₂_C] at this
      simpa using this
    exact hFinrankIdentityDistinct (by rw [hC, (map_eq_zero _).1 h0, map_zero])
  have zilberPinkConjectureEqToL := EuclideanDomain.div_add_mod q' r'
  have cm : (q' % r').eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = 0 := by
    have := congrArg (Polynomial.eval₂ (algebraMap (adjoin k (range ζ')) L') θ') zilberPinkConjectureEqToL
    rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, rr, zero_mul, zero_add, qq] at this
  have c0 : q' % r' = 0 := by
    by_contra n
    have h1 := aevalEqZero ((q' % r').map (algebraMap (adjoin k (range ζ')) L')) (Polynomial.map_ne_zero n) (fun i => by rw [Polynomial.coeff_map]; exact Subtype.mem _)
      (by rw [Polynomial.eval_map]; exact cm)
    rw [Polynomial.natDegree_map] at h1
    have h2 := Polynomial.natDegree_mod_lt q' fractionRingAlgebraMap
    have h3 : r'.natDegree ≤ e := hr ▸ Polynomial.natDegree_map_le.trans hd
    omega
  rw [c0, add_zero] at zilberPinkConjectureEqToL
  have matrixInProof_65 : R.eval₂ ψ ⟨θ, hθ⟩ = 0 := Subtype.ext ((co R).trans tendstoGtAtTop)
  have z0 : φ (Q.eval₂ ψ ⟨θ, hθ⟩) = 0 := by
    have a := primrecGtUnpair_2 R
    rw [matrixInProof_65, map_zero, ← hr] at a
    rw [primrecGtUnpair_2 Q, ← hq, ← zilberPinkConjectureEqToL, Polynomial.eval₂_mul, ← a, zero_mul]
  rw [← co Q]
  exact (ValuationSubring.valuation_lt_one_iff O _).1 ((IsLocalRing.mem_maximalIdeal _).2 fun u => (u.map φ).ne_zero z0)
end UniformPoints.MapEvalPushNegTheory.Y
end

noncomputable section
namespace UniformPoints.MapEvalPushNegTheory.Y
open MvPolynomial Set IntermediateField UniformBounds

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] in
theorem isTranscendenceBasisInProof_17 {v : Option σ → K} (top : adjoin k (range v) = ⊤) (a : AlgebraicIndependent k (v ∘ some)) (n : ¬ AlgebraicIndependent k v) : IsTranscendenceBasis k (v ∘ some) := by
  have e : (fun o : Option σ => o.elim (v none) (v ∘ some)) = v := _root_.funext fun o => by cases o <;> rfl
  have l : adjoin k (range v) ≤ (algebraicClosure (adjoin k (range (v ∘ some))) K).restrictScalars k := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
    cases o with
    | none => exact mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (not_not.1 fun q => n (e ▸ AlgebraicIndependent.option_iff.2 ⟨a, q⟩)))
    | some s => exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin k (range (v ∘ some)))))
  exact a.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun x => mem_algebraicClosure_iff.1 (l (top.ge mem_top))⟩)

section
variable {k F L σ π : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
def hat (R : MvPolynomial (Option σ) (MvPolynomial π k)) : Polynomial (MvPolynomial (σ ⊕ π) k) := (optionEquivLeft (MvPolynomial π k) σ R).map (sumAlgEquiv k σ π).symm.toRingHom
theorem natDegreeLeDegreeOf_3 (R : MvPolynomial (Option σ) (MvPolynomial π k)) : (hat R).natDegree ≤ R.degreeOf none := Polynomial.natDegree_map_le.trans (natDegree_optionEquivLeft _ R).le
theorem aevalIdentity_5 (y : σ → L) (η : π → F) : (aeval (Sum.elim y (algebraMap F L ∘ η)) : _ →ₐ[k] L).toRingHom.comp (sumAlgEquiv k σ π).symm.toRingHom =
    (aeval y : MvPolynomial σ F →ₐ[F] L).toRingHom.comp (map (aeval η : _ →ₐ[k] F).toRingHom) := RingHom.ext fun B => by
  have := IntermediateFieldAllSubringXData.aevalIdentity_294 y η ((sumAlgEquiv k σ π).symm B)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this
theorem evalEqAeval_48 (w : Option σ → L) (η : π → F) (R : MvPolynomial (Option σ) (MvPolynomial π k)) :
    (hat R).eval₂ (aeval (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) : _ →ₐ[k] L).toRingHom (w none) = aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) := by
  have e : (fun o : Option σ => o.elim (w none) (w ∘ some)) = w := _root_.funext fun o => by cases o <;> rfl
  rw [hat, Polynomial.eval₂_map, aevalIdentity_5, optionEquivLeftEqAeval_2, e]
theorem aevalNeZero_66 {y : σ → L} (algebraicIndependentElim : AlgebraicIndependent F y) (η : π → F) {R : MvPolynomial (Option σ) (MvPolynomial π k)} (n : map (aeval η : _ →ₐ[k] F).toRingHom R ≠ 0) :
    (hat R).map (aeval (Sum.elim y (algebraMap F L ∘ η)) : _ →ₐ[k] L).toRingHom ≠ 0 := fun z => by
  rw [hat, Polynomial.map_map, aevalIdentity_5, ← Polynomial.map_map, contDiffAtEqFderiv_2] at z
  exact n ((map_eq_zero_iff _ (optionEquivLeft F σ).injective).1 (Polynomial.map_injective _ (algebraicIndependent_iff_injective_aeval.1 algebraicIndependentElim) (z.trans (Polynomial.map_zero _).symm)))
theorem adjoinEqTop_6 {ι : Type} {p : π → F} {w : ι → L} (evalEqSuccAbove : adjoin k (range p) = ⊤) (mapDomainEqDegree : adjoin F (range w) = ⊤) {X : Set L} (hp : ∀ l, algebraMap F L (p l) ∈ X) (hw : ∀ o, w o ∈ X) : adjoin k X = ⊤ := by
  have a : ∀ c, algebraMap F L c ∈ adjoin k X := fun c => by
    have : adjoin k (range p) ≤ (adjoin k X).comap (IsScalarTower.toAlgHom k F L) := adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin k X (hp i))
    exact this (x := c) (evalEqSuccAbove ▸ mem_top)
  have b : (adjoin F (range w)).toSubfield ≤ (adjoin k X).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    exact Subfield.closure_le.2 (union_subset (range_subset_iff.2 a) (range_subset_iff.2 fun o => subset_adjoin k X (hw o)))
  exact top_unique fun x _ => b (mapDomainEqDegree ▸ mem_top : x ∈ adjoin F (range w))
end

theorem minpolyLeNatDegree_3 {k F' L' σ π : Type} [Field k] [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (w' : Option σ → L') (p : π → F') (f : Polynomial L') (pairIdentity : f ≠ 0)
    (h : ∀ i, f.coeff i ∈ adjoin k (range (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p)))) (z : f.eval (w' none) = 0) :
    (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree ≤ f.natDegree := by
  have le : adjoin k (range (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) ≤ (adjoin F' (range (w' ∘ some))).restrictScalars k := adjoin_le_iff.2 (by
    rintro _ ⟨s | l, rfl⟩
    exacts [subset_adjoin F' _ ⟨s, rfl⟩, (adjoin F' (range (w' ∘ some))).algebraMap_mem _])
  obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (adjoin F' (range (w' ∘ some))) L') f).2 fun n => ⟨(⟨f.coeff n, le (h n)⟩ : adjoin F' (range (w' ∘ some))), rfl⟩)
  have g0Impl : g ≠ 0 := fun e => pairIdentity (by rw [← hg, e, Polynomial.map_zero])
  have ga : Polynomial.aeval (w' none) g = 0 := by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, z]
  rw [← hg, Polynomial.natDegree_map]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ g0Impl ga)

theorem cardEqLinearMap {L S : Type} [Field L] [Field S] {O : ValuationSubring L} (φ : O →+* S) (lo : IsLocalHom φ) (x : O) : φ x = 0 ↔ O.valuation (x : L) < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨fun z u => (u.map φ).ne_zero z, fun n => by_contra fun z => n (lo.map_nonunit x (isUnit_iff_ne_zero.2 z))⟩

theorem algebraMapIdentity_393 {F L S₀ S : Type} [Field F] [Field L] [Field S₀] [Field S] [Algebra F L] {valuationSubringRatFunc_4 : ValuationSubring F} {O : ValuationSubring L} (oMembership : O.comap (algebraMap F L) = valuationSubringRatFunc_4)
    (φ₀ : valuationSubringRatFunc_4 →+* S₀) (injectiveIdentity : Function.Surjective φ₀) (isLocalHomInProof_8 : IsLocalHom φ₀) (φ : O →+* S) (lo : IsLocalHom φ) :
    ∃ (m : ∀ a : valuationSubringRatFunc_4, algebraMap F L a ∈ O) (ι : S₀ →+* S), ∀ a : valuationSubringRatFunc_4, ι (φ₀ a) = φ ⟨algebraMap F L a, m a⟩ := by
  subst oMembership
  have m : ∀ a : O.comap (algebraMap F L), algebraMap F L a ∈ O := fun a => ValuationSubring.mem_comap.1 a.2
  let inc : O.comap (algebraMap F L) →+* O := ((algebraMap F L).comp (O.comap (algebraMap F L)).subtype).codRestrict O m
  have kl : RingHom.ker φ₀ ≤ RingHom.ker (φ.comp inc) := fun a h => by
    have v := (cardEqLinearMap φ₀ isLocalHomInProof_8 a).1 (RingHom.mem_ker.1 h)
    refine RingHom.mem_ker.2 ((cardEqLinearMap φ lo (inc a)).2 ?_)
    exact (IntermediateFieldAllSubringXData.comapAlgebraMap_2 (algebraMap F L) O).lt_one_iff_lt_one.1 v
  exact ⟨m, RingHom.liftOfSurjective φ₀ injectiveIdentity ⟨φ.comp inc, kl⟩, fun a => RingHom.liftOfRightInverse_comp_apply φ₀ _ _ ⟨φ.comp inc, kl⟩ a⟩

section
variable {k F L F' L' σ π : Type} [Field k] [Field F] [Field L] [Field F'] [Field L'] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] {O : ValuationSubring L}
theorem fin (hk : ∀ c : k, algebraMap k L c ∈ O) {w : Option σ → L} {η : π → F} {w' : Option σ → L'} {p : π → F'} (R : MvPolynomial (Option σ) (MvPolynomial π k))
    (G : ∀ P : MvPolynomial σ F, O.valuation (aeval (w ∘ some) P) = P.support.sup fun α => O.valuation (algebraMap F L (P.coeff α)))
    (d : ∀ P : MvPolynomial π k, O.valuation (algebraMap F L (aeval η P)) < 1 ↔ aeval p P = 0) (hη : ∀ l, algebraMap F L (η l) ∈ O) (hy : ∀ s, w (some s) ∈ O)
    (adjoinRange_31 : adjoin F' (range w') = ⊤) (algebraicIndependent_60 : AlgebraicIndependent F' (w' ∘ some)) (algebraMapEqSingle : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (aevalInProof_97 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (finrankIdentity_2 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j) :
    ∃ h : ∀ o : Option (σ ⊕ π), o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) ∈ O, ∀ Q : MvPolynomial (Option (σ ⊕ π)) k,
      O.valuation (aeval (fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) Q) < 1 ↔
        aeval (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) Q = 0 := by
  have hζ : ∀ i, Sum.elim (w ∘ some) (algebraMap F L ∘ η) i ∈ O := Sum.forall.2 ⟨hy, hη⟩
  have LE := valuationIffAeval G algebraicIndependent_60 d
  obtain ⟨hθ, N⟩ := valuationLtOne_7 hk hζ LE (hat R) (natDegreeLeDegreeOf_3 R) ((evalEqAeval_48 w η R).trans algebraMapEqSingle) ((evalEqAeval_48 w' p R).trans aevalInProof_97) (aevalNeZero_66 algebraicIndependent_60 p finrankIdentity_2) fun f pairIdentity h z => hd.trans (minpolyLeNatDegree_3 w' p f pairIdentity h z)
  have hξ : ∀ o : Option (σ ⊕ π), o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) ∈ O := fun o => by
    cases o with
    | none => exact hθ
    | some i => exact hζ i
  have N' : ∀ Q : MvPolynomial (Option (σ ⊕ π)) k, aeval (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) Q = 0 →
      O.valuation (aeval (fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) Q) < 1 := fun Q z => by
    rw [aevalEqOptionEquivLeft] at z ⊢
    exact N _ z
  have na' : ¬ AlgebraicIndependent F' w' := fun a => finrankIdentity_2 (algebraicIndependent_iff.1 a _ aevalInProof_97)
  have isTranscendenceBasisInProof_33 : IsTranscendenceBasis k (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ fun j : Y => p j)) := hY.sumElim_comp (isTranscendenceBasisInProof_17 adjoinRange_31 algebraicIndependent_60 na')
  let f : σ ⊕ Y → Option (σ ⊕ π) := fun i => some (Sum.map id Subtype.val i)
  have hElimIdentity_13 : (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) ∘ f = Sum.elim (w' ∘ some) (algebraMap F' L' ∘ fun j : Y => p j) :=
    funext fun i => by cases i <;> rfl
  refine ⟨hξ, fun Q => ⟨IntermediateFieldAllSubringXData.inj hk hξ f (fun j => ?_) N' (fun B b0Impl => ?_) Q, N' Q⟩⟩
  · rw [hElimIdentity_13, ← Algebra.adjoin_range_eq_range_aeval]
    exact isTranscendenceBasisInProof_33.isAlgebraic.isAlgebraic _
  · have e1 : aeval ((fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) ∘ f) B =
        aeval (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) (rename (Sum.map id Subtype.val) B) := by
      rw [aeval_rename]; rfl
    rw [e1]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (IntermediateFieldAllSubringXData.evalEqMatrix hk hζ _)) (not_lt.1 fun l => b0Impl (algebraicIndependent_iff.1 isTranscendenceBasisInProof_33.1 B ?_))
    have := (LE _).1 l
    rw [aeval_rename] at this
    exact (congrArg (fun v => aeval v B) (funext fun i => by cases i <;> rfl)).trans this
end
end UniformPoints.MapEvalPushNegTheory.Y
end

noncomputable section
namespace UniformPoints.MapEvalPushNegTheory.Y
open MvPolynomial Set IntermediateField GT UniformBounds

theorem valuationEqOne_58 {F L σ A : Type} [Field F] [Field L] [Algebra F L] [CommRing A] {O : ValuationSubring L} {y : σ → L}
    (G : ∀ P : MvPolynomial σ F, O.valuation (aeval y P) = P.support.sup fun α => O.valuation (algebraMap F L (P.coeff α))) (γ : A →+* F) (P : MvPolynomial σ A) (β : σ →₀ ℕ)
    (a : ∀ a, algebraMap F L (γ a) ∈ O) (b : O.valuation (algebraMap F L (γ (P.coeff β))) = 1) : O.valuation (aeval y (map γ P)) = 1 := by
  rw [G]
  refine le_antisymm (Finset.sup_le fun β _ => (O.valuation_le_one_iff _).2 (coeff_map γ P β ▸ a _)) ?_
  rw [← coeff_map] at b
  exact b.ge.trans (Finset.le_sup (f := fun β => O.valuation (algebraMap F L ((map γ P).coeff β))) (mem_support_iff.2 fun z => zero_ne_one (by rwa [z, map_zero, map_zero] at b)))

theorem aevalMemAdjoin_3 {k L ι : Type} [Field k] [Field L] [Algebra k L] (x : ι → L) (b : MvPolynomial ι k) : aeval x b ∈ adjoin k (range x) := by
  have : (aeval x : _ →ₐ[k] L).range ≤ (adjoin k (range x)).toSubalgebra := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_le (subset_adjoin k _)
  exact this ⟨b, rfl⟩

variable {k F L F' L' σ π : Type} [Field k] [CharZero k] [Field F] [Field L] [Field F'] [Field L'] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] [Fintype π] [Fintype σ] {R : MvPolynomial (Option σ) (MvPolynomial π k)}
  {η : π → F} {p : π → F'} {w : Option σ → L} {w' : Option σ → L'}

theorem adjoinEqTop_12 (adjoinRange_29 : adjoin k (range p) = ⊤) (adjoinRange_31 : adjoin F' (range w') = ⊤) : adjoin k (range (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p)))) = ⊤ :=
  adjoinEqTop_6 adjoinRange_29 adjoinRange_31 (fun l => ⟨some (.inr l), rfl⟩) fun o => by
    cases o with
    | none => exact ⟨none, rfl⟩
    | some s => exact ⟨some (.inl s), rfl⟩

theorem generalType_3 (sub : GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (adjoinRange_29 : adjoin k (range p) = ⊤) (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) (adjoinRange_28 : adjoin F (range w) = ⊤)
    (adjoinRange_31 : adjoin F' (range w') = ⊤) (algebraicIndependentElim : AlgebraicIndependent F (w ∘ some)) (algebraicIndependent_60 : AlgebraicIndependent F' (w' ∘ some)) (algebraMapEqSingle : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (aevalInProof_97 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (finrankIdentity_2 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) (gt : GeneralType F' L') {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j)
    (eq : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0) : GeneralType F L := by
  have t : ∀ a ≠ (0 : L), (⊤ : ValuationSubring L).valuation a = 1 := fun a n => IntermediateFieldAllSubringXData.detNeAlgebraMap n trivial trivial
  have lt : ∀ a : L, (⊤ : ValuationSubring L).valuation a < 1 ↔ a = 0 := fun a => ⟨fun l => by_contra fun n => l.ne (t a n), fun e => by rw [e, map_zero]; exact zero_lt_one⟩
  have G : ∀ P : MvPolynomial σ F, (⊤ : ValuationSubring L).valuation (aeval (w ∘ some) P) = P.support.sup fun α => (⊤ : ValuationSubring L).valuation (algebraMap F L (P.coeff α)) := fun P => by
    by_cases p0 : P = 0
    · rw [p0, map_zero, map_zero, support_zero, Finset.sup_empty]
      exact le_antisymm zero_le' bot_le
    · rw [t _ fun z => p0 (algebraicIndependent_iff.1 algebraicIndependentElim _ z), Finset.sup_congr (g := fun _ => 1) rfl fun α h => t _ ((map_ne_zero _).2 (mem_support_iff.1 h)),
        Finset.sup_const (support_nonempty.2 p0)]
  obtain ⟨-, iff⟩ := fin (O := ⊤) (fun _ => trivial) R G (fun P => (lt _).trans ((map_eq_zero _).trans ⟨h0 P, eq P⟩)) (fun _ => trivial) (fun _ => trivial) adjoinRange_31 algebraicIndependent_60 algebraMapEqSingle aevalInProof_97 finrankIdentity_2 hd hY
  obtain ⟨g, hg⟩ := lift' (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) (adjoinEqTop_12 adjoinRange_29 adjoinRange_31) (fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) fun Q => (lt _).symm.trans (iff Q)
  have hw : ∀ o, w o ∈ range g := fun o => by
    cases o with
    | none => exact ⟨_, hg none⟩
    | some s => exact ⟨_, hg (some (.inl s))⟩
  refine generalType_8 sub totalDegreeIffEval p adjoinRange_29 g (fun c => IsScalarTower.algebraMap_apply k F L c ▸ isAlgebraic_algebraMap _) (fun l => ?_) (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 adjoinRange_28)
    ⟨fun x => isAlgebraic_algebraMap (⟨x, (adjoinRange_28.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 hw))) mem_top⟩ : adjoin F (range g))⟩ gt
  exact (show g (algebraMap F' L' (p l)) = algebraMap F L (η l) from hg (some (.inr l))) ▸ isAlgebraic_algebraMap _

theorem generalType_5 (uniformBounds : UpdateSubringCondition) (sub : GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (natDegreeEqQ : ValuationSubringIsTranscendence) (adjoinRange_29 : adjoin k (range p) = ⊤)
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) (adjoinRange_28 : adjoin F (range w) = ⊤)
    (adjoinRange_31 : adjoin F' (range w') = ⊤) (algebraicIndependentElim : AlgebraicIndependent F (w ∘ some)) (algebraicIndependent_60 : AlgebraicIndependent F' (w' ∘ some)) (algebraMapEqSingle : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (aevalInProof_97 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (finrankIdentity_2 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) (gt : GeneralType F' L') {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j)
    {k₂ Z : Type} [Field k₂] [CharZero k₂] [Algebra k k₂] [Algebra k₂ F] [Algebra k₂ L] [IsScalarTower k₂ F L] [IsScalarTower k k₂ L] [Fintype Z] [DecidableEq Z] (adjoinRange_33 : adjoin k₂ (range η) = ⊤)
    {valuationSubringRatFunc_4 : ValuationSubring F} {t : Z → F} {i : Z} (d₀ : IsTranscendenceBasisValuation k₂ valuationSubringRatFunc_4 t i) (hValueNonneg_4 : ∀ l, η l ∈ valuationSubringRatFunc_4) (hk₂ : ∀ c : k₂, algebraMap k₂ F c ∈ valuationSubringRatFunc_4) (hk₀ : ∀ c : k, algebraMap k F c ∈ valuationSubringRatFunc_4)
    (d₁ : ∀ P : MvPolynomial π k, valuationSubringRatFunc_4.valuation (aeval η P) < 1 ↔ aeval p P = 0) : GeneralType F L := by
  classical
  obtain ⟨comapInProof_12, hUniformBounds, -, -, -, rs₀⟩ := uniformBounds k₂ F (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 adjoinRange_33) Z _ t i d₀
  obtain ⟨O, rfl, G⟩ := ValuationHeightToolkit.comapEqMvPolynomial valuationSubringRatFunc_4 (w ∘ some) algebraicIndependentElim
  have v := IntermediateFieldAllSubringXData.comapAlgebraMap_2 (algebraMap F L) O
  have spanInProof_21 : ∀ x ∈ O.comap (algebraMap F L), algebraMap F L x ∈ O := fun x h => ValuationSubring.mem_comap.1 h
  have hk : ∀ c : k, algebraMap k L c ∈ O := fun c => IsScalarTower.algebraMap_apply k F L c ▸ spanInProof_21 _ (hk₀ c)
  have d : ∀ P : MvPolynomial π k, O.valuation (algebraMap F L (aeval η P)) < 1 ↔ aeval p P = 0 := fun P => Iff.trans v.lt_one_iff_lt_one.symm (d₁ P)
  have hy : ∀ s, w (some s) ∈ O := fun s => (O.valuation_le_one_iff _).1 (by
    have := valuationEqOne_58 G (algebraMap k F) (X s) (Finsupp.single s 1) (fun c => spanInProof_21 _ (hk₀ c)) (by simp [coeff_X])
    rw [map_X, aeval_X] at this
    exact this.le)
  obtain ⟨hξ, iff⟩ := fin hk R G d (fun l => spanInProof_21 _ (hValueNonneg_4 l)) hy adjoinRange_31 algebraicIndependent_60 algebraMapEqSingle aevalInProof_97 finrankIdentity_2 hd hY
  have hAevalNeFinrankIdentity : map (aeval η : _ →ₐ[k] F).toRingHom R ≠ 0 := fun z => finrankIdentity_2 (MvPolynomial.ext _ _ fun α => by
    rw [coeff_map]
    exact h0 _ ((coeff_map (aeval η : _ →ₐ[k] F).toRingHom R α).symm.trans (congrArg (·.coeff α) z)))
  have isTranscendenceBasisEqQ := isTranscendenceBasisInProof_17 adjoinRange_28 algebraicIndependentElim fun a => hAevalNeFinrankIdentity (algebraicIndependent_iff.1 a _ algebraMapEqSingle)
  have d' : IsTranscendenceBasisValuation k₂ O (Sum.elim (algebraMap F L ∘ t) (w ∘ some)) (.inl i) := by
    refine ⟨IntermediateFieldAllSubringXData.trdegEqCardinal d₀.1 isTranscendenceBasisEqQ, v.lt_one_iff_lt_one.1 d₀.2.1, fun P p0 n => ?_⟩
    refine IntermediateFieldAllSubringXData.valuationEqOne_7 (k := k₂) (valuationSubringRatFunc_4 := O.comap (algebraMap F L)) (algebraMap F L) (w ∘ some) id Function.injective_id t i (fun ht P p0 => ?_) d₀.2.2 P p0 n
    obtain ⟨β, h⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv k₂ σ {j // j ≠ i}).injective).2 p0)
    rw [IntermediateFieldAllSubringXData.aevalIdentity_294]
    refine valuationEqOne_58 G _ _ β (fun a => spanInProof_21 _ ?_) (v.eq_one_iff_eq_one.1 (ht _ h))
    exact IntermediateFieldAllSubringXData.evalEqMatrix hk₂ (fun j : {j // j ≠ i} => hUniformBounds j.1) a
  have fL : IntermediateFieldCharZeroCondition k₂ L := IntermediateFieldAllSubringXData.intermediateFieldInProof_44 (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 adjoinRange_33) (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 adjoinRange_28)
  obtain ⟨comapInProof, valuationSubringInProof_7, -, -, -, submoduleInProof_2⟩ := uniformBounds k₂ L fL (Z ⊕ σ) O _ _ d'
  obtain ⟨S, _, _, φ, injectiveIdentity, lo, hc, -⟩ := IntermediateFieldAllSubringXData.finrankBound (k := k₂) (σ := Empty) comapInProof.2
  obtain ⟨dualInProof_2, mvPowerSeries_4⟩ := submoduleInProof_2 S φ (fun o => φ ⟨_, valuationSubringInProof_7 o.1⟩) injectiveIdentity lo hc fun o => ⟨_, rfl⟩
  letI : Algebra k S := ((algebraMap k₂ S).comp (algebraMap k k₂)).toAlgebra
  haveI : IsScalarTower k k₂ S := .of_algebraMap_eq fun _ => rfl
  have hTotalDegreeLePow : ∀ c : k, φ ⟨algebraMap k L c, hk c⟩ = algebraMap k S c := fun c => by
    obtain ⟨h, e⟩ := hc (algebraMap k k₂ c)
    exact (congrArg φ (Subtype.ext (IsScalarTower.algebraMap_apply k k₂ L c))).trans e
  obtain ⟨g, hg⟩ := lift' (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) (adjoinEqTop_12 adjoinRange_29 adjoinRange_31) (fun o => φ ⟨_, hξ o⟩) fun Q => by
    rw [IntermediateFieldAllSubringXData.evalEqZero_8 hk φ hTotalDegreeLePow _ hξ Q, cardEqLinearMap φ lo]
    exact iff Q
  refine natDegreeEqQ k₂ F L S Z σ t _ i _ φ (fun o => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩) fL d₀.1 d' injectiveIdentity lo hc (fun o => ⟨_, rfl⟩) ?_
  refine generalType_8 sub totalDegreeIffEval p adjoinRange_29 g (fun c => isAlgebraic_algebraMap
    (⟨_, (adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩)).algebraMap_mem (algebraMap k k₂ c)⟩ : adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩)))
    (fun l => ?_) (IntermediateFieldAllSubringXData.intermediateFieldInProof_45 dualInProof_2) (IntermediateFieldAllSubringXData.vanishingIdealIff mvPowerSeries_4 _ ?_) gt
  · obtain ⟨S₀, _, _, φ₀, hFinrankBoundEmpty, isLocalHomInProof_8, hc₀, -⟩ := IntermediateFieldAllSubringXData.finrankBound (k := k₂) (σ := Empty) comapInProof_12.2
    obtain ⟨-, hInc_2⟩ := rs₀ S₀ φ₀ (fun o => φ₀ ⟨_, hUniformBounds o.1⟩) hFinrankBoundEmpty isLocalHomInProof_8 hc₀ fun o => ⟨_, rfl⟩
    obtain ⟨m, ι, hι⟩ := algebraMapIdentity_393 rfl φ₀ hFinrankBoundEmpty isLocalHomInProof_8 φ lo
    let ιa : S₀ →ₐ[k₂] S := { ι with
      commutes' := fun c => by
        obtain ⟨h, e⟩ := hc₀ c
        obtain ⟨h', e'⟩ := hc c
        exact (congrArg ι e.symm).trans ((hι ⟨_, h⟩).trans ((congrArg φ (Subtype.ext (IsScalarTower.algebraMap_apply k₂ F L c).symm)).trans e')) }
    have mem : ∀ r : Algebra.adjoin k₂ (range fun o : {j // j ≠ i} => φ₀ ⟨_, hUniformBounds o.1⟩), ιa r ∈ adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩) := fun r => by
      have : Algebra.adjoin k₂ (range fun o : {j // j ≠ i} => φ₀ ⟨_, hUniformBounds o.1⟩) ≤ (adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩)).toSubalgebra.comap ιa :=
        Algebra.adjoin_le (range_subset_iff.2 fun o => subset_adjoin k₂ _ ⟨o, (hι ⟨_, hUniformBounds o.1⟩).symm⟩)
      exact this r.2
    have al := (hInc_2.isAlgebraic.isAlgebraic (φ₀ ⟨η l, hValueNonneg_4 l⟩)).ringHom_of_comp_eq ((ιa.toRingHom.comp (Algebra.adjoin k₂ (range fun o : {j // j ≠ i} => φ₀ ⟨_, hUniformBounds o.1⟩)).val.toRingHom).codRestrict
      (adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩)) mem) ιa.toRingHom (fun a b e => Subtype.ext (ιa.injective (congrArg Subtype.val e))) rfl
    exact (show g (algebraMap F' L' (p l)) = ιa (φ₀ ⟨η l, hValueNonneg_4 l⟩) from (hg (some (.inr l))).trans (hι ⟨η l, hValueNonneg_4 l⟩).symm) ▸ al
  · rintro ⟨o | o, n⟩
    · have m : φ ⟨_, valuationSubringInProof_7 (.inl o)⟩ ∈ adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩) := subset_adjoin k₂ _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
      exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩))
    · exact subset_adjoin _ _ ⟨_, hg (some (.inl o))⟩

theorem generalType (natDegreeBound : SubalgebraIsTranscendenceBasis) (uniformBounds : UpdateSubringCondition) (sub : GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (natDegreeEqQ : ValuationSubringIsTranscendence) (adjoinRange_30 : adjoin k (range η) = ⊤) (adjoinRange_29 : adjoin k (range p) = ⊤)
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) (adjoinRange_28 : adjoin F (range w) = ⊤)
    (adjoinRange_31 : adjoin F' (range w') = ⊤) (algebraicIndependentElim : AlgebraicIndependent F (w ∘ some)) (algebraicIndependent_60 : AlgebraicIndependent F' (w' ∘ some)) (algebraMapEqSingle : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (aevalInProof_97 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (finrankIdentity_2 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) (gt : GeneralType F' L') {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j)
    (ne : ∃ P : MvPolynomial π k, aeval p P = 0 ∧ aeval η P ≠ 0) : GeneralType F L := by
  classical
  obtain ⟨k₂, hk2Impl⟩ : ∃ k₂ : IntermediateField k F, k₂ = adjoin k (range fun j : Y => η j) := ⟨_, rfl⟩
  haveI : IsScalarTower k k₂ L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply k F L c
  have := zeroLocusGt k k₂
  have iY : AlgebraicIndependent k fun j : Y => η j := algebraicIndependent_iff.2 fun P e => algebraicIndependent_iff.1 hY.1 P (by
    have := h0 (rename Subtype.val P) (by rw [aeval_rename]; exact e)
    rwa [aeval_rename] at this)
  have h2 : ∀ c ∈ k₂, ∃ r s : MvPolynomial π k, aeval p s ≠ 0 ∧ c * aeval η s = aeval η r := fun c hc => by
    obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff k _ c).1 (hk2Impl ▸ hc)
    by_cases s0 : aeval (fun j : Y => η j) s = 0
    · exact ⟨0, 1, by simp, by rw [e, s0, div_zero]; simp⟩
    · refine ⟨rename Subtype.val r, rename Subtype.val s, ?_, ?_⟩
      · rw [aeval_rename]
        exact fun z => s0 (by rw [algebraicIndependent_iff.1 hY.1 s z, map_zero])
      · rw [aeval_rename, aeval_rename, e]
        exact div_mul_cancel₀ _ s0
  obtain ⟨A, a, specInProof, measureInProof_2, a0, ia, hA⟩ := valuationLtOne_25 k₂ η p h0 h2 ne
  have adjoinRange_33 : adjoin k₂ (range η) = ⊤ := top_unique fun x _ =>
    (adjoin_le_iff (T := (adjoin k₂ (range η)).restrictScalars k)).2 (subset_adjoin k₂ _) (adjoinRange_30 ▸ mem_top : x ∈ adjoin k (range η))
  obtain ⟨Z, hZImpl⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule (k := k₂) η adjoinRange_33
  have := Fintype.ofFinite Z
  obtain ⟨valuationSubringRatFunc_4, t, i, d₀, submoduleSubfield_3, va⟩ := natDegreeBound k₂ F (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 adjoinRange_33) Z _ A a hZImpl specInProof measureInProof_2 a0 ia
  obtain ⟨hValueNonneg_4, N₀⟩ := hA valuationSubringRatFunc_4 submoduleSubfield_3 va
  have hk₂ : ∀ c : k₂, algebraMap k₂ F c ∈ valuationSubringRatFunc_4 := fun c => submoduleSubfield_3 (A.algebraMap_mem c)
  have hk₀ : ∀ c : k, algebraMap k F c ∈ valuationSubringRatFunc_4 := fun c => hk₂ (algebraMap k k₂ c)
  have U₀ : ∀ Q : MvPolynomial Y k, Q ≠ 0 → valuationSubringRatFunc_4.valuation (aeval (η ∘ Subtype.val) Q) = 1 := fun Q q0 =>
    IntermediateFieldAllSubringXData.isIntegralToSubring (k := k₂) hk₂ (a := ⟨aeval (fun j : Y => η j) Q, hk2Impl ▸ aevalMemAdjoin_3 _ Q⟩) fun z => q0 (algebraicIndependent_iff.1 iY Q (congrArg Subtype.val z))
  have d₁ : ∀ P : MvPolynomial π k, valuationSubringRatFunc_4.valuation (aeval η P) < 1 ↔ aeval p P = 0 := fun P => ⟨IntermediateFieldAllSubringXData.inj hk₀ hValueNonneg_4 (Subtype.val : Y → π) (fun j => by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact hY.isAlgebraic.isAlgebraic _) N₀ U₀ P, N₀ P⟩
  exact generalType_5 uniformBounds sub totalDegreeIffEval natDegreeEqQ adjoinRange_29 h0 adjoinRange_28 adjoinRange_31 algebraicIndependentElim algebraicIndependent_60 algebraMapEqSingle aevalInProof_97 finrankIdentity_2 hd gt hY adjoinRange_33 d₀ hValueNonneg_4 hk₂ hk₀ d₁
end UniformPoints.MapEvalPushNegTheory.Y
end
