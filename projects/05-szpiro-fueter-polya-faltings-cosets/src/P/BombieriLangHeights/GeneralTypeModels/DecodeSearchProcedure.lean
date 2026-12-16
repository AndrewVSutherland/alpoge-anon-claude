module

public import P.BombieriLangHeights.GeneralTypeModels.ArithmeticSchemeSettingCondition

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Encodable Arithmetic.V.EffectiveForm

private abbrev mvPolynomialInProof_243 (p : SearchProcedure) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : SearchProcedureMvPolynomialCondition)
include hL

private lemma mvPolynomialIdentity_123 (p q : SearchProcedure) : mvPolynomialInProof_243 (p ++ q) = mvPolynomialInProof_243 p + mvPolynomialInProof_243 q :=
  (hL p q).1

private lemma mvPolynomialIdentity_100 (p q : SearchProcedure) : mvPolynomialInProof_243 (p.intermediateFieldGt q) = mvPolynomialInProof_243 p - mvPolynomialInProof_243 q :=
  (hL p q).2.1

private lemma mvPolynomialIdentity_141 (p q : SearchProcedure) : mvPolynomialInProof_243 (p.mul q) = mvPolynomialInProof_243 p * mvPolynomialInProof_243 q :=
  (hL p q).2.2.1

private lemma mvPolynomialEqZero_7 (p : SearchProcedure) : p.allCountP = true ↔ mvPolynomialInProof_243 p = 0 :=
  (hL p p).2.2.2.2.1

end Laws

section MvPowerSeriesCondition

private abbrev aevalIdentity_20 (N : ℕ) : Polynomial (MvPolynomial (Fin N) ℤ) →+* MvPolynomial ℕ ℤ :=
  Polynomial.eval₂RingHom (rename (Fin.val : Fin N → ℕ)).toRingHom (X N)

private def mvPolynomialInProof_710 (N : ℕ) (c : SearchProcedure) : MvPolynomial (Fin N) ℤ :=
  (c.map fun m => (if m.1 then -1 else 1) *
    ((m.2.filter (· < N)).map fun i => if h : i < N then X ⟨i, h⟩ else 1).prod).sum

private lemma mvPolynomialFilter (N k : ℕ) (c : SearchProcedure) :
    mvPolynomialInProof_243 (c.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      rename (Fin.val : Fin N → ℕ) (mvPolynomialInProof_710 N c) * X N ^ k := by
  simp only [mvPolynomialInProof_243, SearchProcedure.val, mvPolynomialInProof_710, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have hprodImpl : rename (Fin.val : Fin N → ℕ) (((m.2.filter (· < N)).map
      fun i => if h : i < N then (X ⟨i, h⟩ : MvPolynomial (Fin N) ℤ) else 1).prod) =
      ((m.2.filter (· < N)).map X).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i < N := by simpa using (List.mem_filter.1 hi).2
    simp [this]
  simp only [Function.comp_apply, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, map_mul, hprodImpl]
  split_ifs <;> simp

private lemma mvPolynomialIdentity_569 (hL : SearchProcedureMvPolynomialCondition) {α : Type} (l : List α) (g : α → SearchProcedure) :
    mvPolynomialInProof_243 (l.flatMap g) = (l.map fun x => mvPolynomialInProof_243 (g x)).sum := by
  induction l with
  | nil => simp [SearchProcedure.val]
  | cons x l ih => rw [List.flatMap_cons, mvPolynomialIdentity_123 hL, ih, List.map_cons, List.sum_cons]

private lemma sumLtN {R : Type} [CommRing R] (l : List (Polynomial R)) (n : ℕ)
    (h : ∀ p ∈ l, p.degree < n) : l.sum.degree < n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma monicEqMvPolynomial_3 (hL : SearchProcedureMvPolynomialCondition) (N : ℕ) (w : List SearchProcedure) :
    ∃ W : Polynomial (MvPolynomial (Fin N) ℤ),
      W.Monic ∧ aevalIdentity_20 N W = mvPolynomialInProof_243 (SearchProcedure.orderEqLeadingCoeff N w) := by
  refine ⟨Polynomial.X ^ w.length + (w.zipIdx.map fun c =>
    Polynomial.C (mvPolynomialInProof_710 N c.1) * Polynomial.X ^ c.2).sum, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add (sumLtN _ _ fun p hp => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have hk : c.2 < w.length := by
      have := List.mem_zipIdx hc
      omega
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hk)
  · rw [SearchProcedure.orderEqLeadingCoeff, show ∀ (x : Bool × List ℕ) (l : SearchProcedure), x :: l = [x] ++ l from fun _ _ => rfl,
      mvPolynomialIdentity_123 hL, mvPolynomialIdentity_569 hL]
    simp only [aevalIdentity_20, map_add, map_pow, map_list_sum, List.map_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    congr 1
    · simp [SearchProcedure.val, List.prod_replicate]
    · congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [mvPolynomialFilter]
      simp

private lemma submoduleIdentity_91 (N : ℕ) (W : Polynomial (MvPolynomial (Fin N) ℤ))
    (hW : W.Monic) : ∃ submoduleInProof_90 : List (Polynomial (MvPolynomial (Fin N) ℤ)), submoduleInProof_90.prod = W ∧
      ∀ V ∈ submoduleInProof_90, V.Monic ∧ Irreducible (V.map (algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ)))) := by
  classical
  induction h : W.natDegree using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hd : W.natDegree = 0
  · exact ⟨[], by simp [hW.natDegree_eq_zero.1 hd], by simp⟩
  set F := FractionRing (MvPolynomial (Fin N) ℤ)
  have hmapImpl : (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)).natDegree = W.natDegree :=
    hW.natDegree_map _
  have hnuImpl : ¬ IsUnit (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) := by
    intro hu
    exact hd (by rw [← hmapImpl]; exact Polynomial.natDegree_eq_zero_of_isUnit hu)
  obtain ⟨g, hg, hgW⟩ := WfDvdMonoid.exists_irreducible_factor hnuImpl
    ((hW.map _).ne_zero)
  have : Fact (Irreducible g) := ⟨hg⟩
  set ϑ := AdjoinRoot.root g
  have hValuePos_4 : Polynomial.aeval ϑ W = 0 := by
    obtain ⟨q, hq⟩ := hgW
    have : Polynomial.aeval ϑ (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hint : IsIntegral (MvPolynomial (Fin N) ℤ) ϑ := ⟨W, hW, hValuePos_4⟩
  set m := minpoly (MvPolynomial (Fin N) ℤ) ϑ
  have hm : m.Monic := minpoly.monic hint
  have : Module.IsTorsionFree (MvPolynomial (Fin N) ℤ) (AdjoinRoot g) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ) F (AdjoinRoot g)]
    exact (algebraMap F (AdjoinRoot g)).injective.comp (IsFractionRing.injective _ F)
  obtain ⟨V, hV⟩ := minpoly.isIntegrallyClosed_dvd hint hValuePos_4
  have hMonotoneEqMono : V.Monic := by
    rw [hV] at hW
    exact hm.of_mul_monic_left hW
  have hdegImpl : V.natDegree < d := by
    have h1 : W.natDegree = m.natDegree + V.natDegree := by
      rw [hV]; exact hm.natDegree_mul hMonotoneEqMono
    have h2 : 0 < m.natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨submoduleInProof_90, hWs, hallImpl⟩ := ih _ hdegImpl V hMonotoneEqMono rfl
  refine ⟨m :: submoduleInProof_90, by rw [List.prod_cons, hWs, hV], ?_⟩
  intro V' hV'
  rcases List.mem_cons.1 hV' with rfl | hV'
  · refine ⟨hm, ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hint]
    exact minpoly.irreducible (IsIntegral.tower_top hint)
  · exact hallImpl V' hV'


section NumberFieldFinrankCondition_69

attribute [local instance 2000] Ring.toIntAlgebra

variable {N : ℕ} (W : Polynomial (MvPolynomial (Fin N) ℤ))

private abbrev NumberFieldFinrankCondition_69 : Type := AdjoinRoot (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ))))

variable [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))]

private def algebraMapMvPolynomial_9 (t : ℕ) : NumberFieldFinrankCondition_69 W :=
  if h : t < N then algebraMap (MvPolynomial (Fin N) ℤ) (NumberFieldFinrankCondition_69 W) (X ⟨t, h⟩)
  else if t = N then AdjoinRoot.root _ else 0

private lemma algebraMapIdentity_546 {t : ℕ} (h : t < N) :
    algebraMapMvPolynomial_9 W t = algebraMap (MvPolynomial (Fin N) ℤ) (NumberFieldFinrankCondition_69 W) (X ⟨t, h⟩) := by
  simp [algebraMapMvPolynomial_9, h]

private lemma injectiveAlgebraMap_20 :
    Function.Injective (algebraMap (MvPolynomial (Fin N) ℤ) (NumberFieldFinrankCondition_69 W)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (NumberFieldFinrankCondition_69 W)]
  exact (algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)) (NumberFieldFinrankCondition_69 W)).injective.comp
    (IsFractionRing.injective _ _)

private lemma charZeroInProof_10 : CharZero (NumberFieldFinrankCondition_69 W) :=
  charZero_of_injective_algebraMap (injectiveAlgebraMap_20 W)

private lemma aevalEqPolynomial_25 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aeval (algebraMapMvPolynomial_9 W) (aevalIdentity_20 N Q) = Polynomial.aeval (AdjoinRoot.root _ : NumberFieldFinrankCondition_69 W) Q := by
  have hC : (aeval (algebraMapMvPolynomial_9 W)).toRingHom.comp (rename (Fin.val : Fin N → ℕ)).toRingHom =
      algebraMap (MvPolynomial (Fin N) ℤ) (NumberFieldFinrankCondition_69 W) := by
    refine MvPolynomial.ringHom_ext (fun z => by simp) (fun i => ?_)
    simp [algebraMapMvPolynomial_9, i.2]
  have h := congrArg (fun φ : Polynomial (MvPolynomial (Fin N) ℤ) →+* NumberFieldFinrankCondition_69 W => φ Q)
    (Polynomial.ringHom_ext (f := (aeval (algebraMapMvPolynomial_9 W)).toRingHom.comp (aevalIdentity_20 N))
      (g := (Polynomial.aeval (AdjoinRoot.root _ : NumberFieldFinrankCondition_69 W)).toRingHom)
      (fun r => by
        have := congrArg (fun φ => φ r) hC
        simpa [aevalIdentity_20] using this)
      (by simp [aevalIdentity_20, algebraMapMvPolynomial_9]))
  simpa using h

private lemma supportedMembership_10 (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

omit [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))] in
private lemma aevalIdentityMemSupported_3 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aevalIdentity_20 N Q ∈ supported ℤ (Set.Iio (N + 1)) := by
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  induction Q using Polynomial.induction_on with
  | C b => simpa [aevalIdentity_20] using hsub (supportedMembership_10 b)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | monomial k b _ =>
    simp only [aevalIdentity_20, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    exact Subalgebra.mul_mem _ (hsub (supportedMembership_10 b))
      (Subalgebra.pow_mem _ (X_mem_supported.2 (by simp)) _)

private lemma aevalIdentityEqF_4 (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (N + 1))) :
    ∃ Q, aevalIdentity_20 N Q = f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Nat.lt_or_ge t N with hNormEqLtOfLeOfLt | hNormEqLtOfLeOfLt
    · exact ⟨Polynomial.C (X ⟨t, hNormEqLtOfLeOfLt⟩), by simp [aevalIdentity_20]⟩
    · have : t = N := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨Polynomial.X, by simp [aevalIdentity_20, this]⟩
  | algebraMap z => exact ⟨Polynomial.C (C z), by simp [aevalIdentity_20]⟩
  | add x y _ _ hx hy =>
    obtain ⟨IsNoetherianRingIsAlgebraicCondition, rfl⟩ := hx
    obtain ⟨valuationSubringInProof_4, rfl⟩ := hy
    exact ⟨IsNoetherianRingIsAlgebraicCondition + valuationSubringInProof_4, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨IsNoetherianRingIsAlgebraicCondition, rfl⟩ := hx
    obtain ⟨valuationSubringInProof_4, rfl⟩ := hy
    exact ⟨IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4, map_mul _ _ _⟩

private lemma aevalIdentityDvdF (hW : W.Monic) (f : MvPolynomial ℕ ℤ)
    (hf : f ∈ supported ℤ (Set.Iio (N + 1))) (h0 : aeval (algebraMapMvPolynomial_9 W) f = 0) :
    aevalIdentity_20 N W ∣ f := by
  obtain ⟨Q, rfl⟩ := aevalIdentityEqF_4 f hf
  rw [aevalEqPolynomial_25,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
  refine map_dvd _ ?_
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hW]
  have hinj : Function.Injective (Polynomial.map (algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)))) :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  refine hinj ?_
  rw [Polynomial.map_modByMonic _ hW, Polynomial.map_zero]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hW.map _)).2 h0

private lemma supportedNeAeval (κ : NumberFieldFinrankCondition_69 W) :
    ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio N) ∧ p ∈ supported ℤ (Set.Iio (N + 1)) ∧
      aeval (algebraMapMvPolynomial_9 W) D ≠ 0 ∧ aeval (algebraMapMvPolynomial_9 W) D * κ = aeval (algebraMapMvPolynomial_9 W) p := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective κ
  obtain ⟨b, hb, hBNotMemRoots⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  refine ⟨rename Fin.val b, aevalIdentity_20 N Q, ?_, ?_, ?_, ?_⟩
  · exact supportedMembership_10 b
  · exact aevalIdentityMemSupported_3 Q
  · have : aeval (algebraMapMvPolynomial_9 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (NumberFieldFinrankCondition_69 W) b := by
      have := aevalEqPolynomial_25 W (Polynomial.C b)
      simpa [aevalIdentity_20] using this
    rw [this]
    exact fun h => nonZeroDivisors.ne_zero hb
      ((map_eq_zero_iff _ (injectiveAlgebraMap_20 W)).1 h)
  · have h1 : aeval (algebraMapMvPolynomial_9 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (NumberFieldFinrankCondition_69 W) b := by
      have := aevalEqPolynomial_25 W (Polynomial.C b)
      simpa [aevalIdentity_20] using this
    rw [h1, aevalEqPolynomial_25,
      ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)), hBNotMemRoots,
      AdjoinRoot.aeval_eq, Algebra.smul_def, map_mul]
    rfl

end NumberFieldFinrankCondition_69

section adjoinRoot_15

variable {a n : ℕ} (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ))
  [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
    (FractionRing (MvPolynomial (Fin (a + n)) ℤ)))))]

attribute [local instance] charZeroInProof_10
attribute [local instance 2000] Ring.toIntAlgebra

private def adjoinRootPolynomial : Fin a ⊕ Fin n → NumberFieldFinrankCondition_69 W := fun i =>
  algebraMapMvPolynomial_9 W (Sum.elim (fun i : Fin a => (i : ℕ)) (fun j : Fin n => a + j) i)

private lemma algebraMapIdentity_564 : adjoinRootPolynomial W =
    algebraMap (MvPolynomial (Fin (a + n)) ℤ) (NumberFieldFinrankCondition_69 W) ∘ X ∘ finSumFinEquiv := by
  funext i
  rcases i with i | j
  · change algebraMapMvPolynomial_9 W i = _
    rw [algebraMapIdentity_546 W (by omega)]
    rfl
  · change algebraMapMvPolynomial_9 W (a + j) = _
    rw [algebraMapIdentity_546 W (by omega)]
    rfl

private lemma algebraicIndependent_48 : AlgebraicIndependent ℚ (adjoinRootPolynomial W) := by
  have : IsScalarTower ℤ ℚ (NumberFieldFinrankCondition_69 W) := IsScalarTower.of_algebraMap_eq fun z => by simp
  have hZImpl : AlgebraicIndependent ℤ (adjoinRootPolynomial W) := by
    rw [algebraMapIdentity_564]
    exact ((MvPolynomial.algebraicIndependent_X (R := ℤ) (σ := Fin (a + n))).map'
      (f := IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin (a + n)) ℤ) (NumberFieldFinrankCondition_69 W))
      (injectiveAlgebraMap_20 W)).comp _ finSumFinEquiv.injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  exact hZImpl.extendScalars ℚ

private lemma aevalGtElim (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (a + n + 1))) :
    aeval (algebraMapMvPolynomial_9 W) f ∈ gen fun o : Option (Fin a ⊕ Fin n) =>
      o.elim (AdjoinRoot.root _ : NumberFieldFinrankCondition_69 W) (adjoinRootPolynomial W) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rcases Nat.lt_or_ge t (a + n) with hNormEqLtOfLeOfLt | hNormEqLtOfLeOfLt
    · rcases Nat.lt_or_ge t a with addBoundCls | addBoundCls
      · exact ⟨some (Sum.inl ⟨t, addBoundCls⟩), by simp [adjoinRootPolynomial]⟩
      · refine ⟨some (Sum.inr ⟨t - a, by omega⟩), ?_⟩
        simp only [Option.elim_some, adjoinRootPolynomial, Sum.elim_inr, aeval_X]
        congr 1
        omega
    · have : t = a + n := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨none, by simp [this, algebraMapMvPolynomial_9]⟩
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma genEqTop_4 : (gen fun o : Option (Fin a ⊕ Fin n) =>
    o.elim (AdjoinRoot.root _ : NumberFieldFinrankCondition_69 W) (adjoinRootPolynomial W)) = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨D, p, hD, hp, hD0, hAdjoinMembership⟩ := supportedNeAeval W κ
  have hD' : D ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hD
  have : κ = aeval (algebraMapMvPolynomial_9 W) p / aeval (algebraMapMvPolynomial_9 W) D := by
    rw [eq_div_iff hD0, mul_comm]
    exact hAdjoinMembership
  rw [this]
  exact div_mem (aevalGtElim W p hp) (aevalGtElim W D hD')

private lemma isAlgebraicGen_3 (hW : W.Monic) :
    IsAlgebraic (gen (adjoinRootPolynomial W)) (AdjoinRoot.root _ : NumberFieldFinrankCondition_69 W) := by
  have hmem : ∀ r : MvPolynomial (Fin (a + n)) ℤ,
      algebraMap _ (NumberFieldFinrankCondition_69 W) r ∈ gen (adjoinRootPolynomial W) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C z =>
      have : algebraMap (MvPolynomial (Fin (a + n)) ℤ) (NumberFieldFinrankCondition_69 W) (C z) = (z : NumberFieldFinrankCondition_69 W) := by
        simp
      rw [this]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨finSumFinEquiv.symm i, ?_⟩)
      rw [algebraMapIdentity_564]
      simp
  let φ := (algebraMap (MvPolynomial (Fin (a + n)) ℤ) (NumberFieldFinrankCondition_69 W)).codRestrict
    (gen (adjoinRootPolynomial W)) hmem
  refine ⟨W.map φ, (hW.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (gen (adjoinRootPolynomial W)) (NumberFieldFinrankCondition_69 W)).comp φ =
      algebraMap (MvPolynomial (Fin (a + n)) ℤ) (NumberFieldFinrankCondition_69 W) := RingHom.ext fun r => rfl
  rw [this, ← Polynomial.aeval_def,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end adjoinRoot_15

attribute [local instance 2000] Ring.toIntAlgebra in
private lemma existsAlgebraMapMinor (hP : CharZeroMvPolynomialCondition_55) (hA : NumberFieldEqnConditionCondition) (a n : ℕ)
    (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ)) (hW : W.Monic)
    (hirr : Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) :
    ∃ P : SearchProcedureCarrier_2, mvPolynomialInProof_243 P.1 = aevalIdentity_20 (a + n) W ∧ P.check a (a + n) = true := by
  have : Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) := ⟨hirr⟩
  have : CharZero (NumberFieldFinrankCondition_69 W) := charZeroInProof_10 W
  obtain ⟨J, A, hcomp⟩ := hA (NumberFieldFinrankCondition_69 W) a n (adjoinRootPolynomial W) (AdjoinRoot.root _)
    (algebraicIndependent_48 W) (isAlgebraicGen_3 W hW) (genEqTop_4 W)
  exact hP (NumberFieldFinrankCondition_69 W) a n (algebraMapMvPolynomial_9 W) (aevalIdentity_20 (a + n) W) (aevalIdentityMemSupported_3 W)
    (by
      rw [aevalEqPolynomial_25,
        ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (aevalIdentityDvdF W hW) (supportedNeAeval W) J A hcomp

private lemma mvPolynomialIdentity_326 (hL : SearchProcedureMvPolynomialCondition) (c : List SearchProcedureCarrier_2) :
    mvPolynomialInProof_243 (c.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (c.map fun P => mvPolynomialInProof_243 P.1).prod := by
  induction c with
  | nil => simp [SearchProcedure.val]
  | cons P c ih => simp [mvPolynomialIdentity_141 hL, ih]

private lemma trueIdentity_2 (hL : SearchProcedureMvPolynomialCondition) (hP : CharZeroMvPolynomialCondition_55) (hA : NumberFieldEqnConditionCondition) (a n : ℕ)
    (w : List SearchProcedure) :
    ∃ c, searchProcedureFoldr (a, n, w) c = true := by
  obtain ⟨W, hW, hSubmoduleSystemEqBy⟩ := monicEqMvPolynomial_3 hL (a + n) w
  obtain ⟨submoduleInProof_90, hprodImpl, hWs⟩ := submoduleIdentity_91 (a + n) W hW
  have hP : ∀ V ∈ submoduleInProof_90, ∃ P : SearchProcedureCarrier_2, mvPolynomialInProof_243 P.1 = aevalIdentity_20 (a + n) V ∧
      P.check a (a + n) = true := fun V hV => existsAlgebraMapMinor hP hA a n V (hWs V hV).1 (hWs V hV).2
  obtain ⟨c, hc1, hc2Impl⟩ : ∃ c : List SearchProcedureCarrier_2, c.map (fun P => mvPolynomialInProof_243 P.1) =
      submoduleInProof_90.map (aevalIdentity_20 (a + n)) ∧ ∀ P ∈ c, P.check a (a + n) = true := by
    clear hprodImpl hWs
    induction submoduleInProof_90 with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons V submoduleInProof_90 ih =>
      obtain ⟨P, h1, h2⟩ := hP V List.mem_cons_self
      obtain ⟨c, hc1, hc2Impl⟩ := ih fun V' h => hP V' (List.mem_cons_of_mem _ h)
      refine ⟨P :: c, by simp [h1, hc1], ?_⟩
      intro P' hP'
      rcases List.mem_cons.1 hP' with rfl | hP'
      · exact h2
      · exact hc2Impl P' hP'
  refine ⟨c, ?_⟩
  simp only [searchProcedureFoldr, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, hc2Impl⟩
  rw [mvPolynomialEqZero_7 hL, mvPolynomialIdentity_100 hL, sub_eq_zero, mvPolynomialIdentity_326 hL, hc1, ← map_list_prod,
    hprodImpl, hSubmoduleSystemEqBy]

end MvPowerSeriesCondition

theorem decodeSearchProcedure_2 : ArithmeticSchemeSettingCondition_28 := by
  intro hP hL hA i
  rcases h : (decode i : Option (ℕ × ℕ × List SearchProcedure)) with _ | ⟨a, n, w⟩
  · exact ⟨0, by simp [decodeSearchProcedure, h]⟩
  · obtain ⟨c, hc⟩ := trueIdentity_2 hL hP hA a n w
    exact ⟨encode c, by simp [decodeSearchProcedure, h, hc]⟩

end Arithmetic.V.SchemeSetting
