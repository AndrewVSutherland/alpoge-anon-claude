import P.TranscendenceValuations.DualDerivationBases.PosLogLogHeight

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65.FinsumEqSingleUnitsSmulTheory
open IntermediateField FunctionFieldHeights Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem degreesLeUniv (X : PlaceImpl k E →₀ ℕ) {T : Finset (PlaceImpl k E)} (h : X.support ⊆ T) : (X.degree : ℤ) = ∑ v ∈ T, (X v : ℤ) := by
  rw [show X.degree = ∑ v ∈ X.support, X v from rfl, Finset.sum_subset h fun v _ m => Finsupp.notMem_support_iff.1 m, Nat.cast_sum]
theorem existsIsUnitFactorial (v : PlaceImpl k E) (n : ℤ) : v.WithTopCondition (v.valuationIdentity_2 ^ n) n := v.valuationIdentityIff_4.2 (Or.inr (by simp))
variable [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k E]
theorem valuationBound_4 {n : ℕ} {f : Fin n → E} (li : LinearIndependent k f) {a : PlaceImpl k E → ℤ} (h : ∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (a v)) (D : PlaceImpl k E →₀ ℕ) (l : D.degree < n) :
    ∃ g ≠ (0 : E), ∀ v : PlaceImpl k E, v.WithTopCondition g (D v + a v) := by
  choose α hα using fun (v : PlaceImpl k E) i => v.powerSeriesExpand (D v) (f i * v.valuationIdentity_2 ^ (-a v)) (((h i v).mul (existsIsUnitFactorial v _)).mono (add_neg_cancel _).ge)
  have nlImpl : ¬ LinearIndependent k fun i (p : Σ v : D.support, Fin (D v)) => α p.1 i p.2 := fun q => by
    have c := q.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at c
    simp only [Fintype.card_fin] at c
    rw [Finset.sum_coe_sort D.support fun v => D v] at c
    exact l.not_ge c
  obtain ⟨c, z, i₀, c0⟩ := Fintype.not_linearIndependent_iff.1 nlImpl
  refine ⟨∑ i, c i • f i, fun q => c0 (Fintype.linearIndependent_iff.1 li c q i₀), fun v => ?_⟩
  have z' : ∀ j, ∑ i, c i * α v i j = 0 := fun j => by
    have := congrFun z ⟨⟨v, Finsupp.mem_support_iff.2 j.pos.ne'⟩, j⟩
    simpa using this
  have e : ∑ i, c i • f i = (∑ i, c i • (f i * v.valuationIdentity_2 ^ (-a v) - ∑ j, α v i j • v.valuationIdentity_2 ^ (j : ℕ))) * v.valuationIdentity_2 ^ a v := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z', zero_smul, Finset.sum_const_zero, sub_zero, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← zpow_add₀ v.valuationIdentityNeZero_2, neg_add_cancel,
      zpow_zero, mul_one]
  rw [e]
  exact (PlaceImpl.WithTopCondition.mprInProof fun i _ => (hα v i).smul _).mul (existsIsUnitFactorial v _)
theorem existsCharZeroIsAlgClosed {f : E} (pairIdentity : f ≠ 0) {D D' : PlaceImpl k E →₀ ℕ} (h : ∀ v : PlaceImpl k E, v.WithTopCondition f (D' v + -D v)) : D'.degree ≤ D.degree := by
  classical
  let T := (placeDistinct_2 (k := k) f).toFinset ∪ (D.support ∪ D'.support)
  have a := placeEqZero (k := k) f
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v m => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 m)] at a
  have b : ∑ v ∈ T, ((D' v : ℤ) + -D v) ≤ ∑ v ∈ T, v.valuationIdentity f := Finset.sum_le_sum fun v _ => (v.valuationIff_3 pairIdentity).1 (h v)
  rw [a, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← degreesLeUniv D (Finset.subset_union_left.trans Finset.subset_union_right),
    ← degreesLeUniv D' (Finset.subset_union_right.trans Finset.subset_union_right)] at b
  omega
theorem top (D : PlaceImpl k E →₀ ℕ) (n : ℕ) (f : Fin n → E) (li : LinearIndependent k f) (h : ∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (-D v)) : n ≤ D.degree + 1 := by
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := E)
  obtain ⟨T, -, s⟩ := xMemZ (k := k) t
  obtain ⟨v, -⟩ := Finset.nonempty_of_sum_ne_zero (s.trans_ne (Nat.cast_ne_zero.2 (finrankBound_5 ht).ne'))
  have e : (D + Finsupp.single v 1).degree = D.degree + 1 := by simp
  refine not_lt.1 fun l => ?_
  obtain ⟨g, g0Impl, q⟩ := valuationBound_4 li h (D + Finsupp.single v 1) (e.trans_lt l)
  have := existsCharZeroIsAlgClosed g0Impl q
  omega
theorem valuationStrictBound_2 {t u : E} (h : ∀ v : PlaceImpl k E, v.WithTopCondition t 0 → v.WithTopCondition u 0) : ∃ d, LtImpl k t u d := by
  refine ⟨∑ v ∈ (placeDistinct_2 (k := k) u).toFinset, (v.valuationIdentity u).natAbs, fun v => ?_⟩
  rcases le_or_gt 0 (v.valuationIdentity t) with l | l
  · rw [min_eq_right l, mul_zero]
    exact h v (v.valuationIdentityIff_4.2 (Or.inr l))
  have a : (v.valuationIdentity u).natAbs ≤ ∑ v ∈ (placeDistinct_2 (k := k) u).toFinset, (v.valuationIdentity u).natAbs := by
    by_cases q : v.valuationIdentity u = 0
    · rw [q]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun v : PlaceImpl k E => (v.valuationIdentity u).natAbs) (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 q)
  generalize ∑ v ∈ (placeDistinct_2 (k := k) u).toFinset, (v.valuationIdentity u).natAbs = d at a ⊢
  have b : (d : ℤ) * v.valuationIdentity t ≤ d * -1 := mul_le_mul_of_nonneg_left (by omega) d.cast_nonneg
  rw [min_eq_left l.le]
  exact (v.valuationIdentity_16 u).mono (by omega)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem linearIndependentMemSubmodule {t : E} (ht : Transcendental k t) : ∃ (ω : Fin (asIdealEqP k t) → E) (d : Fin (asIdealEqP k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ ∀ j, LtImpl k t (ω j) (d j) := by
  have := finiteDimensionalInProof_2 ht
  have h : ∀ u : E, ∃ (y : k⟮t⟯ˣ) (d : ℕ), LtImpl k t (y • u) d := fun u => by
    obtain ⟨y, y0Impl, q⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {t}) k⟮t⟯ E).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
    exact ⟨Units.mk0 (algebraMap (Algebra.adjoin k {t}) k⟮t⟯ y) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 y0Impl), valuationStrictBound_2 fun v m => v.valuationSubringInProof_31 m q⟩
  choose y d h using h
  let b := Module.finBasis k⟮t⟯ E
  exact ⟨_, fun j => d (b j), b.linearIndependent.units_smul fun j => y (b j), fun j => h (b j)⟩

theorem prodLeSum (submoduleInProof_328 : submoduleInProof_65.LinearIndependentPlaceCondition) : submoduleInProof_65.DifferentiableContinuousCondition := by
  intro k E _ _ _ _ _ _
  have key : ∀ t : E, Transcendental k t → ∀ (ω : Fin (asIdealEqP k t) → E) (d : Fin (asIdealEqP k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, LtImpl k t (ω j) (d j)) → asIdealEqP k t ≤ ∑ j, d j + 1 ∧
      ∑ j, d j + 1 - asIdealEqP k t ∈ {g | ∀ D : PlaceImpl k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (-D v)} := fun t ht ω d li l => by
    have r := submoduleInProof_328 k E t ht ω d li l
    obtain ⟨f, a, b⟩ := r 0
    have c := top 0 _ f a b
    refine ⟨by omega, fun D => ?_⟩
    rw [show D.degree + 1 - (∑ j, d j + 1 - asIdealEqP k t) = D.degree + asIdealEqP k t - ∑ j, d j by omega]
    exact r D
  obtain ⟨t₀, h₀, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := E)
  obtain ⟨dimInProof_29, d₀, a₀, b₀⟩ := linearIndependentMemSubmodule h₀
  have one : ∀ D : PlaceImpl k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - genusImpl k E) → E, LinearIndependent k f ∧ ∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (-D v) :=
    Nat.sInf_mem ⟨_, (key t₀ h₀ dimInProof_29 d₀ a₀ b₀).2⟩
  refine ⟨fun D => ⟨one D, top D, fun D' l => ?_⟩, fun v => ?_, fun t ht ω d li l => ?_⟩
  · obtain ⟨f, a, b⟩ := one D
    exact (valuationBound_4 a b D' (by omega)).imp fun g h => ⟨h.1, fun v => (h.2 v).mono (sub_eq_add_neg _ _).le⟩
  · obtain ⟨f, a, b⟩ := one (Finsupp.single v (genusImpl k E + 1))
    have c : ∀ i, ∀ w : PlaceImpl k E, w ≠ v → w.WithTopCondition (f i) 0 := fun i w q => (b i w).mono (by simp [q])
    obtain ⟨i, q⟩ : ∃ i, ¬ v.WithTopCondition (f i) 0 := not_forall.1 fun h => by
      have := top 0 _ f a fun i w => (show w.WithTopCondition (f i) 0 from (eq_or_ne w v).elim (fun e => e ▸ h i) (c i w)).mono (by simp)
      simp only [Finsupp.degree_single, map_zero] at this
      omega
    obtain ⟨pairIdentity, q⟩ := not_or.1 (v.valuationIdentityIff_4.not.1 q)
    have s := placeIdentity (k := k) (f i)
    rw [finsum_eq_single _ v fun w m => max_eq_right (neg_nonpos.2 ((w.valuationIff_3 pairIdentity).1 (c i w m)))] at s
    have u := (v.valuationIff_3 pairIdentity).1 (b i v)
    rw [Finsupp.single_eq_same] at u
    exact ⟨f i, ⟨not_le.1 q, c i⟩, by omega⟩
  · obtain ⟨a, b⟩ := key t ht ω d li l
    have c : genusImpl k E ≤ _ := Nat.sInf_le b
    omega
end submoduleInProof_65.FinsumEqSingleUnitsSmulTheory
