import Mathlib
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield

set_option autoImplicit false

namespace OptimalSubvarieties.K

open MvPolynomial Finset

theorem algebraMapIdentity_28 (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F)
    (hy : AlgebraicIndependent C y) (v : κ → F) : ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := C) (s := Set.range y) hy.to_subtype_range
  obtain ⟨v', hvImpl⟩ : ∃ v' : F → F, ∀ k, v' (y k) = v k := ⟨Function.extend y v 0, fun k => hy.injective.extend_apply ..⟩
  let f : MvPolynomial t C →ₐ[C] F := MvPolynomial.aeval Subtype.val
  let g : MvPolynomial t C →ₐ[C] TrivSqZeroExt F F := MvPolynomial.aeval fun s => .inl s.1 + .inr (v' s.1)
  have hfg : (TrivSqZeroExt.fstHom C F F).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial t C) F := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial t C) (TrivSqZeroExt F F) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t C) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial t C) F :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl F)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial t C) F
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t C)) F :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t C)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial t C)) F
  have := Algebra.FormallySmooth.comp (MvPolynomial t C) (FractionRing (MvPolynomial t C)) F
  obtain ⟨φ, h1⟩ : ∃ φ : F →ₐ[MvPolynomial t C] TrivSqZeroExt F F, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ F)
      ⟨(TrivSqZeroExt.fstHom C F F).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩) ⟨2, TrivSqZeroExt.kerIdeal_sq F F⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm], fun k => ?_⟩
  · have := h2 (algebraMap C _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · simpa [f, g, hvImpl] using congrArg TrivSqZeroExt.snd (h2 (.X ⟨y k, ht ⟨k, rfl⟩⟩))

section RangeIsAlgClosedCondition
variable {k F ι : Type} [Field k] [Field F] [Algebra k F]

theorem aevalIdentity_155 [Fintype ι] (D : Derivation k F F) (y : ι → F) (G : MvPolynomial ι k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p i hp => simp [hp, add_mul, sum_add_distrib, Pi.single_apply, apply_ite (aeval y), mul_sum, mul_assoc]

theorem finsuppMemSupport_3 {G : MvPolynomial ι k} {j : ι} {m : ι →₀ ℕ} (h : m ∈ (pderiv j G).support) :
    m + Finsupp.single j 1 ∈ G.support :=
  mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv G m ▸ mem_support_iff.1 h))

theorem pderivLeTotalDegree_6 {G : MvPolynomial ι k} (j : ι) {d : ℕ} (h : G.totalDegree ≤ d + 1) : (pderiv j G).totalDegree ≤ d :=
  Finset.sup_le fun m hm => by
    have := (le_totalDegree (finsuppMemSupport_3 hm)).trans h
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
    omega

theorem pderivSubsetVars_2 {G : MvPolynomial ι k} (j : ι) : (pderiv j G).vars ⊆ G.vars := fun i hi => by
  obtain ⟨m, a, b⟩ := (mem_vars i).1 hi
  exact (mem_vars i).2 ⟨_, finsuppMemSupport_3 a, Finsupp.support_mono le_self_add b⟩

theorem jNotMemVars [CharZero k] {G : MvPolynomial ι k} {j : ι} (h : pderiv j G = 0) : j ∉ G.vars := fun hj => by
  obtain ⟨m, a, b⟩ := (mem_vars j).1 hj
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 b)))
  exact mul_ne_zero (mem_support_iff.1 a) (Nat.cast_add_one_ne_zero _) (by rw [← coeff_pderiv, h]; simp)

theorem gEqZero_20 {x : ι → F} {I : Finset ι} (hI : AlgebraicIndependent k (fun i : I => x i))
    {G : MvPolynomial ι k} (hvImpl : G.vars ⊆ I) (hz : aeval x G = 0) : G = 0 := by
  classical
  obtain ⟨p, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range G (Subtype.val : I → ι) Subtype.val_injective
    (by intro i hi; exact ⟨⟨i, hvImpl hi⟩, rfl⟩)
  rw [aeval_rename] at hz
  rw [algebraicIndependent_iff.1 hI p hz, map_zero]

theorem varsEqAeval [CharZero k] [DecidableEq ι] {x : ι → F} {I : Finset ι} (hI : AlgebraicIndependent k (fun i : I => x i))
    {j : ι} (hj : j ∉ I) (hDepPos_3 : ¬ AlgebraicIndependent k (fun i : (insert j I : Finset ι) => x i)) :
    ∃ G : MvPolynomial ι k, G.vars ⊆ insert j I ∧ aeval x G = 0 ∧ aeval x (pderiv j G) ≠ 0 := by
  classical
  have hex : ∃ d, ∃ G : MvPolynomial ι k, G ≠ 0 ∧ G.totalDegree = d ∧ G.vars ⊆ insert j I ∧ aeval x G = 0 := by
    rw [algebraicIndependent_iff] at hDepPos_3
    push Not at hDepPos_3
    obtain ⟨p, hpz, hp0⟩ := hDepPos_3
    refine ⟨_, rename Subtype.val p, ?_, rfl, ?_, ?_⟩
    · exact (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 hp0
    · intro i hi
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
      exact l.2
    · rw [aeval_rename]
      exact hpz
  obtain ⟨G, hG0Impl, differentiableAtInProof_33, hEqInProof_36, mvPolynomialEval_42⟩ := Nat.find_spec hex
  refine ⟨G, hEqInProof_36, mvPolynomialEval_42, fun hpz => ?_⟩
  by_cases hp0 : pderiv j G = 0
  · have hOneBound_32 : j ∉ G.vars := jNotMemVars hp0
    have hSupportEqBy_2 : G.vars ⊆ I := fun i hi => by
      rcases Finset.mem_insert.1 (hEqInProof_36 hi) with rfl | h
      · exact absurd hi hOneBound_32
      · exact h
    exact hG0Impl (gEqZero_20 hI hSupportEqBy_2 mvPolynomialEval_42)
  · have hd1Impl : 1 ≤ G.totalDegree := by
      by_contra h0
      push Not at h0
      have hc : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (by omega)
      exact hp0 (by rw [hc, pderiv_C])
    have hlt : (pderiv j G).totalDegree < Nat.find hex := by
      have := pderivLeTotalDegree_6 (G := G) j (d := G.totalDegree - 1) (by omega)
      omega
    exact Nat.find_min hex hlt ⟨pderiv j G, hp0, rfl, (pderivSubsetVars_2 j).trans hEqInProof_36, hpz⟩

end RangeIsAlgClosedCondition

theorem evalEqDerivation : ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ finiteIndexInProof : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * finiteIndexInProof k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = finiteIndexInProof k := by
  intro κ _ K ξ finiteIndexInProof h
  classical
  obtain ⟨I, hI, hmax⟩ : ∃ I : Finset κ, AlgebraicIndependent K (fun i : I => ξ i) ∧
      ∀ j, j ∉ I → ¬ AlgebraicIndependent K (fun i : (insert j I : Finset κ) => ξ i) := by
    obtain ⟨I, hI, hm⟩ := Finset.exists_max_image
      (Finset.univ.powerset.filter fun I : Finset κ => AlgebraicIndependent K (fun i : I => ξ i)) Finset.card
      ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, algebraicIndependent_empty_type⟩⟩
    refine ⟨I, (Finset.mem_filter.1 hI).2, fun j hj hind => ?_⟩
    have := hm (insert j I) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hind⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  obtain ⟨D, hD⟩ := algebraMapIdentity_28 K ℂ I (fun i : I => ξ i) hI (fun i => finiteIndexInProof i)
  have hValueEqZero_19 : ∀ j, D (ξ j) = finiteIndexInProof j := by
    intro j
    by_cases hj : j ∈ I
    · exact hD ⟨j, hj⟩
    obtain ⟨G, hEqInProof_36, mvPolynomialEval_42, inlInProof_58⟩ := varsEqAeval hI hj (hmax j hj)
    have c1 := aevalIdentity_155 D ξ G
    rw [mvPolynomialEval_42, map_zero] at c1
    have hov : Over K (map K.subtype G) := fun m => by rw [coeff_map]; exact (G.coeff m).2
    have logHeightLeFinrank : ∀ Q : MvPolynomial κ K, eval ξ (map K.subtype Q) = aeval ξ Q := fun Q => by
      rw [eval_map, aeval_def]
      rfl
    have c2 := h (map K.subtype G) hov (by rw [logHeightLeFinrank]; exact mvPolynomialEval_42)
    simp only [pderiv_map, logHeightLeFinrank] at c2
    have c3Impl : ∑ l, aeval ξ (pderiv l G) * (D (ξ l) - finiteIndexInProof l) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← c1, c2, sub_zero]
    rw [Finset.sum_eq_single j (fun l _ hlj => ?_) (by simp)] at c3Impl
    · exact sub_eq_zero.1 ((mul_eq_zero.1 c3Impl).resolve_left inlInProof_58)
    · by_cases hl : l ∈ I
      · rw [hD ⟨l, hl⟩, sub_self, mul_zero]
      · have hlv : l ∉ G.vars := fun h' => by
          rcases Finset.mem_insert.1 (hEqInProof_36 h') with h'' | h''
          · exact hlj h''
          · exact hl h''
        rw [pderiv_eq_zero_of_notMem_vars hlv, map_zero, zero_mul]
  let D' : Derivation ℚ ℂ ℂ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => show D ((q : ℂ) * z) = (q : ℂ) * D z by
        have h0 : D (q : ℂ) = 0 := D.map_algebraMap (⟨(q : ℂ), SubfieldClass.ratCast_mem K q⟩ : K)
        rw [Derivation.leibniz, h0]
        simp
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  exact ⟨D', fun t ht => D.map_algebraMap (⟨t, ht⟩ : K), hValueEqZero_19⟩


def toC (C : Subfield ℂ) (D : Derivation ℚ ℂ ℂ) (h : ∀ t ∈ C, D t = 0) : Derivation C ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    rw [Derivation.leibniz, h _ c.2]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem zBound_2 : ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧
    IsAlgClosed C ∧ (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ sSupAlgebraicIndependent C x := by
  intro z D
  classical
  let C : Subfield ℂ :=
    { carrier := {t | ∀ j, D j t = 0}
      mul_mem' := fun {a b} ha hb j => by simp [Derivation.leibniz, ha j, hb j]
      add_mem' := fun {a b} ha hb j => by simp [ha j, hb j]
      one_mem' := fun j => (D j).map_one_eq_zero
      zero_mem' := fun j => (D j).map_zero
      neg_mem' := fun {a} ha j => by simp [ha j]
      inv_mem' := fun a ha j => by simp [Derivation.leibniz_inv, ha j] }
  have hC : ∀ t, t ∈ C ↔ ∀ j, D j t = 0 := fun t => Iff.rfl
  have nextCoeffInProof : ∀ j, ∀ t ∈ C, D j t = 0 := fun j t ht => ht j
  let ElimCardValuationSubringCondition : Fin z → Derivation C ℂ ℂ := fun j => toC C (D j) (nextCoeffInProof j)
  have cl : ∀ w : ℂ, IsAlgebraic C w → w ∈ C := fun w hw j => by
    have := (ElimCardValuationSubringCondition j).comp_aeval_eq w (minpoly C w)
    rw [minpoly.aeval, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left
      ((minpoly.irreducible hw.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval C w))
  have hac : IsAlgClosed C := .of_exists_root _ fun q _ i => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q i.degree_pos.ne'
    refine ⟨⟨w, cl w ⟨q, i.ne_zero, hw⟩⟩, (map_eq_zero (algebraMap C ℂ)).1 ?_⟩
    exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ q).symm.trans hw
  have hlift : ∀ (κ : Type) (P : MvPolynomial κ ℂ), Over C P → ∃ Q : MvPolynomial κ C, map C.subtype Q = P := by
    intro κ P hP
    refine ⟨∑ m ∈ P.support, monomial m (⟨P.coeff m, hP m⟩ : C), ?_⟩
    rw [map_sum]
    simp only [map_monomial]
    exact P.as_sum.symm
  refine ⟨C, hC, hac, ?_, ?_⟩
  · intro κ _ P x hP j
    obtain ⟨Q, rfl⟩ := hlift κ P hP
    have logHeightLeFinrank : ∀ R : MvPolynomial κ C, eval x (map C.subtype R) = aeval x R := fun R => by
      rw [eval_map, aeval_def]
      rfl
    simp only [pderiv_map, logHeightLeFinrank]
    exact aevalIdentity_155 (ElimCardValuationSubringCondition j) x Q
  · intro κ _ x hlinImpl
    obtain ⟨I, hI, hmax⟩ : ∃ I : Finset κ, AlgebraicIndependent C (fun i : I => x i) ∧
        ∀ j, j ∉ I → ¬ AlgebraicIndependent C (fun i : (insert j I : Finset κ) => x i) := by
      obtain ⟨I, hI, hm⟩ := Finset.exists_max_image
        (Finset.univ.powerset.filter fun I : Finset κ => AlgebraicIndependent C (fun i : I => x i)) Finset.card
        ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, algebraicIndependent_empty_type⟩⟩
      refine ⟨I, (Finset.mem_filter.1 hI).2, fun j hj hind => ?_⟩
      have := hm (insert j I) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hind⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
    have hkeyImpl : ∀ k, k ∉ I → ∃ G : MvPolynomial κ C, G.vars ⊆ insert k I ∧ aeval x G = 0 ∧
        aeval x (pderiv k G) ≠ 0 := fun k hk => varsEqAeval hI hk (hmax k hk)
    choose G hEqInProof_36 mvPolynomialEval_42 inlInProof_58 using hkeyImpl
    have hrel : ∀ k (hk : k ∉ I) (j : Fin z), aeval x (pderiv k (G k hk)) * D j (x k) +
        ∑ m ∈ I, aeval x (pderiv m (G k hk)) * D j (x m) = 0 := by
      intro k hk j
      have c1 := aevalIdentity_155 (ElimCardValuationSubringCondition j) x (G k hk)
      rw [mvPolynomialEval_42, map_zero] at c1
      have c2 : ∑ m, aeval x (pderiv m (G k hk)) * (ElimCardValuationSubringCondition j) (x m) =
          ∑ m ∈ insert k I, aeval x (pderiv m (G k hk)) * (ElimCardValuationSubringCondition j) (x m) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
        have algebraMapInProof_147 : m ∉ (G k hk).vars := fun h' => hm (hEqInProof_36 k hk h')
        rw [pderiv_eq_zero_of_notMem_vars algebraMapInProof_147, map_zero, zero_mul]
      rw [c2, Finset.sum_insert hk] at c1
      exact c1.symm
    have hw : LinearIndependent ℂ (fun j (m : I) => D j (x m)) := by
      rw [Fintype.linearIndependent_iff] at hlinImpl ⊢
      intro c hc i
      apply hlinImpl c ?_ i
      funext k
      have hcmImpl : ∀ m ∈ I, ∑ j, c j * D j (x m) = 0 := fun m hm => by
        have := congrFun hc ⟨m, hm⟩
        simpa [Finset.sum_apply, smul_eq_mul] using this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hk : k ∈ I
      · exact hcmImpl k hk
      · have ha := inlInProof_58 k hk
        apply (mul_right_inj' ha).1
        rw [mul_zero, Finset.mul_sum]
        have e1 : ∀ j, aeval x (pderiv k (G k hk)) * (c j * D j (x k)) =
            -(c j * ∑ m ∈ I, aeval x (pderiv m (G k hk)) * D j (x m)) := fun j => by
          linear_combination c j * hrel k hk j
        rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_neg_distrib, neg_eq_zero]
        have e2 : ∑ j, c j * ∑ m ∈ I, aeval x (pderiv m (G k hk)) * D j (x m) =
            ∑ m ∈ I, aeval x (pderiv m (G k hk)) * ∑ j, c j * D j (x m) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
        rw [e2]
        exact Finset.sum_eq_zero fun m hm => by rw [hcmImpl m hm, mul_zero]
    have h1 : z ≤ I.card := by
      have := hw.fintype_card_le_finrank
      simpa using this
    have h2 : I.card ≤ sSupAlgebraicIndependent C x := by
      apply le_csSup
      · refine ⟨Fintype.card κ, ?_⟩
        rintro n ⟨j, hj⟩
        have hinj : Function.Injective j := fun a b e => hj.injective (by simp [Function.comp, e])
        simpa using Fintype.card_le_of_injective j hinj
      · refine ⟨fun i => (I.equivFin.symm i : κ), ?_⟩
        exact hI.comp _ I.equivFin.symm.injective
    omega

theorem supportMemIdeal : OptimalSubvarieties.MvPolynomialSpanBoundCondition := ⟨evalEqDerivation, zBound_2⟩

end OptimalSubvarieties.K
