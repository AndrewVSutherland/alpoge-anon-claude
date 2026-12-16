import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

namespace SupportSmulEqSupportMapRangeTheory

open IntermediateField
open scoped Classical

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] (i : k →+* k') (j : F →+* F')

theorem liftIdentity_8 {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'} (hD : RedAlgebraMapMapAlgebraMapOnFunData d' D)
    (hj : ∀ a, D (j a) = 0) (c : k') (a : F) : D (c • j a) = d' c • j a := by
  rw [Algebra.smul_def, Derivation.leibniz, hj, hD, smul_zero, zero_add, smul_eq_mul,
    Algebra.smul_def, mul_comm]

theorem finsuppIdentity_123 {ι : Type} (v : ι → F) {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'}
    (hD : RedAlgebraMapMapAlgebraMapOnFunData d' D) (hj : ∀ a, D (j a) = 0) (c : ι →₀ k') :
    D (Finsupp.linearCombination k' (j ∘ v) c) =
      Finsupp.linearCombination k' (j ∘ v) (Finsupp.mapRange d' (map_zero d') c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => liftIdentity_8 j hD hj _ _

theorem cMemRange_3 [CharZero k] [IsAlgClosed k] (ofSymmApply : IntermediateFieldAdjoinCondition_3) {c : k'}
    (hc : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) → d' c = 0) : c ∈ Set.range i := by
  let _ := i.toAlgebra
  have halg : IsAlgebraic k c := ((ofSymmApply k k').2 c).2 hc
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible (k := k)
    (minpoly.irreducible halg.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one (A := k) (x := c) h1
  exact ⟨y, hy⟩

variable {i j}

theorem finsuppMemRange {ι : Type} (v : ι → F)
    (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)) (c : ι →₀ k')
    (h : ∀ s, c s ∈ Set.range i) : Finsupp.linearCombination k' (j ∘ v) c ∈ Set.range j := by
  choose e he using h
  refine ⟨∑ s ∈ c.support, algebraMap k F (e s) * v s, ?_⟩
  rw [map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, hc, he, Algebra.smul_def]
  rfl

theorem xMemLinearMap {ι : Type} (v : ι → F)
    (hspanImpl : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v))) {x : F'}
    (hx : x ∈ Algebra.adjoin k' (Set.range j)) :
    x ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)) := by
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin k' (Set.range j)) := hx
  rw [Algebra.adjoin_eq_span] at hx'
  refine Submodule.span_le.2 ?_ hx'
  intro y hy
  have hclImpl : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j.toMonoidHom := by
    rw [Submonoid.closure_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := hclImpl hy
  exact hspanImpl a

theorem fMemRange_2 [CharZero k] [IsAlgClosed k] {ι : Type} (v : ι → F)
    (ofSymmApply : IntermediateFieldAdjoinCondition_3) (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a))
    (hgen : adjoin k' (Set.range j) = ⊤) (hli : LinearIndependent k' (j ∘ v))
    (hspanImpl : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)))
    (hlift : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) →
      ∃ D : Derivation ℤ F' F', RedAlgebraMapMapAlgebraMapOnFunData d' D ∧ ∀ a, D (j a) = 0)
    (f : F') (hf : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), RedAlgebraMapMapAlgebraMapOnFunData d' D →
      (∀ a, D (j a) = 0) → D f = 0) : f ∈ Set.range j := by
  have hinj : Function.Injective (Finsupp.linearCombination k' (j ∘ v)) := hli
  have hconst : ∀ p : ι →₀ k', (∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'),
      RedAlgebraMapMapAlgebraMapOnFunData d' D → (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) p) = 0) →
      Finsupp.linearCombination k' (j ∘ v) p ∈ Set.range j := by
    intro p hp
    refine finsuppMemRange v hc p fun s => cMemRange_3 i ofSymmApply fun d' hd' => ?_
    obtain ⟨D, hD, hDj⟩ := hlift d' hd'
    have h0 := hp d' D hD hDj
    rw [finsuppIdentity_123 j v hD hDj] at h0
    have h1 := hinj (h0.trans (map_zero _).symm)
    simpa using DFunLike.congr_fun h1 s
  obtain ⟨r, hr, s, hs, hfx⟩ := mem_adjoin_iff_div.1 (hgen ▸ mem_top : f ∈ adjoin k' (Set.range j))
  by_cases hs0 : s = 0
  · exact ⟨0, by rw [hfx, hs0, div_zero, map_zero]⟩
  obtain ⟨q₀, hq₀⟩ := xMemLinearMap v hspanImpl hs
  obtain ⟨p₀, hp₀⟩ := xMemLinearMap v hspanImpl hr
  have hex : ∃ n, ∃ p q : ι →₀ k', Finsupp.linearCombination k' (j ∘ v) q ≠ 0 ∧
      f * Finsupp.linearCombination k' (j ∘ v) q = Finsupp.linearCombination k' (j ∘ v) p ∧
      q.support.card = n :=
    ⟨_, p₀, q₀, hq₀ ▸ hs0, by rw [hq₀, hp₀, hfx, div_mul_cancel₀ r hs0], rfl⟩
  obtain ⟨p, q, hq0Impl, hpq, hn⟩ := Nat.find_spec hex
  have hPolynomialDistinct_2 : q ≠ 0 := by
    rintro rfl
    exact hq0Impl (map_zero _)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, q s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hPolynomialDistinct_2 (Finsupp.ext h)
  have hu : (q s₀)⁻¹ ≠ 0 := inv_ne_zero hs₀
  have hCastPosIdentity_2 : Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero hu hq0Impl
  have hpq' : f * Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) =
      Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • p) := by
    rw [map_smul, map_smul, mul_smul_comm, hpq]
  have hsupp : ((q s₀)⁻¹ • q).support = q.support := Finsupp.support_smul_eq hu
  have hLinearCombination : ((q s₀)⁻¹ • q) s₀ = 1 := by
    rw [Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hs₀]
  have hkill : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), RedAlgebraMapMapAlgebraMapOnFunData d' D →
      (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q)) = 0 := by
    intro d' D hD hDj
    by_contra hNeInProof
    have h1 := congrArg D hpq'
    rw [Derivation.leibniz, hf d' D hD hDj, smul_zero, add_zero, smul_eq_mul] at h1
    rw [finsuppIdentity_123 j v hD hDj] at hNeInProof h1
    rw [finsuppIdentity_123 j v hD hDj] at h1
    have hlt : (Finsupp.mapRange d' (map_zero d') ((q s₀)⁻¹ • q)).support.card <
        Nat.find hex := by
      rw [← hn, ← hsupp]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset Finsupp.support_mapRange).2 ⟨s₀, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, hLinearCombination]
        exact one_ne_zero
      · rw [Finsupp.mem_support_iff, not_not, Finsupp.mapRange_apply, hLinearCombination,
          Derivation.map_one_eq_zero]
    exact Nat.find_min hex hlt ⟨_, _, hNeInProof, h1, rfl⟩
  obtain ⟨a, ha⟩ := hconst _ hkill
  obtain ⟨a', ha'⟩ := hconst ((q s₀)⁻¹ • p) fun d' D hD hDj => by
    rw [← hpq', Derivation.leibniz, hf d' D hD hDj, hkill d' D hD hDj, smul_zero, smul_zero,
      add_zero]
  refine ⟨a' / a, ?_⟩
  rw [map_div₀, ha, ha', ← hpq', mul_div_cancel_right₀ _ hCastPosIdentity_2]

end SupportSmulEqSupportMapRangeTheory

open SupportSmulEqSupportMapRangeTheory in
theorem unfoldCharZero : CoreConditionCondition_5 := by
  unfold CoreConditionCondition_5 IsAlgClosedDerivationCondition_3
  intro _ ofSymmApply hA k F k' F' _ _ _ hF _ _ _ _ i j hE f hf
  have := hF.isAlgClosedInProof
  have := hF.charZeroInProof
  obtain ⟨-, -, -, hli, -, -, -, hderImpl⟩ := hA k F k' F' i j hE
  set b := Module.Basis.ofVectorSpace k F
  refine fMemRange_2 b ofSymmApply hE.comm hE.gen (hli _ _ b.linearIndependent) ?_ ?_ f hf
  · intro a
    rw [Finsupp.range_linearCombination]
    have h := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [← h, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Algebra.smul_def, map_mul, hE.comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro d' hd'
    obtain ⟨D, hD, hDj⟩ := hderImpl 0 0 d' (fun c => by simp) (fun c => by simp [hd'])
    exact ⟨D, hD, fun a => by simp [hDj]⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli
