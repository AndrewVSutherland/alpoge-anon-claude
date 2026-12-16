import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem standardParts : DegreeLeCondition := by
  intro standard fieldInProof_7 parts maximalIdealEqLog degreeLeGenus k K _ _ _ _ hOne logHeightInProof_9 Q hQ hQNeHQmax
  classical
  obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Q := by
    by_contra hc
    push Not at hc
    exact hQNeHQmax (eq_top_iff.mpr fun x _ => hc x)
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ Q.zero_mem)
  have hQMembership : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  have htrans : Transcendental k u⁻¹ := by
    intro halg
    exact hu (((maximalIdealEqLog k K hOne).2.1 u).mpr (IsAlgebraic.inv_iff.mp halg) Q hQ)
  obtain ⟨hcov, hsub, hsup, -, -⟩ := standard k K hOne u⁻¹ htrans
  set t : K := u⁻¹ with ht
  set A := existsCharZeroIsAlgClosed_2 k t with hA
  set B := existsCharZeroIsAlgClosed_2 k t⁻¹ with hB
  have aevalInProof_86 : (A : Set K) ⊆ Q := (hsub Q hQ).mpr hQMembership
  have haffine := hcov.1
  have hAddIdentity_17 : IsDedekindDomain A.toSubring := haffine.isDedekindDomainInProof
  have hIsFractionRingEqHB : IsFractionRing A.toSubring K := haffine.fraction
  have onePointData : FiniteDimensional k (H A B) := (degreeLeGenus k K hOne logHeightInProof_9 t htrans).1
  have hSecondIdentity : ∀ j : ℕ, ∃ f : K, f - u ^ (j + 1) ∈ Q ∧
      ∀ W : ValuationSubring K, W ≠ Q → (A : Set K) ⊆ W → f ∈ W := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := parts K A.toSubring hAddIdentity_17 hIsFractionRingEqHB {Q} (fun _ => u ^ (j + 1)) 1
      (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact aevalInProof_86)
    refine ⟨f, by simpa using hf1 Q (Finset.mem_singleton_self Q), fun W hW hProjectiveVarietiesBound => ?_⟩
    exact hf2 W (by simpa using hW) hProjectiveVarietiesBound
  choose f hfQImpl hfW using hSecondIdentity
  have hOverIdentity_5 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → Over k W :=
    fun W hW c => hW (A.algebraMap_mem c)
  have hmem : ∀ j : ℕ, f j ∈ A ⊔ B := by
    intro j
    refine (hsup (f j)).mpr ⟨j + 1, ?_⟩
    have := (fieldInProof_7 K A.toSubring hAddIdentity_17 hIsFractionRingEqHB).1 A.toSubring le_rfl (t ^ (j + 1) * f j) ?_
    · exact this
    intro W hW
    by_cases hWLePow : W = Q
    · subst hWLePow
      have h1 : t ^ (j + 1) * f j = t ^ (j + 1) * (f j - u ^ (j + 1)) + 1 := by
        rw [ht, mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]; ring
      rw [h1]
      exact W.add_mem _ _ (W.mul_mem _ _ (W.pow_mem hQMembership _) (hfQImpl j)) W.one_mem
    · have htWImpl : t ∈ W := (hsub W (hOverIdentity_5 W hW)).mp hW
      exact W.mul_mem _ _ (W.pow_mem htWImpl _) (hfW j W hWLePow hW)
  let v : Fin (Module.finrank k (H A B) + 1) → H A B := fun i =>
    Submodule.Quotient.mk ⟨f i, hmem i⟩
  have hDepPos_3 : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, i0, hi0Impl⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  set s : K := ∑ i, g i • f i with hs
  have hsN : s ∈ A.toSubmodule ⊔ B.toSubmodule := by
    have hq : Submodule.Quotient.mk (p := (A.toSubmodule ⊔ B.toSubmodule).submoduleOf
        (A ⊔ B).toSubmodule) (∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule)) = 0 := by
      rw [← Submodule.mkQ_apply, map_sum, ← hg0]
      simp only [map_smul, Submodule.mkQ_apply, v]
    have := (Submodule.Quotient.mk_eq_zero _).mp hq
    change ((∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule) : (A ⊔ B).toSubmodule) : K) ∈
      A.toSubmodule ⊔ B.toSubmodule at this
    simpa [hs, Submodule.coe_sum] using this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsN
  have haAImpl : a ∈ A := ha
  have hStepEqLeISup : b ∈ B := hb
  refine ⟨b, ?_, ?_⟩
  ·
    intro hBMemRoots
    have hSMemQ : s ∈ Q := by rw [← hab]; exact Q.add_mem _ _ (aevalInProof_86 haAImpl) hBMemRoots
    have hdiff : s - ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      rw [hs, ← Finset.sum_sub_distrib]
      refine Q.sum_mem fun i _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Q.mul_mem _ _ (hQ _) (hfQImpl i)
    have hpQ : ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      have := sub_mem hSMemQ hdiff
      simpa using this
    have hNeInProof : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [hi0Impl]⟩
    set m := (Finset.univ.filter fun i => g i ≠ 0).max' hNeInProof with hm
    have hmneImpl : g m ≠ 0 := by
      have := (Finset.univ.filter fun i => g i ≠ 0).max'_mem hNeInProof
      simpa [hm] using this
    have hvu : 1 < Q.valuation u := by
      rw [← not_le, Q.valuation_le_one_iff]; exact hu
    have hvc : ∀ c : k, c ≠ 0 → Q.valuation (algebraMap k K c) = 1 := by
      intro c hc
      have hx : algebraMap k K c ≠ 0 := by simpa using hc
      apply le_antisymm ((Q.valuation_le_one_iff _).mpr (hQ c))
      have h2 := (Q.valuation_le_one_iff _).mpr (hQ c⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))).mp h2
    have htermImpl : ∀ i, g i ≠ 0 →
        Q.valuation (g i • u ^ ((i : ℕ) + 1)) = Q.valuation u ^ ((i : ℕ) + 1) := by
      intro i hi
      rw [Algebra.smul_def, map_mul, hvc _ hi, one_mul, map_pow]
    have hv0Impl : Q.valuation u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
    have hsum := Valuation.map_sum_eq_of_lt (v := Q.valuation) (s := Finset.univ)
      (f := fun i => g i • u ^ ((i : ℕ) + 1)) (Finset.mem_univ m) (by
        intro i hi
        have himImpl : i ≠ m := by simpa using hi
        rw [htermImpl m hmneImpl]
        by_cases hgi : g i = 0
        · rw [hgi, zero_smul, map_zero]
          exact zero_lt_iff.mpr (pow_ne_zero _ hv0Impl)
        · rw [htermImpl i hgi]
          have hle : i ≤ m := Finset.le_max' _ i (by simp [hgi])
          have hlt : (i : ℕ) < m := lt_of_le_of_ne hle (fun h => himImpl (Fin.ext h))
          exact pow_lt_pow_right₀ hvu (by omega))
    have := (Q.valuation_le_one_iff _).mpr hpQ
    rw [hsum] at this
    rw [htermImpl m hmneImpl] at this
    exact absurd this (not_le.mpr (one_lt_pow₀ hvu (by omega)))
  · intro Q' hQ' hFieldIdentity
    rcases hcov.2.2 Q' hFieldIdentity with hA' | hB'
    · have hs' : s ∈ Q' := by
        rw [hs]
        refine Q'.sum_mem fun i _ => ?_
        rw [Algebra.smul_def]
        exact Q'.mul_mem _ _ (hFieldIdentity _) (hfW i Q' hQ' hA')
      have : b = s - a := by rw [← hab]; ring
      rw [this]
      exact sub_mem hs' (hA' haAImpl)
    · exact hB' hStepEqLeISup

end Arithmetic.SmoothCurve
