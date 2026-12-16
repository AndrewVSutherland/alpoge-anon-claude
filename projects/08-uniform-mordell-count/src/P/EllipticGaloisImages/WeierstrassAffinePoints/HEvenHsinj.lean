module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Filter Topology

private lemma meromorphicOrderAtNonneg_3 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w :=
  (L.analyticOnNhd_derivWeierstrassP w hw).meromorphicOrderAt_nonneg

private lemma continuousAtDerivWeierstrassP (L : PeriodPair) {u t : ℂ}
    (h : u + t ∉ L.lattice) : ContinuousAt (fun w ↦ L.derivWeierstrassP (w + t)) u :=
  ContinuousAt.comp (g := L.derivWeierstrassP) (f := fun w ↦ w + t)
    (L.analyticOnNhd_derivWeierstrassP _ h).continuousAt (by fun_prop)

theorem hEvenHsinj : CorollariesCondition_351 := by
  intro hEvenInProof_3 argumentInProof_35 argumentInProof_10 dualInProof_78 L L' s hs hEven z hz
  obtain ⟨hle, hsL, hsinj, lInProof_2⟩ := hs
  have h0s : (0 : ℂ) ∉ s := fun h ↦ (hsL 0 h).2 (zero_mem _)
  set s' := insert (0 : ℂ) s with hs'
  have hLatticeEqBy_8 : ∀ t ∈ s', t ∈ L'.lattice := by
    simp only [hs', Finset.mem_insert, forall_eq_or_imp]
    exact ⟨zero_mem _, fun t ht ↦ (hsL t ht).1⟩
  have hTIdentity_3 : ∀ t ∈ s', ∀ t' ∈ s', t - t' ∈ L.lattice → t = t' := by
    intro t ht t' ht' h
    rcases Finset.mem_insert.1 ht with rfl | ht <;> rcases Finset.mem_insert.1 ht' with rfl | ht'
    · rfl
    · exact ((hsL t' ht').2 (by simpa using neg_mem h)).elim
    · exact ((hsL t ht).2 (by simpa using h)).elim
    · exact hsinj t ht t' ht' h
  have hLatticeEqBy_17 : ∀ x ∈ L'.lattice, ∃ t ∈ s', x - t ∈ L.lattice := by
    intro x hx
    rcases lInProof_2 x hx with h | ⟨t, ht, h⟩
    · exact ⟨0, Finset.mem_insert_self _ _, by simpa using h⟩
    · exact ⟨t, Finset.mem_insert_of_mem ht, h⟩
  set f : ℂ → ℂ := ∏ t ∈ s', fun u ↦ L.derivWeierstrassP (u + t) with hf
  have hfu : ∀ u, f u = L.derivWeierstrassP u * ∏ t ∈ s, L.derivWeierstrassP (u + t) := by
    intro u
    simp [hf, hs', Finset.prod_apply, Finset.prod_insert h0s]
  have hMeromorphicAtGt : ∀ t : ℂ, Meromorphic fun u ↦ L.derivWeierstrassP (u + t) := fun t ↦
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.2 L.meromorphic_derivWeierstrassP
  have hordImpl : ∀ u, meromorphicOrderAt f u =
      ∑ t ∈ s', meromorphicOrderAt L.derivWeierstrassP (u + t) := by
    intro u
    rw [hf, meromorphicOrderAt_prod fun t _ ↦ hMeromorphicAtGt t u]
    exact Finset.sum_congr rfl fun t _ ↦
      meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt
  have hrestImpl : ∀ u, ∀ t₀ ∈ s', (∀ t ∈ s'.erase t₀, u + t ∉ L.lattice) →
      ∀ a, a ≤ meromorphicOrderAt L.derivWeierstrassP (u + t₀) →
        a ≤ meromorphicOrderAt f u := by
    intro u t₀ ht₀ hoff a ha
    rw [hordImpl, ← Finset.add_sum_erase _ _ ht₀]
    exact le_add_of_le_of_nonneg ha
      (Finset.sum_nonneg fun t ht ↦ meromorphicOrderAtNonneg_3 L (hoff t ht))
  have hoff : ∀ u, ∀ t₀ ∈ s', u + t₀ ∈ L.lattice → ∀ t ∈ s'.erase t₀, u + t ∉ L.lattice := by
    intro u t₀ ht₀ h t ht h'
    obtain ⟨hNeInProof, ht⟩ := Finset.mem_erase.1 ht
    exact hNeInProof (hTIdentity_3 t ht t₀ ht₀ (by simpa using sub_mem h' h))
  have hoff' : ∀ u ∉ L'.lattice, ∀ t ∈ s', u + t ∉ L.lattice := fun u hu t ht h ↦
    hu (by simpa using sub_mem (hle h) (hLatticeEqBy_8 t ht))
  have hgf : ∀ u, meromorphicOrderAt L'.derivWeierstrassP u ≤ meromorphicOrderAt f u := by
    intro u
    by_cases hu : u ∈ L'.lattice
    · obtain ⟨t₀, ht₀, h⟩ := hLatticeEqBy_17 (-u) (neg_mem hu)
      have h' : u + t₀ ∈ L.lattice := by simpa [add_comm] using neg_mem h
      rw [(argumentInProof_35 L' u).1 hu]
      exact hrestImpl u t₀ ht₀ (hoff u t₀ ht₀ h') _ ((argumentInProof_35 L (u + t₀)).1 h').ge
    by_cases h2 : 2 * u ∈ L'.lattice
    · obtain ⟨m, hm⟩ := hEven
      have hx : -(((m + 1 : ℕ) : ℂ) * (2 * u)) ∈ L'.lattice := by
        rw [← nsmul_eq_mul]
        exact neg_mem (nsmul_mem h2 _)
      obtain ⟨t₀, ht₀, h⟩ := hLatticeEqBy_17 _ hx
      have hmul := dualInProof_78 L L' s ⟨hle, hsL, hsinj, lInProof_2⟩ _ h2
      have h2t : 2 * (u + t₀) ∈ L.lattice := by
        have e : 2 * (u + t₀) = -(((s.card : ℂ) + 1) * (2 * u)) -
            ((-(((m + 1 : ℕ) : ℂ) * (2 * u)) - t₀) + (-(((m + 1 : ℕ) : ℂ) * (2 * u)) - t₀)) := by
          rw [hm]
          push_cast
          ring
        rw [e]
        exact sub_mem (neg_mem hmul) (add_mem h h)
      rw [(argumentInProof_35 L' u).2.1 hu h2]
      exact hrestImpl u t₀ ht₀ (fun t ht ↦ hoff' u hu t (Finset.mem_of_mem_erase ht)) _
        ((argumentInProof_35 L (u + t₀)).2.1 (hoff' u hu t₀ ht₀) h2t).ge
    · rw [(argumentInProof_35 L' u).2.2 h2]
      exact hrestImpl u 0 (Finset.mem_insert_self _ _)
        (fun t ht ↦ hoff' u hu t (Finset.mem_of_mem_erase ht)) _
        (meromorphicOrderAtNonneg_3 L (hoff' u hu 0 (Finset.mem_insert_self _ _)))
  have hgtop : ∀ u, meromorphicOrderAt L'.derivWeierstrassP u ≠ ⊤ := by
    intro u
    by_cases hu : u ∈ L'.lattice
    · simp [(argumentInProof_35 L' u).1 hu]
    by_cases h2 : 2 * u ∈ L'.lattice
    · simp [(argumentInProof_35 L' u).2.1 hu h2]
    · simp [(argumentInProof_35 L' u).2.2 h2]
  have hfper : ∀ l ∈ L.lattice, ∀ u, f (u + l) = f u := by
    intro l hl u
    simp only [hf, Finset.prod_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [add_right_comm]
    exact L.derivWeierstrassP_add_coe (u + t) ⟨l, hl⟩
  have hDerivWeierstrassPIdentity : ∀ l ∈ L.lattice, ∀ u, L'.derivWeierstrassP (u + l) = L'.derivWeierstrassP u :=
    fun l hl u ↦ L'.derivWeierstrassP_add_coe u ⟨l, hle hl⟩
  have hMeromorphicIdentity : Meromorphic f := Meromorphic.prod fun t _ ↦ hMeromorphicAtGt t
  obtain ⟨c, hc⟩ := hEvenInProof_3 L f L'.derivWeierstrassP hMeromorphicIdentity L'.meromorphic_derivWeierstrassP
    hfper hDerivWeierstrassPIdentity hgtop hgf
  have hcont : ∀ u, (∀ t ∈ s, u + t ∉ L.lattice) →
      ContinuousAt (fun w ↦ ∏ t ∈ s, L.derivWeierstrassP (w + t)) u := fun u hu ↦
    tendsto_finsetProd _ fun t ht ↦ (continuousAtDerivWeierstrassP L (hu t ht)).tendsto
  have hc0 : c = ∏ t ∈ s, L.derivWeierstrassP t := by
    have h₁ : Tendsto (fun u ↦ u ^ 3 * f u) (𝓝[≠] 0)
        (𝓝 (-2 * ∏ t ∈ s, L.derivWeierstrassP (0 + t))) := by
      simp_rw [hfu, ← mul_assoc]
      exact (argumentInProof_10 L).2.mul ((hcont 0 fun t ht ↦ by simpa using (hsL t ht).2).tendsto.mono_left
        nhdsWithin_le_nhds)
    have h₂ : Tendsto (fun u ↦ u ^ 3 * f u) (𝓝[≠] 0) (𝓝 (c * -2)) := by
      refine ((argumentInProof_10 L').2.const_mul c).congr' ?_
      filter_upwards [hc 0] with u hu
      rw [hu]
      ring
    have := tendsto_nhds_unique h₁ h₂
    simp only [zero_add] at this
    linear_combination this / 2
  have hfz : ContinuousAt f z := by
    have hIntermediateFieldMembership : z ∉ L.lattice := by simpa using hoff' z hz 0 (Finset.mem_insert_self _ _)
    rw [show f = _ from funext hfu]
    exact (L.analyticOnNhd_derivWeierstrassP z hIntermediateFieldMembership).continuousAt.mul
      (hcont z fun t ht ↦ hoff' z hz t (Finset.mem_insert_of_mem ht))
  have hgzImpl : ContinuousAt (fun u ↦ c * L'.derivWeierstrassP u) z :=
    continuousAt_const.mul (L'.analyticOnNhd_derivWeierstrassP z hz).continuousAt
  have := tendsto_nhds_unique ((hfz.tendsto.mono_left nhdsWithin_le_nhds).congr' (hc z))
    (hgzImpl.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← hfu, this, hc0]

end Corollaries
