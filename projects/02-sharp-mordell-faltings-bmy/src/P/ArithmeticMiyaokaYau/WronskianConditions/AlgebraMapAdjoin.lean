import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem algebraMapAdjoin : FinrankConditionCutOutInWeight_3 := by
  intro T hb hI hm hL hc L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE A hA hf
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have fromBlocksIdentity := hb L Ω F t₀ hB X b S M hM.pre 2
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have li := hL L Ω F t₀ hB hg X b S M hM hE.primInProof
  have nd : ∀ β ∈ E, β ∈ S.rangeBound := fun β h => (Finset.mem_filter.mp (hE.mulMemOfReal.1 h)).1
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have main : ∀ β, ∃ c : Ω, β ∈ E → M.v (S.topInProof β).1 (M.par β) < b.1 c ∧
      (∀ a ∈ A, ∃ e, b.1 e ≤ b.1 c ∧ ParTopCondition M β (a * M.gen X β ^ 2 - algebraMap Ω F e)) ∧
      ∀ φ ∈ tailGt X b.1 2, (b.1 c < 1 → ∃ e, b.1 e ≤ b.1 c ∧ ParTopCondition M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)) →
        ∃ a ∈ gramEqDet (logHeightLeFinrank_2 b.1) A, ParTopCondition M β ((μ • φ - a) * M.gen X β ^ 2) := fun β => by
    by_cases hβ : β ∈ E
    swap
    · exact ⟨0, fun h => (hβ h).elim⟩
    obtain ⟨l, l1, l2Impl⟩ := hm L Ω F t₀ hB X b S M hM.pre β (nd β hβ)
    have expLeNorm : ∀ e, l (algebraMap Ω F e) = e := fun e => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, l1, smul_eq_mul, mul_one]
    have logLeMul : ∀ a ∈ M.idealMvPowerSeries β, b.1 (l a) ≤ 1 := fun a h => by
      simpa using b.1.map_add_le (l2Impl a h).1.le (b.algebraMapLeOne_2 (M.ev β a))
    obtain ⟨d, hd⟩ := hM.group (S.topInProof β).1 (M.par β)
    have d0 : b.1 d ≠ 0 := hd ▸ (map_ne_zero _).mpr fun h => by
      simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
    obtain ⟨c, c1, c2⟩ := Set.exists_max_image (insert (d / μ) ((fun a => l (a * M.gen X β ^ 2)) '' A)) b.1
      ((hf.image _).insert _) (Set.insert_nonempty _ _)
    have c3Impl : b.1 d < b.1 c := lt_of_lt_of_le (by
      rw [map_div₀, lt_div_iff₀ (pos_iff_ne_zero.mpr μb)]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr d0) hE.small.2) (c2 _ (.inl rfl))
    refine ⟨c, fun _ => ⟨hd ▸ c3Impl, fun a ha => ⟨_, c2 _ (.inr ⟨a, ha, rfl⟩), ?_⟩, fun φ hφ h => ?_⟩⟩
    · have m := (fromBlocksIdentity.1 a).mp (hA ha) β
      exact (l2Impl _ ((M.ring hC β).sub_mem m (M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β (logLeMul _ m)))).2.mpr (by simp [expLeNorm])
    have m := (fromBlocksIdentity.1 φ).mp hφ β
    have k1Impl : b.1 (l (φ * M.gen X β ^ 2)) ≤ b.1 c := by
      by_cases h1 : b.1 c < 1
      · obtain ⟨e, e1, e2⟩ := h h1
        have := (l2Impl _ ((id β).2.2.2.2.1 _ e2).1).2.mp e2
        rw [map_sub, expLeNorm, hd] at this
        simpa using b.1.map_add_le (this.trans c3Impl.le) e1
      · exact (logLeMul _ m).trans (not_lt.mp h1)
    have m1 := (id β).2.2.2.2.2.1 μ hE.small.2.le _ m
    rcases c1 with rfl | ⟨a, ha, rfl⟩
    · refine ⟨0, combEqZero, ?_⟩
      rw [sub_zero, smul_mul_assoc, (l2Impl _ m1).2, map_smul, smul_eq_mul, map_mul, hd, mul_comm]
      rwa [map_div₀, le_div_iff₀ (pos_iff_ne_zero.mpr μb)] at k1Impl
    · have k2Impl : b.1 (μ * (l (φ * M.gen X β ^ 2) / l (a * M.gen X β ^ 2))) ≤ 1 := by
        rw [map_mul, map_div₀]
        exact mul_le_one' hE.small.2.le (div_le_one_of_le₀ k1Impl zero_le)
      have k3 : l (a * M.gen X β ^ 2) ≠ 0 := (map_ne_zero _).mp (zero_le.trans_lt c3Impl).ne'
      refine ⟨_, spanIdentityEq k2Impl (aMembership_8 ha), ?_⟩
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc,
        (l2Impl _ ((M.ring hC β).sub_mem m1 ((id β).2.2.2.2.2.1 _ k2Impl _ ((fromBlocksIdentity.1 a).mp (hA ha) β)))).2]
      simp [mul_assoc, k3]
  choose c hc' using main
  have sub := Finset.filter_subset (fun β => b.1 (c β) < 1) E
  obtain ⟨S', M', P, p1, p2⟩ := hc L Ω F t₀ hB X b S M hM.pre (E.filter fun β => b.1 (c β) < 1) c
    ⟨hM, fun β h => nd β (sub h), fun β => by
      obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl β
      exact ⟨s, s1.1, s1.2, s2⟩, fun β _ => by
      obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl E hE.mulMemOfReal.1 (fun β h => (hE.mulMemOfReal.2 β (hE.mulMemOfReal.1 h)).mp h)
        fun β' => if β' = β then 1 else 0
      exact ⟨s, s1.1, s1.2, fun β' h => s2 β' (sub h)⟩⟩
    (fun β h => ⟨nd β (sub h), fun h' => ((T.loc.skel L S).2.2.2.2.1 hE.primInProof β (nd β (sub h))).1.mp (hE.mulMemOfReal.1 (sub h))
      (hE.mulMemOfReal.1 (sub h'))⟩) fun β h => ⟨(Finset.mem_filter.mp h).2, fun _ => (hc' β (sub h)).1⟩
  exact ⟨S', M', P, p1, fun a ha => (p2 a).mpr ⟨hA ha, fun β h => (hc' β (sub h)).2.1 a ha⟩, fun φ hφ β hβ =>
    (hc' β hβ).2.2 φ ((p2 φ).mp hφ).1 fun h => ((p2 φ).mp hφ).2 β (Finset.mem_filter.mpr ⟨hβ, h⟩)⟩

end Arithmetic.Parshin.Loc
