module
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

namespace Corollaries.RationalDistanceSets

open Polynomial

private theorem powIdentity_623 {S : Set ℂ} (hS : Corollaries.CorollariesCondition_6 S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) {z : ℂ} (hz : z ∈ S) :
    ∃ p : ℚ × ℚ, (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hS z hz 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z hz 1 h1
  have e₀ := Complex.sq_norm (z - 0)
  have e₁ := Complex.sq_norm (z - 1)
  rw [hq₀, Complex.normSq_apply] at e₀
  rw [hq₁, Complex.normSq_apply] at e₁
  simp only [sub_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at e₀ e₁
  have hreImpl : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = z.re := by linear_combination (e₀ - e₁) / 2
  refine ⟨((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2), ?_, ?_⟩
  · push_cast
    exact hreImpl
  · push_cast
    linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + z.re) * hreImpl

private noncomputable def corollariesInProof_306 (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem monicInProof_20 (p : ℚ × ℚ) : (corollariesInProof_306 p).Monic := by
  unfold corollariesInProof_306
  monicity!

private theorem natDegreeIdentity_16 (p : ℚ × ℚ) : (corollariesInProof_306 p).natDegree = 2 := by
  unfold corollariesInProof_306
  compute_degree!

private theorem irreducibleInProof_10 {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (corollariesInProof_306 p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [natDegreeIdentity_16]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [corollariesInProof_306] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem injectiveInProof_137 : Function.Injective corollariesInProof_306 := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [corollariesInProof_306, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem zMemStarRingEnd {z z₀ : ℂ} (hreImpl : z.re = z₀.re)
    (himImpl : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 himImpl with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext hreImpl h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using hreImpl)
      (by simpa using h)))

theorem existsSubsetEncardEqOrder : EncardConditionCondition_2 := by
  intro B hH S hS h0 h1 hB
  by_contra hlt
  obtain ⟨T', hIsSquare, hCardIdentity_95⟩ :=
    Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hlt))
  obtain ⟨T, rfl⟩ := (Set.finite_of_encard_eq_coe hCardIdentity_95).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hCardIdentity_95
  have hTcard : T.card = 5 := by exact_mod_cast hCardIdentity_95
  have hTS : ∀ z ∈ T, z ∈ S ∧ z.im ≠ 0 := fun z hz ↦ hIsSquare hz
  have key : ∀ z, ∃ p : ℚ × ℚ, z ∈ S → (p.1 : ℝ) = z.re ∧ (p.2 : ℝ) = z.im ^ 2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨p, hp⟩ := powIdentity_623 hS h0 h1 hz
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose g hg using key
  have hSLeUniv : ∀ p ∈ T.image g, (T.filter (g · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card (t := {z₀, (starRingEnd ℂ) z₀}) fun z hz ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨hzT, hgzImpl⟩ := Finset.mem_filter.1 hz
    obtain ⟨hreImpl, himImpl⟩ := hg z (hTS z hzT).1
    obtain ⟨hPowEqPowLeOne_4, hIsSquare_2⟩ := hg z₀ (hTS z₀ hz₀).1
    exact zMemStarRingEnd (by rw [← hreImpl, ← hPowEqPowLeOne_4, hgzImpl]) (by rw [← himImpl, ← hIsSquare_2, hgzImpl])
  have h3 : 3 ≤ (T.image g).card := by
    have := Finset.card_le_mul_card_image T 2 hSLeUniv
    omega
  obtain ⟨V, hVsub, hCardEqCardImageLe⟩ := Finset.exists_subset_card_eq h3
  have hpos : ∀ p ∈ V, 0 < p.2 := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hVsub hp)
    have h := (hg w (hTS w hw).1).2
    have : (0 : ℝ) < ((g w).2 : ℝ) := by
      rw [h]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hTS w hw).2).symm
    exact_mod_cast this
  set f := ∏ p ∈ V, corollariesInProof_306 p with hf
  have hirr : ∀ p ∈ V, Irreducible (corollariesInProof_306 p) :=
    fun p hp ↦ irreducibleInProof_10 (hpos p hp)
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ hNeInProof ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ hNeInProof (injectiveInProof_137 ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (monicInProof_20 p)
      (monicInProof_20 q) hd ?_).symm
    rw [natDegreeIdentity_16, natDegreeIdentity_16]
  have hdegImpl : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ monicInProof_20 p]
    simp [natDegreeIdentity_16, hCardEqCardImageLe]
  have hinj : Set.InjOn (fun z ↦ (g z).1) {z ∈ S | z.im = 0} := by
    intro z hz w hw h
    apply Complex.ext
    · rw [← (hg z hz.1).1, ← (hg w hw.1).1]
      exact_mod_cast h
    · rw [hz.2, hw.2]
  have hsub : (fun z ↦ (g z).1) '' {z ∈ S | z.im = 0} ⊆ Prod.fst '' evalInProof_7 2 f := by
    rintro _ ⟨z, ⟨hCoeffMemS, hCongrDeriv⟩, rfl⟩
    have hsq : IsSquare (f.eval (g z).1) := by
      rw [hf, eval_prod]
      refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hVsub hp)
      obtain ⟨t, ht⟩ := hS z hCoeffMemS w (hTS w hw).1
      refine ⟨t, ?_⟩
      have e := Complex.sq_norm (z - w)
      rw [ht, Complex.normSq_apply] at e
      simp only [Complex.sub_re, Complex.sub_im, hCongrDeriv] at e
      apply Rat.cast_injective (α := ℝ)
      simp only [corollariesInProof_306, eval_add, eval_pow, eval_sub, eval_X, eval_C]
      push_cast
      rw [(hg z hCoeffMemS).1, (hg w (hTS w hw).1).1, (hg w (hTS w hw).1).2]
      linear_combination -e
    obtain ⟨y, hy⟩ := hsq
    exact ⟨((g z).1, y), show y ^ 2 = _ by rw [hy, sq], rfl⟩
  have hle := hinj.encard_image.symm.le.trans
    ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))
  exact (hB.trans_le (hle.trans (hH f hdegImpl hsep.squarefree))).false

end Corollaries.RationalDistanceSets
