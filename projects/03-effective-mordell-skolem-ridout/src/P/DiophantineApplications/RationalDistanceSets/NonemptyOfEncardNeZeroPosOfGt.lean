module
public import P.DiophantineApplications.RationalDistanceSets.LineOrCircleAlternative

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

private def corollariesInProof_471 (O z : ℂ) : ℂ := (z - O)⁻¹

private lemma corollariesEqZero_5 (O : ℂ) : corollariesInProof_471 O O = 0 := by
  simp [corollariesInProof_471]

private lemma injectiveInProof_175 (O : ℂ) : Function.Injective (corollariesInProof_471 O) := by
  intro z w h
  simpa [corollariesInProof_471] using h

private lemma normIdentity_79 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖corollariesInProof_471 O z - corollariesInProof_471 O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  rw [corollariesInProof_471, corollariesInProof_471, inv_sub_inv (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw),
    norm_div, norm_mul, sub_sub_sub_cancel_right, norm_sub_rev w z]

private lemma hzAddSubAddRightEqSub {O : ℂ} {S : Set ℂ}
    (hS : CorollariesCondition_6 S) (hO : O ∈ S) :
    CorollariesCondition_6 (corollariesInProof_471 O '' S) := by
  rintro _ ⟨z, hCoeffMemS, rfl⟩ _ ⟨w, hwS, rfl⟩
  obtain ⟨q, hq⟩ := hS z hCoeffMemS w hwS
  obtain ⟨q₁, hq₁⟩ := hS z hCoeffMemS O hO
  obtain ⟨q₂, hq₂⟩ := hS w hwS O hO
  rcases eq_or_ne z O with rfl | hzO
  · refine ⟨q₂⁻¹, ?_⟩
    rw [corollariesEqZero_5, zero_sub, norm_neg, corollariesInProof_471, norm_inv, hq₂, Rat.cast_inv]
  rcases eq_or_ne w O with rfl | hwO
  · refine ⟨q₁⁻¹, ?_⟩
    rw [corollariesEqZero_5, sub_zero, corollariesInProof_471, norm_inv, hq₁, Rat.cast_inv]
  refine ⟨q / (q₁ * q₂), ?_⟩
  rw [normIdentity_79 hzO hwO, hq, hq₁, hq₂, Rat.cast_div, Rat.cast_mul]

private lemma normIffMul {w d : ℂ} (hw : w ≠ 0) :
    ‖w - d‖ = ‖d‖ ↔ (d * w⁻¹).re = 1 / 2 := by
  have hn : w.re * w.re + w.im * w.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hw
    rwa [Complex.normSq_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    show d.re * (w.re / (w.re * w.re + w.im * w.im)) - d.im * (-w.im / (w.re * w.re + w.im * w.im))
      = (d.re * w.re + d.im * w.im) / (w.re * w.re + w.im * w.im) by ring, div_eq_iff hn]
  constructor <;> intro h <;> linarith

private lemma collinearInProof_2 {d : ℂ} {A : Set ℂ} (hd : d ≠ 0)
    (hA : ∀ u ∈ A, (d * u).re = 1 / 2) : Collinear ℝ A := by
  have hn : d.re * d.re + d.im * d.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hd
    rwa [Complex.normSq_apply] at h
  have hn' : d.re ^ 2 + d.im ^ 2 ≠ 0 := by rwa [sq, sq]
  refine (collinear_iff_exists_forall_eq_smul_vadd A).2
    ⟨⟨d.re / (2 * (d.re * d.re + d.im * d.im)), -d.im / (2 * (d.re * d.re + d.im * d.im))⟩,
      ⟨d.im, d.re⟩, fun u hu => ⟨(d.re * u.im + d.im * u.re) / (d.re * d.re + d.im * d.im), ?_⟩⟩
  have h := hA u hu
  rw [Complex.mul_re] at h
  rw [vadd_eq_add, Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (2 * d.re) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (-(2 * d.im)) * h

private lemma mulIdentity_1232 {d u₁ lamSubmodule : ℂ} {A : Set ℂ} (hA : Collinear ℝ A)
    (h₁ : u₁ ∈ A) (h₂ : lamSubmodule ∈ A) (hNeInProof : u₁ ≠ lamSubmodule) (hu₁ : (d * u₁).re = 1 / 2)
    (hu₂ : (d * lamSubmodule).re = 1 / 2) : ∀ u ∈ A, (d * u).re = 1 / 2 := by
  intro u hu
  obtain ⟨r, rfl⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hA.mem_affineSpan_of_mem_of_ne h₁ h₂ hu hNeInProof)
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, mul_add,
    mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, hu₁, hu₂]
  ring

theorem nonemptyOfEncardNeZeroPosOfGt : CorollariesCondition_295 := by
  intro B hL S T hS hTS hB ⟨c, ρ, hc⟩
  obtain ⟨O, hOT⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB).ne'
  have hordBound := hTS hOT
  have hρ : ρ = ‖O - c‖ := by rw [← hc O hOT, dist_eq_norm]
  have hd : c - O ≠ 0 := by
    intro h
    have hsub : T ⊆ {O} := fun z hz => by
      have h' := hc z hz
      rw [hρ, sub_eq_zero.mp h, sub_self, norm_zero, dist_eq_zero] at h'
      exact h'
    have h' := hB.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton O))
    exact absurd (Nat.cast_lt.mp (h'.trans_eq Nat.cast_one.symm)) (by omega)
  have encardEuclideanGeometry : ∀ z ∈ T, z ≠ O → ((c - O) * corollariesInProof_471 O z).re = 1 / 2 := fun z hz hzO => by
    refine (normIffMul (sub_ne_zero.mpr hzO)).1 ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc z hz, hρ, norm_sub_rev]
  have hcard : ((B + 6 : ℕ) : ℕ∞) < (corollariesInProof_471 O '' (T \ {O})).encard := by
    rw [(injectiveInProof_175 O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one hOT]
    calc (T \ {O}).encard + 1 ≤ ((B + 6 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((B + 7 : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨T'', hTHT_2, hTHT, hT''⟩ := hL _ _ (hzAddSubAddRightEqSub hS hordBound)
    (Set.image_mono fun z hz => hTS hz.1) (lt_of_le_of_lt (by gcongr; omega) hcard)
    (collinearInProof_2 hd (by rintro _ ⟨z, ⟨hzT, hzO⟩, rfl⟩; exact encardEuclideanGeometry z hzT hzO))
  have rangeInProof_117 : 1 < (corollariesInProof_471 O '' (T \ {O}) ∩ T'').encard := by
    refine lt_of_not_ge fun h => hcard.not_ge ?_
    calc (corollariesInProof_471 O '' (T \ {O})).encard
        ≤ (corollariesInProof_471 O '' (T \ {O}) ∩ T'' ∪ (corollariesInProof_471 O '' S \ T'')).encard := by
          refine Set.encard_le_encard fun u hu => ?_
          by_cases logNumberField_3 : u ∈ T''
          · exact Or.inl ⟨hu, logNumberField_3⟩
          · exact Or.inr ⟨Set.image_mono (fun z hz => hTS hz.1) hu, logNumberField_3⟩
      _ ≤ 1 + 4 := (Set.encard_union_le _ _).trans (add_le_add h hTHT)
      _ ≤ ((B + 6 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨u₁, lamSubmodule, ⟨⟨z₁, ⟨hLamSubmodule_5, hLamSubmodule_3⟩, rfl⟩, hu₁⟩, ⟨⟨z₂, ⟨hLamSubmodule_4, hLamSubmodule_2⟩, rfl⟩, hu₂⟩, hNeInProof⟩ :=
    Set.one_lt_encard_iff.1 rangeInProof_117
  have hLogBound_36 := mulIdentity_1232 hT'' hu₁ hu₂ hNeInProof (encardEuclideanGeometry z₁ hLamSubmodule_5 hLamSubmodule_3) (encardEuclideanGeometry z₂ hLamSubmodule_4 hLamSubmodule_2)
  have hzeroImpl : (0 : ℂ) ∉ T'' := fun h => by simpa using hLogBound_36 0 h
  refine ⟨{z ∈ S | dist z c = ρ}, fun z hz => hz.1, ?_, ⟨c, ρ, fun z hz => hz.2⟩⟩
  have hsub : insert 0 (corollariesInProof_471 O '' (S \ {z ∈ S | dist z c = ρ})) ⊆
      corollariesInProof_471 O '' S \ T'' := by
    rintro _ (rfl | ⟨z, ⟨hCoeffMemS, hz⟩, rfl⟩)
    · exact ⟨⟨O, hordBound, corollariesEqZero_5 O⟩, hzeroImpl⟩
    refine ⟨⟨z, hCoeffMemS, rfl⟩, fun h => hz ⟨hCoeffMemS, ?_⟩⟩
    have hzO : z ≠ O := by
      rintro rfl
      exact hzeroImpl (corollariesEqZero_5 z ▸ h)
    have h' := (normIffMul (sub_ne_zero.mpr hzO)).2 (hLogBound_36 _ h)
    rw [sub_sub_sub_cancel_right] at h'
    rw [dist_eq_norm, h', hρ, norm_sub_rev]
  have hnot : (0 : ℂ) ∉ corollariesInProof_471 O '' (S \ {z ∈ S | dist z c = ρ}) := by
    rintro ⟨z, ⟨hCoeffMemS, hz⟩, h⟩
    rw [← corollariesEqZero_5 O] at h
    exact hz ⟨hCoeffMemS, injectiveInProof_175 O h ▸ hc O hOT⟩
  have h := (Set.encard_le_encard hsub).trans hTHT
  rw [Set.encard_insert_of_notMem hnot, (injectiveInProof_175 O).encard_image] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h.trans_eq (by norm_num))

end Corollaries.RationalDistanceSets
