module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries
public import P.ResidueBoxFamilies.GaloisShiftParameters.QuantitativeLogCondition

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def toNatInProof_7 (β₁ η : ℝ) : ℕ := (artinLSeries_8 β₁ η).toNat

theorem toNatNonneg {β₁ η : ℝ} (hβ₁ : 0 < β₁) (hη : 0 < η) {n : ℕ} {f : ℤ → ℕ}
    (hf : ArtinLSeriesCondition_3 β₁ η n f) :
    (∀ k, f k ≠ 0 → 0 ≤ k ∧ k < toNatInProof_7 β₁ η) ∧ (toNatInProof_7 β₁ η : ℝ) * η < β₁ + η := by
  have hpos : (0 : ℝ) < β₁ / η := div_pos hβ₁ hη
  have hT : (0 : ℤ) < artinLSeries_8 β₁ η := by unfold artinLSeries_8; exact Int.ceil_pos.mpr hpos
  have hE : ((toNatInProof_7 β₁ η : ℕ) : ℤ) = artinLSeries_8 β₁ η := by unfold toNatInProof_7; exact Int.toNat_of_nonneg hT.le
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h0, hk1Impl⟩ := hf.2 k hk
    refine ⟨h0, ?_⟩
    rw [hE]
    have h2 : ((k : ℝ) + 1) ≤ β₁ / η := (le_div_iff₀ hη).mpr hk1Impl
    unfold artinLSeries_8
    rw [Int.lt_ceil]
    linarith
  · have hR : ((toNatInProof_7 β₁ η : ℕ) : ℝ) = ((artinLSeries_8 β₁ η : ℤ) : ℝ) := by rw [← hE, Int.cast_natCast]
    rw [hR]
    unfold artinLSeries_8
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (β₁ / η)) hη
    have h2 : β₁ / η * η = β₁ := div_mul_cancel₀ _ hη.ne'
    rw [add_mul, h2, one_mul] at h1
    exact h1

theorem univIdentity_99 (D : InjectiveNumData F) (n : ℕ) (t : Fin (D.CutOutInWeightContainsSpecial n)) :
    (Finset.univ.filter fun u => D.ρ n u = some t).card = D.Q n := by
  classical
  have hsetImpl : (Finset.univ.filter fun u => D.ρ n u = some t) =
      Finset.univ.image (fun r : Fin (D.Q n) => D.y n (t, r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      unfold InjectiveNumData.ρ at h
      split_ifs at h with hex
      · refine ⟨(Classical.choose hex).2, ?_⟩
        have hc := Classical.choose_spec hex
        have h' : (Classical.choose hex).1 = t := Option.some.inj h
        rw [← h']
        exact hc
    · rintro ⟨r, rfl⟩
      unfold InjectiveNumData.ρ
      split_ifs with hex
      · rw [D.injectiveInProof_139 n (Classical.choose_spec hex)]
      · exact absurd ⟨_, rfl⟩ hex
  rw [hsetImpl, Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd (D.injectiveInProof_139 n h)]
  simp

theorem valueNonneg_192 {G : Type*} (D : InjectiveNumData F) (naturalInProof_56 : ℕ)
    (hg : ∀ n t k, D.g n t k ≤ n) (τ : G) (b n j : ℕ) :
    0 ≤ cardInProof_34 (G := G) (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ τ b n j ∧
      cardInProof_34 (G := G) (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ τ b n j ≤ n := by
  have htermImpl : ∀ o : Option (Fin (D.CutOutInWeightContainsSpecial n)),
      0 ≤ artinLSeries_31 (artinLSeries_18 D naturalInProof_56 n) o j ∧ artinLSeries_31 (artinLSeries_18 D naturalInProof_56 n) o j ≤ n := by
    rintro (_ | t)
    · simp [artinLSeries_31]
    · simp only [artinLSeries_31, artinLSeries_18, evalEqZero_8]
      exact ⟨by positivity, by exact_mod_cast hg n t _⟩
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [cardInProof_34]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (htermImpl _).1)
  · calc (Fintype.card F : ℝ)⁻¹ * ∑ y, artinLSeries_31 (artinLSeries_18 D naturalInProof_56 n) (D.ρ n y) j
          ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _y : F, (n : ℝ) := by
            gcongr with y
            exact (htermImpl _).2
      _ = n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

theorem sumEqZeroMulZero {G : Type*} (D : InjectiveNumData F) (naturalInProof_56 : ℕ)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k) (τ : G) (b n j : ℕ) (hj : naturalInProof_56 ≤ j) :
    cardInProof_34 (G := G) (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ τ b n j = 0 := by
  simp only [cardInProof_34]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  generalize D.ρ n y = o
  cases o with
  | none => rfl
  | some t =>
    simp only [artinLSeries_31, artinLSeries_18, evalEqZero_8]
    have : D.g n t ((naturalInProof_56 : ℤ) - 1 - j) = 0 := by
      by_contra h
      have := hg n t _ h
      omega
    simp [this]

theorem sumMemRange_11 {G : Type*} (D : InjectiveNumData F) {β₁ η : ℝ} (hη : 0 < η) (n : ℕ)
    (hg : ∀ t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < toNatInProof_7 β₁ η) (hK : 1 ≤ D.CutOutInWeightContainsSpecial n) (J : ℕ)
    (hJImpl : toNatInProof_7 β₁ η ≤ J + 1) (τ : G) (b : ℕ) :
    η * ∑ j ∈ Finset.range (J + 1),
        cardInProof_34 (G := G) (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D (toNatInProof_7 β₁ η)) D.ρ τ b n j =
      (D.Q n * D.CutOutInWeightContainsSpecial n : ℕ) / (Fintype.card F : ℝ) * icoInProof_2 β₁ η (D.g n) := by
  classical
  let f : ℤ → ℝ := fun k => ∑ t, (D.g n t k : ℝ)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hKc : (D.CutOutInWeightContainsSpecial n : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.CutOutInWeightContainsSpecial n ≠ 0)
  have ha : ∀ j, cardInProof_34 (G := G) (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D (toNatInProof_7 β₁ η)) D.ρ τ b n j =
      (Fintype.card F : ℝ)⁻¹ * (D.Q n * f ((toNatInProof_7 β₁ η : ℤ) - 1 - j)) := by
    intro j
    simp only [cardInProof_34]
    rw [sumIdentity_260 (univIdentity_99 D n) (fun o => artinLSeries_31 (artinLSeries_18 D (toNatInProof_7 β₁ η) n) o j) rfl]
    rfl
  have h0 : ∀ k : ℤ, k < 0 → f k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have hNeInProof : D.g n t k ≠ 0 := fun h' => h (by rw [h']; simp)
    have := (hg t k hNeInProof).1
    omega
  have s1 : ∑ j ∈ Finset.range (J + 1), f ((toNatInProof_7 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (toNatInProof_7 β₁ η), f ((toNatInProof_7 β₁ η : ℤ) - 1 - j) := by
    symm
    refine Finset.sum_subset
      (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hJImpl)) fun j hj hJLeK => h0 _ ?_
    simp only [Finset.mem_range] at hj hJLeK
    omega
  have s2 : ∑ j ∈ Finset.range (toNatInProof_7 β₁ η), f ((toNatInProof_7 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (toNatInProof_7 β₁ η), f j := by
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_range_reflect (fun j : ℕ => f j) (toNatInProof_7 β₁ η))
    have := Finset.mem_range.mp hj
    show f _ = f _
    congr 1
    omega
  have s3Impl : ∑ j ∈ Finset.range (toNatInProof_7 β₁ η), f j = ∑ k ∈ Finset.Ico 0 (artinLSeries_8 β₁ η), f k := by
    refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all [Finset.mem_Ico, Finset.mem_range, toNatInProof_7]
  simp only [ha]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s1, s2, s3Impl]
  simp only [icoInProof_2, f]
  rw [← Finset.sum_div]
  push_cast
  field_simp

end ArtinLSeries.SubTranscendentalCondition
