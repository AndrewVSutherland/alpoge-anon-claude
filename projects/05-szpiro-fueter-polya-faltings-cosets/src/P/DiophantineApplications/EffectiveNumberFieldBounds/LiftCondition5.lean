module

public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition2
public import P.DiophantineApplications.RationalDistanceHeights.IsFractionRingDivSurjective
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open AbcStatement Arithmetic.V.EffectiveForm

private theorem exceptionalInProof {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : Exceptional e t) (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

open scoped Classical in
theorem liftCondition_93 : LiftCondition_131 := by
  intro G G' hL hprodImpl hcountImpl g F _ _ τ p hF hp hp0 hph z hsq
  have hG := hL.1
  have hB : G (g + 4) ≤ G^[5] g := hG.powBoundInProof_4 (hG.addLeMax 4 g)
  have hgB : g + 4 ≤ G (g + 4) := (Nat.le_add_right _ 2).trans (hG.addBound_4 _)
  have expInProof_148 : 16 ≤ G^[5] g :=
    hG.up ((by norm_num : 16 ≤ 1000).trans (hG.powBoundInProof_7 g)) (by norm_num)
  have hfinalImpl : 16 * G (g + 4) ≤ G' g := hL.le (hG.mulLeMax expInProof_148 hB) (by norm_num)
  have hMulBound_24 : (g : ℝ) ≤ ((g + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right g 4
  have hLieIdentity := isFractionRingDivSurjective F τ
  have hτ : Function.Injective fun i => τ (p i) := τ.injective.comp hp
  by_cases hz : ∃ i, z = p i
  ·
    obtain ⟨i, rfl⟩ := hz
    right
    have : (g : ℝ) ≤ G' g := by exact_mod_cast (by omega : g ≤ 16 * G (g + 4)).trans hfinalImpl
    exact (hph i).trans this
  push Not at hz
  have hPowEqPolynomial_2 : z ∉ Finset.univ.image p := by simpa [eq_comm] using hz
  have hSubgroupIdentity : τ z ∉ Finset.univ.image fun i => τ (p i) := by
    simpa [τ.injective.eq_iff, eq_comm] using hz
  have hcard : (Finset.univ.image p).card = 4 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hCardinalEqCard : (Finset.univ.image fun i => τ (p i)).card = 4 := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have hEquivIdentity_3 := hprodImpl (g + 4) F (Finset.univ.image p) (Finset.univ.image fun i => τ (p i))
    (hF.mono (Nat.le_add_right g 4)) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (by simpa using hp0)
    (by simpa using hp0) (by omega) (by omega)
    (by simpa using fun i => (hph i).trans hMulBound_24)
    (by simpa [hLieIdentity] using fun i => (hph i).trans hMulBound_24) z hPowEqPolynomial_2 (τ z) hSubgroupIdentity
  rcases hEquivIdentity_3 with hex | hEquivIdentity_3
  · exact Or.inl (exceptionalInProof hex (by omega))
  right
  have hNatDegreeEqHcount := hcountImpl (g + 4) F 4 p (fun i => τ (p i)) (by norm_num) (by omega) hp hτ
    (fun i => (hph i).trans hMulBound_24) (fun i => by rw [hLieIdentity]; exact (hph i).trans hMulBound_24) z (τ z) hz
    (fun i h => hz i (τ.injective h)) (fun i => by simpa only [map_sub] using hsq i)
  simp only [← map_sub, hLieIdentity] at hNatDegreeEqHcount
  rw [hcard, hCardinalEqCard, hLieIdentity] at hEquivIdentity_3
  have hdiff : ∑ i, AbcStatement.ht (z - p i) ≤ ∑ i : Fin 4, (ht z + g + Real.log 2) :=
    Finset.sum_le_sum fun i _ => (Corollaries.subLeLog z (p i)).trans (by linarith [hph i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff
  set ε : ℝ := 1 / (((g + 4 : ℕ) : ℝ) + 1) with hε
  have hLtInProof_11 : ε ≤ 1 / 5 := by
    rw [hε]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hh := Corollaries.valueNonneg_2 z
  have hMatrixIdentity_4 : ε * ht z ≤ 1 / 5 * ht z := mul_le_mul_of_nonneg_right hLtInProof_11 hh
  have integerInProof_17 : (g : ℝ) + 4 ≤ G (g + 4) := by exact_mod_cast hgB
  have hfin : (16 * G (g + 4) : ℝ) ≤ G' g := by exact_mod_cast hfinalImpl
  have differentiableOnEqExp := Real.log_two_lt_d9
  push_cast at hEquivIdentity_3 hNatDegreeEqHcount hfin
  linarith

end Corollaries.EffectiveNumberFieldBounds
