module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
import P.EllipticGaloisImages.LargeImageFrames.VAddLeJInv
import P.EllipticGaloisImages.LargeImageFrames.CardLeFinrank
import P.EllipticGaloisImages.LargeImageFrames.VAddNonneg

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem vAddEqZero_14 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p m : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (h6Impl : ¬ l ∣ 6 * p) (hm : ¬ l ∣ m) :
    vAdd w (6 * p * m : L) = 0 := by
  have h : ¬ l ∣ 6 * p * m := fun h => (hl.dvd_mul.mp h).elim h6Impl hm
  have := vAddEqZero_10 hl hw h
  push_cast at this
  exact this

theorem vAddEqZero_15 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (h6Impl : ¬ l ∣ 6 * p) :
    vAdd w (6 * p : L) = 0 := by
  have := vAddEqZero_10 hl hw h6Impl
  push_cast at this
  exact this

theorem logLeFinrank_21 (hIM : NumberFieldIsGaloisCondition_30) (hcompG : NumberFieldPrimeCondition_20) {F : Type}
    [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [NumberField L] (f : Frame W p L) (hW : IntermediateFieldAdjoinCondition_12 W p) (hd : finrank ℚ F ≤ d)
    (hp : 10 ^ 40 ≤ p) (Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M : (F →+* L) → (F →+* L) → ℕ)
    (hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ NullConditionSupportedCondition ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), vAdd w (6 * p * M a b : L) = 0 →
        0 ≤ vAdd w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F ∧ ¬ l ∣ 6 * p ∧
      (∀ a b, a ≠ b → ¬ l ∣ M a b) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F (jInv W) ≤ 1) :
    ∑ l ∈ P, log l ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois ℚ L := f.detIdentityLeM
  have hNeInProof : Nonempty (F →+* L) := f.embeds
  have : Finite (F →+* L) := corollariesMap (L := L) F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  obtain ⟨T, r, hT, hsum⟩ := valuationEqFinrank (L := L) P (fun l hl => (hP l hl).1)
  set C : ℝ := 16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
  have hFinrankIdentity : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hLogEqLogNonneg_2 : 0 ≤ log (p : ℝ) :=
    log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hC0Impl : 0 ≤ C := by positivity
  have hAbsPosIdentity : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hkeyImpl : ∀ w, ∃ k : (F →+* L) × (F →+* L) × Matrix (Fin 2) (Fin 2) (ZMod p), w ∈ T →
      k.1 ≠ k.2.1 ∧ k.2.2 ∈ Ψ k.1 k.2.1 ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp k.1 = k.2.1 ∧
          ((f.S s k.1).adjugate * k.2.2).trace = 0 := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨asIdealInProof_4, hrw⟩ := hT w hw
      obtain ⟨hl, hdisc, hHdisc_5, hMDivisibility_2, valuationWithZero_4⟩ := hP _ asIdealInProof_4
      obtain ⟨s, a, hs, homogeneousComponentMemMove⟩ := hIM F L (r w) w hNeInProof hl hdisc hrw
      have hab : a ≠ (s : L →+* L).comp a := fun h => homogeneousComponentMemMove h.symm
      obtain ⟨ψ, hψ, htrImpl⟩ := (hΨ a _ hab).2.2 w s
        (vAddEqZero_14 hl hrw hHdisc_5 (hMDivisibility_2 _ _ hab)) (vAddNonneg_7 a hrw valuationWithZero_4) hs rfl
      exact ⟨(a, (s : L →+* L).comp a, ψ), fun _ => ⟨hab, hψ, s, hs, rfl, htrImpl⟩⟩
    · obtain ⟨a⟩ := hNeInProof
      exact ⟨(a, a, 0), fun h => absurd h hw⟩
  choose κ hκ using hkeyImpl
  have hSLeUniv : ∀ k ∈ T.image κ, (∑ w ∈ T with κ w = k,
      (vAdd w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ C := by
    intro k hk
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hab, hψ, -⟩ := hκ w₀ hw₀
    obtain ⟨hdetImpl, rangeInProof_117⟩ := (hΨ _ _ hab).2.1 _ hψ
    refine vAddLeJInv hcompG f hW hd hp hab hdetImpl rangeInProof_117 _ r ?_
    intro w hw
    obtain ⟨hwTImpl, complexInProof_8⟩ := Finset.mem_filter.mp hw
    obtain ⟨asIdealInProof_4, hrw⟩ := hT w hwTImpl
    obtain ⟨hl, -, hHdisc_5, -, valuationWithZero_4⟩ := hP _ asIdealInProof_4
    have hw' := hκ w hwTImpl
    rw [complexInProof_8] at hw'
    obtain ⟨-, -, s, hs, hsab, htrImpl⟩ := hw'
    exact ⟨hl, hrw, vAddEqZero_15 hl hrw hHdisc_5, vAddNonneg_7 _ hrw valuationWithZero_4, s, hs, hsab, htrImpl⟩
  have hIdealIdentity_19 : ((T.image κ).card : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) := by
    set U := (Finset.univ : Finset ((F →+* L) × (F →+* L))).filter (fun differentiableOnIdentity => differentiableOnIdentity.1 ≠ differentiableOnIdentity.2)
    have hsub : T.image κ ⊆ U.biUnion (fun differentiableOnIdentity => (Ψ differentiableOnIdentity.1 differentiableOnIdentity.2).image (fun ψ => (differentiableOnIdentity.1, differentiableOnIdentity.2, ψ))) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hab, hψ, -⟩ := hκ w hw
      rw [Finset.mem_biUnion]
      exact ⟨((κ w).1, (κ w).2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_image.mpr ⟨_, hψ, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ (6 * d ^ 2 + 2)
      (fun differentiableOnIdentity hab => Finset.card_image_le.trans (hΨ _ _ (Finset.mem_filter.mp hab).2).1))
    have hhom : Fintype.card (F →+* L) ≤ finrank ℚ F := by
      rw [← Nat.card_eq_fintype_card]
      exact cardLeFinrank_7 (L := L) F
    have hU : U.card ≤ finrank ℚ F ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, sq]
      exact Nat.mul_le_mul hhom hhom
    have h2 : (T.image κ).card ≤ finrank ℚ F ^ 2 * (6 * d ^ 2 + 2) :=
      h1.trans (Nat.mul_le_mul_right _ hU)
    exact_mod_cast h2
  have hmainImpl : ∑ l ∈ P, log (l : ℝ) =
      (∑ w ∈ T, (vAdd w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
    rw [hsum, mul_div_cancel_left₀ _ hAbsPosIdentity.ne']
  rw [hmainImpl, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := T.image κ)
    (fun w hw => Finset.mem_image_of_mem κ hw), Finset.sum_div]
  calc _ ≤ ∑ k ∈ T.image κ, C := Finset.sum_le_sum hSLeUniv
    _ = (T.image κ).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hIdealIdentity_19 hC0Impl

end Corollaries.LargeModPImage
