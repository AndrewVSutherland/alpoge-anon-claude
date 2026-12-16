module
public import P.EllipticGaloisImages.LargeImageFrames.AdjugateIdentity
public import P.EllipticGaloisImages.LargeImageFrames.Absurd

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem adjugateEqZero (hLP : NumberFieldWeierstrassCurveCondition_39) (hFLeM_2 : PrimeMatrixCondition_12) {B : ℕ → ℕ}
    (hB : NumberFieldWeierstrassCurveCondition_2 B) {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : Frame W p L) (hW : IntermediateFieldAdjoinCondition_12 W p)
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (hdpImpl : 6 * d < p) (hBLtP : 1000 * B (60 * d ^ 2) < p)
    {a b : F →+* L} (hab : a ≠ b) :
    ∃ (Ψ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (M : ℕ), 0 < M ∧ M ≤ p ^ 2 ∧
      Ψ.card ≤ 6 * d ^ 2 + 2 ∧ (∀ ψ ∈ Ψ, ψ.det ≠ 0 ∧ NullConditionSupportedCondition ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), vAdd w (6 * p * M : L) = 0 →
        0 ≤ vAdd w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ, ((f.S s a).adjugate * ψ).trace = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hPBound : 5 ≤ p := by omega
  have hPrimesIdentity_2 : ∀ (s : L ≃ₐ[ℚ] L) (c : F →+* L), (f.S s c).det ≠ 0 := by
    intro s c h
    have h1 := f.det s c
    rw [h, ZMod.val_zero, pow_zero] at h1
    have h2 : f.ζ = 1 := s.injective (h1.trans (map_one s).symm)
    have h3 := f.root
    rw [h2, IsPrimitiveRoot.one_left_iff] at h3
    exact (Fact.out : p.Prime).one_lt.ne' h3
  have disjointInProof_22 : ∀ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b →
      f.S s a * f.J a = f.J b * f.S s a ∨ f.S s a * f.J a = -(f.J b * f.S s a) := by
    intro s hs
    have h := f.hMulIdentity_6 s a
    rwa [hs] at h
  have hInrEqEval : (f.J a).det ≠ 0 := detNeZero_18 (f.arithmeticInProof_76 a)
  obtain ⟨⟨K, hDetNeDetPos, hK⟩, Φ, hCardEqBy_67, hΦ, hArithmeticHPBound⟩ := hFLeM_2 p (f.J a) d (f.arithmeticInProof_76 a) hPBound hdpImpl
  by_cases hl : ∃ X, NullCondition X (f.τ a) (f.τ b)
  · obtain ⟨X₀, Y, M, hY, hValuationIdentity_3, isUnitDet_26, hAddEqZero_10, hM0Impl, hMp, hinImpl⟩ :=
      hLP B hB F W p d L f a b hW hd hp hBLtP hab hl
    refine ⟨Φ.image (Y * ·), M, hM0Impl, hMp, (Finset.card_image_le).trans hCardEqBy_67, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      refine ⟨?_, ?_⟩
      · rw [det_mul]
        exact mul_ne_zero isUnitDet_26 (hΦ φ hφ).1
      · rw [hY] at isUnitDet_26 ⊢
        exact zMod_168 hValuationIdentity_3 isUnitDet_26 (hΦ φ hφ).2.1 (hΦ φ hφ).2.2
    · intro w s hw hj hs hsab
      obtain ⟨hByIdentity_120, m, hm1, hmdImpl, hscImpl⟩ := hinImpl w s hw hj hs hsab
      have hAdjugateDistinct : (Y.adjugate * f.S s a).det ≠ 0 := by
        rw [det_mul, det_adjugate]
        exact mul_ne_zero (pow_ne_zero _ isUnitDet_26) (hPrimesIdentity_2 s a)
      obtain ⟨φ, hφ, htrImpl⟩ := hArithmeticHPBound (Y.adjugate * f.S s a) m hAdjugateDistinct
        (adjugateIdentity_4 isUnitDet_26 hAddEqZero_10 (disjointInProof_22 s hsab)) hByIdentity_120 hm1 hmdImpl hscImpl
      exact ⟨Y * φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩, by rw [adjugateIdentity_5, htrImpl]⟩
  · have hnc : ∀ X, ¬ NullCondition X (f.τ a) (f.τ b) := fun X hX => hl ⟨X, hX⟩
    have h2 : 2 ≤ 6 * d ^ 2 + 2 := Nat.le_add_left 2 _
    have hM : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    by_cases hs₀ : ∃ s₀ : L ≃ₐ[ℚ] L, (s₀ : L →+* L).comp a = b
    · obtain ⟨s₀, hs₀⟩ := hs₀
      refine ⟨{f.S s₀ a, f.S s₀ a * K}, 1, one_pos, hM, Finset.card_le_two.trans h2, ?_, ?_⟩
      · intro ψ hψ
        refine ⟨?_, absurdInProof_3 ψ hnc⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact hPrimesIdentity_2 s₀ a
        · rw [Finset.mem_singleton.mp hψ, det_mul]
          exact mul_ne_zero (hPrimesIdentity_2 s₀ a) hDetNeDetPos
      · intro w s _ _ _ hsab
        rcases adjugateIdentity_3 hp2 hInrEqEval hK (hPrimesIdentity_2 s a) (disjointInProof_22 s hsab) (disjointInProof_22 s₀ hs₀)
          with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · refine ⟨∅, 1, one_pos, hM, by simp, by simp, ?_⟩
      intro w s _ _ _ hsab
      exact absurd ⟨s, hsab⟩ hs₀

end Corollaries.LargeModPImage
