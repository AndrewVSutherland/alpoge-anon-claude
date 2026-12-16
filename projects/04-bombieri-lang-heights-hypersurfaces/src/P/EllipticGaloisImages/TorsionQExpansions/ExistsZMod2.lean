module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane
public import P.EllipticGaloisImages.TorsionQExpansions.HabHprod
public import P.EllipticGaloisImages.TorsionQExpansions.UnivFilter
public import P.EllipticGaloisImages.TorsionQExpansions.ZModCard
public import P.EllipticGaloisImages.TorsionQExpansions.PowNeZeroMulNeZero
public import P.EllipticGaloisImages.TorsionQExpansions.Surjective
public import P.EllipticGaloisImages.QExpansionPrinciple.ModularForm

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime] {τ : ℍ}

omit [Fact p.Prime] in
private lemma periodPairDivZeroEq (hj : modularFormDiscriminant τ ≠ 0) (hj' : modularFormDiscriminant τ ≠ 1728)
    {u v : Fin 2 → ZMod p} (h : periodPair_2 0 p u τ = periodPair_2 0 p v τ) :
    periodPairWeierstrassP p u τ = periodPairWeierstrassP p v τ := by
  have hL := powNeZeroMulNeZero τ
  have hD0 : periodPair_5 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, periodPair_7, h0, div_zero]
  have hPeriodPairDistinct : periodPair_6 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, periodPair_7, h0]
    simp
  have hPeriodPairDistinct_2 : periodPair_8 τ ≠ 0 := by
    intro h0
    apply hj'
    have e : periodPair_5 τ = periodPair_6 τ ^ 3 / 1728 := by
      rw [periodPair_5, h0]
      ring
    rw [← hL, periodPair_7, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 hPeriodPairDistinct)]
  simp only [periodPair_2] at h
  have hc : periodPair_6 τ * periodPair_8 τ / periodPair_5 τ ≠ 0 :=
    div_ne_zero (mul_ne_zero hPeriodPairDistinct hPeriodPairDistinct_2) hD0
  refine mul_left_cancel₀ hc ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

theorem uIdentity_38 (hj : modularFormDiscriminant τ ≠ 0) (hj' : modularFormDiscriminant τ ≠ 1728) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (hvImpl : v ≠ 0) (h : periodPair_2 0 p u τ = periodPair_2 0 p v τ) : u = v ∨ u = -v := by
  have hX := periodPairDivZeroEq hj hj' h
  by_contra hNeInProof
  rw [not_or] at hNeInProof
  exact ((habHprod (univFilter_11 modularFormInProof_3)
    surjectiveInProof) p u v hu hvImpl hNeInProof.1 hNeInProof.2).1 τ hX

theorem existsZMod_10 (hp : 7 ≤ p) (hj : modularFormDiscriminant τ ≠ 0) (hj' : modularFormDiscriminant τ ≠ 1728)
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : ∀ v, v ≠ 0 → periodPair_2 0 p (M *ᵥ v) τ = periodPair_2 0 p (M' *ᵥ v) τ) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ M = ε • M' := by
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have hptImpl : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      M *ᵥ a = U *ᵥ (M' *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    have hMLtA : M *ᵥ a ≠ 0 := fun h0 => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    have hHMDistinct : M' *ᵥ a ≠ 0 := fun h0 => hM' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    rcases uIdentity_38 hj hj' hMLtA hHMDistinct (h a ha) with e | e
    · exact ⟨1, by simp, by rw [e, one_mulVec]⟩
    · exact ⟨-1, by simp, by rw [e, neg_mulVec, one_mulVec]⟩
  obtain ⟨U, hU, hMU⟩ := zModCard p _ M M' hp hcard hptImpl
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hMU, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton] at hU
    subst hU
    exact ⟨-1, Or.inr rfl, by rw [hMU, neg_one_mul, neg_one_smul]⟩

end Corollaries.LargeModPImage
