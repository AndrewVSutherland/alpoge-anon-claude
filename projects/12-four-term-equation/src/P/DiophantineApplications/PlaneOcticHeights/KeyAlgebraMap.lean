import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace keyAlgebraMap

open Arithmetic.FourTermSeventhPowers

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [primrecSucc, ← WithZero.coe_mul, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
  ring

theorem primrecSuccIdentity_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [primrecSucc]; rfl
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem primrecSuccBound_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hLogLeLx : logLeNatAbs x = 0) (hLogBound_51 : logLeNatAbs y = 0)
    (h : x ≤ y) : primrecSucc y ≤ primrecSucc x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hLogLeLx hLogBound_51
  simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · linarith
  · linarith [h.2]

theorem mapSubMapAddGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    f (planeOctic u) = planeOctic (f ∘ u) := by
  simp [planeOctic, octicQuartic, map_ofNat]

end keyAlgebraMap

theorem keyAlgebraMap : GenusConditionCondition_9 := by
  intro hOL hTO L _ _ N a hN hC hg hM hP
  obtain ⟨hsum, hNeInProof, hoff⟩ := hP
  have ha : ∀ i, a i ≠ 0 := fun i h => hNeInProof i (by simp [h]; omega)
  have key := hOL L (fun i => a i ^ N) hC hg hsum hNeInProof hoff ?_ ?_
  · obtain ⟨j, hj⟩ := hTO _ _ key
    refine ⟨j, ?_⟩
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_zero, keyAlgebraMap.mapSubMapAddGt]
    exact hj
  · obtain ⟨i, j, h⟩ := hM
    exact ⟨i, j, by rw [← div_pow]; exact h.pow (by omega)⟩
  · intro v hvImpl _ i
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (a i ^ N))
    have hle : v (a i ^ N) ≤ v (a m ^ N) := hm ▸ Finset.le_sup (f := fun i => v (a i ^ N))
      (Finset.mem_univ i)
    have hv0Impl : ∀ k, v (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).mpr (ha k)
    have h1 := keyAlgebraMap.primrecSuccBound_2 (by rw [map_pow]; exact pow_ne_zero _ (hv0Impl i))
      (by rw [map_pow]; exact pow_ne_zero _ (hv0Impl m)) (hvImpl.1 _) (hvImpl.1 _) hle
    rw [map_pow, map_pow, keyAlgebraMap.primrecSuccIdentity_2 (hv0Impl i), keyAlgebraMap.primrecSuccIdentity_2 (hv0Impl m)] at h1
    have he : valuationIdentity v (fun i => a i ^ N) i =
        N * (FourTermSeventhPowers.primrecSucc (v (a i)) - FourTermSeventhPowers.primrecSucc (v (a m))) := by
      show FourTermSeventhPowers.primrecSucc (v (a i ^ N)) - FourTermSeventhPowers.primrecSucc (Finset.univ.sup fun k => v (a k ^ N)) = _
      rw [hm, map_pow, map_pow, keyAlgebraMap.primrecSuccIdentity_2 (hv0Impl i), keyAlgebraMap.primrecSuccIdentity_2 (hv0Impl m)]
      ring
    have hN' : (7 : ℤ) ≤ N := by exact_mod_cast hN
    have hd : 0 ≤ FourTermSeventhPowers.primrecSucc (v (a i)) - FourTermSeventhPowers.primrecSucc (v (a m)) := by nlinarith
    show valuationIdentity v (fun i => a i ^ N) i = 0 ∨ 7 ≤ valuationIdentity v (fun i => a i ^ N) i
    rw [he]
    rcases hd.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; nlinarith

end Arithmetic.PlaneOctic
