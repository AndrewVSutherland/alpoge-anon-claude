import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

private theorem finrankBound_129 {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (W : Submodule k M) [FiniteDimensional k W] (f : M →ₗ[k] N) (T : Submodule k N)
    [FiniteDimensional k T] (h : W.map f ≤ T) :
    finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker f) + finrank k T := by
  have h1 := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank k ↥(W ⊓ LinearMap.ker f) = finrank k ↥((LinearMap.ker f).comap W.subtype) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 := Submodule.finrank_mono h
  omega

theorem genusZeroLe : InterCondition := by
  intro cl hI interCondition_6 k F _ _ _ _ X j E hj hE
  have hg : 2 ≤ genusImpl k F := by nlinarith [hj, Nat.zero_le (j ^ 2)]
  have hValueEqZero_21 : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
  have : FiniteDimensional k (pImpl k E) := cl.ratFunc_5 k F E
  have hLE := cl.ratFunc_10 k F E (by omega)
  obtain ⟨hSubtypeMk_2, hFinrankEqBy_10⟩ := (hI k F F (pImpl k E)).2 (pImpl k E)
  have : FiniteDimensional k (box (pImpl k E) (pImpl k E)) := hFinrankEqBy_10 inferInstance inferInstance
  have hT : ∀ m : ℕ, (finrank k (pImpl k (E + E + (m : ℤ) • X.K)) : ℤ) =
      7 * (genusImpl k F : ℤ) - 7 + m * (2 * genusImpl k F - 2) := by
    intro m
    have hd : (E + E + (m : ℤ) • X.K).asIdealEqP = 8 * (genusImpl k F : ℤ) - 8 + m * (2 * genusImpl k F - 2) := by
      rw [mLeAdd, mLeAdd, mulIdentity_59, cl.ratFunc_7 k F X, hE]
      ring
    rw [cl.ratFunc_10 k F _ (by
      rw [hd]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ 2 * genusImpl k F - 2)]), hd]
    ring
  have key : ∀ m : ℕ, ((genusImpl k F : ℤ) - 1) * (9 * genusImpl k F - 9 - (m : ℤ) ^ 2 - 6 * m) ≤
      finrank k ↥(box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D m) := by
    intro m
    induction m with
    | zero =>
      rw [placeAeval, inf_top_eq, hSubtypeMk_2]
      push_cast
      rw [hLE, hE]
      exact le_of_eq (by ring)
    | succ m ih =>
      have hsucc : box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D (m + 1) =
          (box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D m) ⊓ LinearMap.ker (idealIdentity X.D m) := by
        rw [valuationBoundIdentity_14, inf_assoc]
      have hmapImpl : (box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D m).map (idealIdentity X.D m) ≤ pImpl k (E + E + (m : ℤ) • X.K) := by
        rintro _ ⟨s, hs, rfl⟩
        exact (interCondition_6 k F X m s hs.2).2 E E hs.1
      have : FiniteDimensional k (pImpl k (E + E + (m : ℤ) • X.K)) := cl.ratFunc_5 k F _
      have hst := finrankBound_129 (box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D m) (idealIdentity X.D m) _ hmapImpl
      rw [← hsucc] at hst
      have hst' : (finrank k ↥(box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D m) : ℤ) ≤
          finrank k ↥(box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D (m + 1)) + finrank k (pImpl k (E + E + (m : ℤ) • X.K)) := by
        exact_mod_cast hst
      have hTm := hT m
      have e : ((genusImpl k F : ℤ) - 1) * (9 * genusImpl k F - 9 - ((m : ℤ) + 1) ^ 2 - 6 * ((m : ℤ) + 1)) =
          ((genusImpl k F : ℤ) - 1) * (9 * genusImpl k F - 9 - (m : ℤ) ^ 2 - 6 * m) -
            (7 * (genusImpl k F : ℤ) - 7 + m * (2 * genusImpl k F - 2)) := by ring
      push_cast
      linarith
  have hpos := key j
  have hj' : (j : ℤ) ^ 2 + 6 * j + 9 < 9 * genusImpl k F := by exact_mod_cast hj
  have h1 : (0 : ℤ) < ((genusImpl k F : ℤ) - 1) * (9 * genusImpl k F - 9 - (j : ℤ) ^ 2 - 6 * j) :=
    mul_pos (by linarith) (by linarith)
  have hlt : 0 < finrank k ↥(box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D j) := by exact_mod_cast h1.trans_le hpos
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := box (pImpl k E) (pImpl k E) ⊓ valuationBound_4 X.D j) (fun h => by
    rw [h, finrank_bot] at hlt
    exact lt_irrefl 0 hlt)
  exact ⟨s, hs, hs0⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality
