import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open Polynomial IntermediateField
open scoped NNReal

namespace EraseConsHeadMultisetProdCompTheory

variable {E : Type} [Field E]

theorem valuationLeOne_12 (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem factorialBound_52 (hR : IsAlgClosedCharZeroCondition_13) (hI : OrderOneCentersIsolated) [IsAlgClosed E] [CharZero E]
    (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (k : Subfield E) (γ : ℝ≥0) (N : ℕ)
    (hk : ∀ a ∈ k, γ * w (D a) ≤ w a) (d : ℕ) : d ≤ N → ∀ α : E, IsIntegral k α →
      (minpoly k α).natDegree = d → γ * w (N.factorial : E) ^ d ^ 2 * w (D α) ≤ w α := by
  classical
  set l := w (N.factorial : E)
  have hl1Impl : l ≤ 1 := valuationLeOne_12 w _
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hDLeN α hα hdegImpl
  set p := minpoly k α
  set f := p.map (algebraMap k E) with hf
  have hfm : f.Monic := (minpoly.monic hα).map _
  have rEqZero : f ≠ 0 := hfm.ne_zero
  have hfd : f.natDegree = d := by rw [hf, natDegree_map, hdegImpl]
  have hfsImpl : f = (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hfm
  have hcard : f.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hfd]
  have oneLeExpExp : ∀ b, b ∈ f.roots ↔ aeval b p = 0 := by
    intro b
    rw [mem_roots rEqZero, IsRoot.def, hf, eval_map, ← aeval_def]
  have hRootsEqMultiset : α ∈ f.roots := (oneLeExpExp α).2 (minpoly.aeval _ _)
  have hnd : f.roots.Nodup := nodup_roots ((minpoly.irreducible hα).separable.map)
  have hd1Impl : 1 ≤ d := hdegImpl ▸ minpoly.natDegree_pos hα
  by_cases hcaseImpl : ∀ b ∈ f.roots.erase α, l * w α ≤ w (α - b)
  · by_cases hα0 : α = 0
    · simp [hα0]
    have hcons : α ::ₘ f.roots.erase α = f.roots := Multiset.cons_erase hRootsEqMultiset
    have key := hI E w D α (f.roots.erase α) l γ ?_ hα0 ?_
    · rw [Multiset.card_erase_of_mem hRootsEqMultiset, hcard] at key
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) key
      exact pow_le_pow_of_le_one zero_le hl1Impl (by rw [Nat.pred_eq_sub_one]; exact (Nat.sub_le d 1).trans (Nat.le_self_pow two_ne_zero d))
    · intro b hb
      rcases le_or_gt (w b) (w α) with h | h
      · rw [max_eq_left h]
        exact hcaseImpl b hb
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
        exact mul_le_of_le_one_left zero_le hl1Impl
    · intro j
      rw [hcons, ← hfsImpl, hf, coeff_map]
      exact hk _ (p.coeff j).2
  · push Not at hcaseImpl
    obtain ⟨b₀, hb₀, hHcase_2⟩ := hcaseImpl
    obtain ⟨α', hRootsErase, hminImpl⟩ := (f.roots.erase α).toFinset.exists_min_image (fun b => w (α - b))
      ⟨b₀, Multiset.mem_toFinset.2 hb₀⟩
    rw [Multiset.mem_toFinset] at hRootsErase
    have hMultisetDistinct : α' ≠ α := ((Multiset.Nodup.mem_erase_iff hnd).1 hRootsErase).1
    have hRootsEqMultiset_4 : α' ∈ f.roots := Multiset.mem_of_mem_erase hRootsErase
    have hrltImpl : w (α - α') < l * w α := (hminImpl b₀ (Multiset.mem_toFinset.2 hb₀)).trans_lt hHcase_2
    obtain ⟨a, ha, halImpl⟩ := hR E w f N α α' rEqZero (hfd ▸ hDLeN) ((mem_roots rEqZero).1 hRootsEqMultiset)
      ((mem_roots rEqZero).1 hRootsEqMultiset_4) hMultisetDistinct.symm
    have hHpDistinct : derivative p ≠ 0 := by
      rw [Ne, derivative_eq_zero]
      omega
    have hpa : aeval a (derivative p) = 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map, ← hf]
      exact ha
    have hIsIntegralEqIsIntegralAlgebraMap_2 : IsIntegral k a := IsAlgebraic.isIntegral ⟨_, hHpDistinct, hpa⟩
    have hSubmoduleIdentity_13 : (minpoly k a).natDegree ≤ d - 1 :=
      (natDegree_le_of_dvd (minpoly.dvd k a hpa) hHpDistinct).trans
        ((natDegree_derivative_le p).trans (by rw [hdegImpl]))
    have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional hIsIntegralEqIsIntegralAlgebraMap_2
    have : Module.Free k k⟮a⟯ := Module.Free.of_divisionRing _ _
    have hK : ∀ b : k⟮a⟯, γ * l ^ (d - 1) ^ 2 * w (D b) ≤ w b := by
      intro b
      have hIntegralClosureMvPolynomial : IsIntegral k (b : E) :=
        (IsIntegral.of_finite k b).map (IsScalarTower.toAlgHom k k⟮a⟯ E)
      have hMinpolyEqBy : (minpoly k (b : E)).natDegree ≤ d - 1 := by
        rw [← IntermediateField.minpoly_eq]
        exact (minpoly.natDegree_le b).trans ((adjoin.finrank hIsIntegralEqIsIntegralAlgebraMap_2).le.trans hSubmoduleIdentity_13)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)
        (ih _ (by omega) (by omega) (b : E) hIntegralClosureMvPolynomial rfl)
      exact pow_le_pow_of_le_one zero_le hl1Impl (Nat.pow_le_pow_left hMinpolyEqBy 2)
    set g : (k⟮a⟯)[X] := (p.map (algebraMap k k⟮a⟯)).taylor (AdjoinSimple.gen k a) with hg
    have hgEImpl : g.map (algebraMap k⟮a⟯ E) = ((f.roots.map (· - a)).map (X - C ·)).prod := by
      rw [hg, map_taylor, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        AdjoinSimple.algebraMap_gen, ← hf]
      conv_lhs => rw [hfsImpl]
      rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro b _
      simp only [Function.comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    set β := α - a with hβ
    have hPowEqBy_403 : γ * l ^ (d - 1) ^ 2 * l ^ (d - 1) * w (D β) ≤ w β := by
      by_cases filterInProof_54 : β = 0
      · simp [filterInProof_54]
      have key := hI E w D β ((f.roots.erase α).map (· - a)) l (γ * l ^ (d - 1) ^ 2) ?_ filterInProof_54 ?_
      · rwa [Multiset.card_map, Multiset.card_erase_of_mem hRootsEqMultiset, hcard, Nat.pred_eq_sub_one] at key
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
        have hSubEqMultiset : w (α - α') ≤ w (α - b) := hminImpl b (Multiset.mem_toFinset.2 hb)
        have h1 : β - (b - a) = α - b := by rw [hβ]; ring
        rw [h1, mul_max_of_nonneg _ _ zero_le]
        refine max_le (halImpl.trans hSubEqMultiset) ?_
        have h2 : b - a = (b - α) + β := by rw [hβ]; ring
        rw [h2]
        calc l * w (b - α + β) ≤ l * max (w (b - α)) (w β) :=
              mul_le_mul_of_nonneg_left (w.map_add _ _) zero_le
          _ = max (l * w (b - α)) (l * w β) := mul_max_of_nonneg _ _ zero_le
          _ ≤ w (α - b) := max_le (by
                rw [Valuation.map_sub_swap]
                exact mul_le_of_le_one_left zero_le hl1Impl) (halImpl.trans hSubEqMultiset)
      · intro j
        have hprodImpl : ((β ::ₘ (f.roots.erase α).map (· - a)).map (X - C ·)).prod =
            g.map (algebraMap k⟮a⟯ E) := by
          rw [hgEImpl, hβ, ← Multiset.cons_erase hRootsEqMultiset, Multiset.map_cons, Multiset.erase_cons_head]
          simp only [Multiset.map_cons]
        rw [hprodImpl, coeff_map]
        exact hK _
    have hLtOfMulLtMulLeftIdentity : w β < w α := lt_of_mul_lt_mul_left (halImpl.trans_lt hrltImpl) zero_le
    have hwa : w a = w α := by
      have h3 : a = α - β := by rw [hβ]; ring
      rw [h3, Valuation.map_sub_eq_of_lt_left _ hLtOfMulLtMulLeftIdentity]
    have hDa : γ * l ^ (d - 1) ^ 2 * w (D a) ≤ w a := hK ⟨a, mem_adjoin_simple_self k a⟩
    have hValueEqZero_33 : D α = D β + D a := by
      rw [← map_add]
      congr 1
      rw [hβ]
      ring
    have hsq : ∀ e : ℕ, e ^ 2 + e ≤ (e + 1) ^ 2 := fun e => by nlinarith
    have hexpImpl : l ^ d ^ 2 ≤ l ^ (d - 1) ^ 2 * l ^ (d - 1) := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one zero_le hl1Impl ?_
      have := hsq (d - 1)
      rwa [Nat.sub_add_cancel hd1Impl] at this
    calc γ * l ^ d ^ 2 * w (D α)
        ≤ γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * max (w (D β)) (w (D a)) := by
          rw [hValueEqZero_33]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexpImpl zero_le) (w.map_add _ _) zero_le zero_le
      _ = max (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D β))
            (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D a)) := mul_max_of_nonneg _ _ zero_le
      _ ≤ max (w β) (w a) := by
          refine max_le_max (by rw [← mul_assoc]; exact hPowEqBy_403) ?_
          rw [← mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) hDa
          exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hl1Impl)
      _ = w α := by rw [hwa]; exact max_eq_right hLtOfMulLtMulLeftIdentity.le

end EraseConsHeadMultisetProdCompTheory

theorem factorialMinpoly : OrderOneCentersIsolatedValuation := by
  intro hR hI E _ _ _ w D k γ N hk α hα hN
  have hl1Impl : w (N.factorial : E) ≤ 1 := EraseConsHeadMultisetProdCompTheory.valuationLeOne_12 w _
  calc γ * w (N.factorial : E) ^ N ^ 2 * w (D α)
      ≤ γ * w (N.factorial : E) ^ (minpoly k α).natDegree ^ 2 * w (D α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one zero_le hl1Impl (Nat.pow_le_pow_left hN 2)) zero_le) zero_le
    _ ≤ w α := EraseConsHeadMultisetProdCompTheory.factorialBound_52 hR hI w D k γ N hk _ hN α hα rfl

end Arithmetic.Parshin.Val
