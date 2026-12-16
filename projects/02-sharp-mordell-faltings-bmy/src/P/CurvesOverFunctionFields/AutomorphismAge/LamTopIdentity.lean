import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem lamTopIdentity : ArithmeticConditionCondition_57 := by
  intro hS hK hP depInProof_133 hB hL hW L _ S G e ζ lam D hbig hUnivGtGood
  obtain ⟨-, -, -, hfarImpl, hPar_8, -, -⟩ := hS L S
  have hf : ∀ β ∈ S.topIdentity, S.signIdentity (S.signIdentity β) = β ∧ S.signIdentity β ∈ S.topIdentity := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (hPar_8 D.primInProof β hn).2 hβ
    ⟨(hfarImpl β hn h.1).2.2.1, h.2⟩
  have hAlgebraMapNeZero : ∀ β, 0 ≤ normLeN S e lam β := fun β => by unfold normLeN; positivity
  have hLamIdentity_48 := fun p => hW L S (normLeN S e lam) p D.primInProof fun β hβ =>
    ⟨hAlgebraMapNeZero β, by unfold normLeN; rw [(hf β hβ).1, add_comm]⟩
  have hA0Impl : 0 ≤ G.A e ζ := by
    unfold IsUnitCondition.A rangeFinInf
    positivity
  by_cases hA : 2 ≤ G.A e ζ
  · exact ⟨hLamIdentity_48 _ (.inl (by linarith)), .inl hA⟩
  obtain ⟨-, -, factorialBound, powIdentity_236⟩ := hP L S G e ζ lam D
  have small : ∀ i, G.submoduleMatrix_2 i ∨ S.d i < 5000 := fun i => by
    by_contra h
    push Not at h
    exact hA (factorialBound i h.1 h.2)
  have sh := depInProof_133 L S G e ζ lam D
  obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := hL L S D.primInProof D.conn
  by_cases hallImpl : ∃ i, ¬G.submoduleMatrix_2 i ∧ 0 < S.d i
  · by_cases hsome : ∃ i, G.submoduleMatrix_2 i ∧ 0 < S.d i
    · obtain ⟨β, hβ, h1, h2⟩ := l1 {i | G.submoduleMatrix_2 i} hsome hallImpl
      have hNeInProof : (S.signIdentity β).1 ≠ β.1 := fun h => h1 (h ▸ h2)
      refine ⟨?_, .inr ⟨β, hβ, (sh β hβ).2.2 (fun h => (mem_filter.1 h).2.1 ((sh β hβ).2.1 h2)) (small _) (small _)⟩⟩
      rcases hB L S G e ζ lam D β hβ h1 h2 with h | ⟨g1, d1, h⟩ | ⟨h, β', hβ', e1, e2, h'⟩
      · exact hLamIdentity_48 _ (.inr (.inr (.inl ⟨β, hβ, .inl hNeInProof, by linarith⟩)))
      · exact .inr ⟨β, hβ, g1, d1, by linarith⟩
      · exact hLamIdentity_48 _ (.inr (.inr (.inr ⟨β, hβ, β', hβ', hNeInProof, e1, e2, by linarith⟩)))
    · have hd : ∀ i, S.d i < 5000 := fun i => (small i).elim
        (fun h => lt_of_le_of_lt (not_lt.1 fun h' => hsome ⟨i, h, h'⟩) (by norm_num)) id
      have hc := hbig.trans (logLeMul 5000 hd (le_trans (by norm_num) hbig))
      have hc' : (10 : ℝ) ^ 20 ≤ 5000 * S.topIdentity.card := by exact_mod_cast hc
      have hsub : G.existsMatrixFull ⊆ S.topIdentity := filter_subset _ _
      have hcard : ((S.topIdentity \ G.existsMatrixFull).card : ℝ) + G.existsMatrixFull.card = S.topIdentity.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have hunImpl : ∀ β ∈ S.topIdentity \ G.existsMatrixFull, 1 / 10 ^ 11 ≤ normLeN S e lam β := fun β hβ =>
        (sh β (mem_sdiff.1 hβ).1).2.2 (mem_sdiff.1 hβ).2 (small _) (small _)
      have hsum := (card_nsmul_le_sum _ _ _ hunImpl).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun β _ _ => hAlgebraMapNeZero β)
      rw [nsmul_eq_mul] at hsum
      push Not at hA
      obtain ⟨β, hβ⟩ : (S.topIdentity \ G.existsMatrixFull).Nonempty := by
        rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
        linarith
      exact ⟨hLamIdentity_48 _ (.inr (.inl (by linarith))), .inr ⟨β, (mem_sdiff.1 hβ).1, hunImpl β hβ⟩⟩
  · have hfix : ∀ i, 0 < S.d i → G.submoduleMatrix_2 i := fun i hi => by_contra fun h => hallImpl ⟨i, h, hi⟩
    have hn : S.rangeBound ≠ ∅ := fun h => hUnivGtGood.elim (fun h' => h' h) fun h' =>
      h' ((hK L S G e ζ lam D).2.2.2.2.2.2.2 fun i => hfix i (l2Impl h i))
    obtain ⟨β, hβ, h⟩ := expLeNorm hn
    have h1 := (sh β hβ).1 (hfix _ (mem_filter.1 hβ).2) (hfix _ (mem_filter.1 (hf β hβ).2).2)
    exact ⟨hLamIdentity_48 _ (.inr (.inr (.inl ⟨β, hβ, h.imp_right fun h => by omega, by linarith⟩))),
      .inr ⟨β, hβ, le_trans (by norm_num) h1⟩⟩

end Arithmetic.FunctionFieldCurves.AutomorphismAge
