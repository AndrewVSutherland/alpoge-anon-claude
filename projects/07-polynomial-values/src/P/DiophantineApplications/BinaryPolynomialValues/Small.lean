module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

open MvPolynomial

namespace DenInvDenOneTheory

theorem renameEquivEqSwap (z : ℚ × ℚ) : finsuppEqAdd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) z = z.swap := by
  simp [finsuppEqAdd, ev, renameEquiv_apply, Prod.swap]

theorem small (injectiveAlgebraMap_27 : BinaryPolynomialLamCondition_2) (hG : FilterCondition) (hCS : BinaryPolynomialFinInfCondition_3) (hSO : BinaryPolynomialIrrationalCondition_2) (modMonomialInProof : BinaryPolynomialMinpolyCondition)
    (hSE : BinaryPolynomialIrrationalCondition) (hQF : BinaryPolynomialLamCondition_4) {f : BinaryPolynomial} {lam μ : ℚ} {a : ℝ} (htop : PosTopCardEventuallyCurryIffData f lam μ)
    (hlam : 0 < lam) (hLamLeOne : lam ≤ 1) (ha : 0 < a) (hk : 1 ≤ finInf f lam μ a)
    (hirr : lam = 1 → Irrational a) (hnum : ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r)) :
    AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (IsHomogeneousEvalCondition_2 f) ∨ ValFrameCondition f ∨ (BinaryPolynomialPolynomialCondition f ∧ finInf f lam μ a = 1) := by
  rcases injectiveAlgebraMap_27 f lam μ a htop hlam hLamLeOne ha hk hnum with
    h | ⟨rfl, rfl, h2⟩ | ⟨rfl, hμ, hdegImpl⟩ | ⟨rfl, hμ, hk2Impl, hdegImpl⟩ | ⟨rfl, h1, ht⟩
  · exact Or.inl (hG f lam μ a htop hlam hLamLeOne ha hk h)
  · exact Or.inl (hCS f a htop ha h2)
  · have hi := hirr rfl
    generalize hm : finInf f 1 μ a = k at *
    subst hμ
    exact Or.inl (hSO f k a htop ha hi hdegImpl hk hm)
  · have hi := hirr rfl
    generalize hm : finInf f 1 μ a = k at *
    subst hμ
    rcases modMonomialInProof f k a htop hdegImpl hk2Impl hm with h | ⟨b, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hSE f k a b hi hdegImpl hk2Impl hb)
  · exact Or.inr (Or.inr ⟨hQF f lam htop hlam ht, h1⟩)

theorem lamIdentity_73 {lam : ℚ} {a : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hden : ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r)) :
    ¬ ((1 / lam).num = 1 ∧ ∃ r : ℚ, (a ^ (-(1 / lam : ℝ))) ^ (1 / lam).den = r) := by
  rintro ⟨h1, r, hr⟩
  have hpos : 0 < lam.num := Rat.num_pos.2 hlam
  have hd : lam.den = 1 := by
    rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos hpos, one_mul] at h1
    exact_mod_cast h1
  have hcast : ((1 / lam).den : ℝ) = lam := by
    simp only [one_div, Rat.den_inv, hpos.ne', ↓reduceIte]
    rw [Rat.cast_def, hd, Nat.cast_one, div_one, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hpos)]
  have hLamIdentity_12 : (lam : ℝ) ≠ 0 := by exact_mod_cast hlam.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hcast,
    show -(1 / (lam : ℝ)) * lam = -1 by field_simp, Real.rpow_neg_one] at hr
  exact hden ⟨hd, r⁻¹, by rw [Rat.cast_inv, ← hr, inv_inv]⟩

theorem lamInProof_70 (hSLImpl : BinaryPolynomialCondition) (hT : MatrixCondition_5) (hST : LamSwapCondition) {f : BinaryPolynomial} {lam : ℚ} {a : ℝ}
    {P : Prop} (hlam : 0 < lam) (ha : 0 < a)
    (h : AtTopHQCondition (TopIdentitySignIdentityCondition (1 / lam) (a ^ (-(1 / lam : ℝ)))) (IsHomogeneousEvalCondition_2 (rename (Equiv.swap 0 1) f)) ∨
      ValFrameCondition (rename (Equiv.swap 0 1) f) ∨ (BinaryPolynomialPolynomialCondition (rename (Equiv.swap 0 1) f) ∧ P)) :
    AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (IsHomogeneousEvalCondition_2 f) ∨ ValFrameCondition f ∨ (BinaryPolynomialPolynomialCondition f ∧ P) := by
  have hMem_33 : renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) f = rename (Equiv.swap 0 1) f :=
    renameEquiv_apply _ _ _
  have h0 : finsuppEqAdd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) 0 = 0 := by
    rw [renameEquivEqSwap]; rfl
  rcases h with ⟨κ, c, hκ, hc, hS⟩ | h | ⟨h, hP⟩
  · obtain ⟨infinitePlaceInProof, c₀, hInfinitePlaceNonneg, hc₀, hsub⟩ := hST lam a κ c hlam ha hκ
    refine Or.inl ⟨infinitePlaceInProof, c₀, hInfinitePlaceNonneg, hc₀, ?_⟩
    have hsurj : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, finsuppEqAdd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))
        ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) :=
      fun z => ⟨z.swap, by rw [renameEquivEqSwap]; rfl⟩
    have hspImpl := (hT _ f (TopIdentitySignIdentityCondition (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c) h0).2.2.2.2.2.2 hsurj
      (by rwa [hMem_33])
    refine (hSLImpl f).1 (TopIdentitySignIdentityCondition lam a infinitePlaceInProof c₀) _ ?_ hspImpl
    intro z hz
    exact ⟨z.swap, hsub hz, by rw [renameEquivEqSwap, Prod.swap_swap]⟩
  · exact Or.inr (Or.inl ((hT _ f Set.univ h0).2.2.2.1 (by rwa [hMem_33])))
  · exact Or.inr (Or.inr ⟨(hT _ f Set.univ h0).2.2.2.2.1 (by rwa [hMem_33]), hP⟩)

end DenInvDenOneTheory

theorem lamLeOrGt : MatrixConditionFilterCondition := by
  intro hSLImpl hT hSM hST injectiveAlgebraMap_27 hG hCS hSO modMonomialInProof hSE hQF f lam μ a htop hlam ha hk hden hnum
  rcases le_or_gt lam 1 with hle | hgt
  · refine DenInvDenOneTheory.small injectiveAlgebraMap_27 hG hCS hSO modMonomialInProof hSE hQF htop hlam hle ha hk ?_ hnum
    rintro rfl ⟨r, rfl⟩
    exact hden ⟨Rat.den_one, r, rfl⟩
  · obtain ⟨htop', hm⟩ := hSM f lam μ a htop hlam ha
    have hlt : 1 / lam < 1 := by rw [div_lt_one hlam]; exact hgt
    refine DenInvDenOneTheory.lamInProof_70 hSLImpl hT hST hlam ha ?_
    rw [← hm]
    refine DenInvDenOneTheory.small injectiveAlgebraMap_27 hG hCS hSO modMonomialInProof hSE hQF htop' (by positivity) hlt.le
      (Real.rpow_pos_of_pos ha _) (hm ▸ hk) (fun h => absurd h hlt.ne)
      (DenInvDenOneTheory.lamIdentity_73 hlam ha hden)

end Arithmetic.Deduction.BinaryValues
