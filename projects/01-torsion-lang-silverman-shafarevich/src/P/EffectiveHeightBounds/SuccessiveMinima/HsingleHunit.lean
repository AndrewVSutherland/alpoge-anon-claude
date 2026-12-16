import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace ArithmeticFixedDegreeCondition_35

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem mulLeOne_9 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem addSubgroupNeZero {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (hNeInProof : ((addSubgroupInProof_13 F n).addSubgroupOf G).index ≠ 0) :
    ((addSubgroupInProof_13 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => hNeInProof (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem defsIdentity (addSubgroupOfInProof_3 : NumberFieldMatrixCondition_16) (hfin : NumberFieldMatrixCondition_18)
    (hsingle : NumberFieldMatrixCondition_17) (addSubgroupOfInProof_4 : NumberFieldMatrixCondition_20) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : InjectiveMulVecCondition M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = addSubgroupInProof_7 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = defsInProof M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', hNeInProof⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (addSubgroupNeZero hle' hNeInProof)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ hOneBound_47
    obtain ⟨G₁, hG₁⟩ := (addSubgroupOfInProof_3 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (addSubgroupOfInProof_3 F ι n M Φ {w}).2
    have h₁ := ih (fun v hvImpl => ho v (Finset.mem_insert_of_mem hvImpl)) G₁ hG₁
    have h₂ := hsingle F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (mulLeOne_9 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', hNeInProof⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG hOneBound_47
    have h₃ := addSubgroupOfInProof_4 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => mulLeOne_9 hunit v) hG₁ hG₂
      hOneBound_47 (addSubgroupNeZero hle' hNeInProof)
    have h₃' : (((addSubgroupInProof_13 F n).addSubgroupOf G₁).index : ℝ) *
        ((addSubgroupInProof_13 F n).addSubgroupOf G₂).index ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end ArithmeticFixedDegreeCondition_35

open ArithmeticFixedDegreeCondition_35 in
theorem hsingleHunit : ArithmeticFixedDegreeCondition_35 := by
  intro hden addSubgroupOfInProof_3 hfin hsingle addSubgroupOfInProof_4 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := addSubgroupOfInProof_3 F ι n M Φ T
  obtain ⟨N, hN, hENNRealEqBy_2⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', hNeInProof⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, submoduleSpanInProof_52, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => hENNRealEqBy_2 a (hG ▸ ha) k)
  refine ⟨L, hdisc, submoduleSpanInProof_52, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := defsIdentity addSubgroupOfInProof_3 hfin hsingle addSubgroupOfInProof_4 hst hunit G hG o T ho G' hG'
    have hmono : (((addSubgroupInProof_13 F n).addSubgroupOf G').index : ℝ) ≤
        ((addSubgroupInProof_13 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' hNeInProof
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end Arithmetic.FixedDegree
