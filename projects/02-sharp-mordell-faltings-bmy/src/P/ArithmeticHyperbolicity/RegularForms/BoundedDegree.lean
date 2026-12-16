import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace boundedDegree_27

open Arithmetic.V.SchemeSetting

variable {K : Type} [Field K]

theorem univMembership {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact prod_mem fun i _ => h _ _
  · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ => h _ _)

theorem valuationLtOne_17 (O : ValuationSubring K) {a r : K} (ha : O.valuation a < 1) (hr : r ∈ O) :
    O.valuation (a * r) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)) ha

variable [Algebra ℂ K]

theorem consMembership (hquotInProof : UnitIsUnitPosEuclideanDomainData) (hconsInProof : DerivationConsCondition) (hconsInProof_2 : CharZeroValuationSubringCondition_26) (hclosedInProof_4 : DepSubalgebraEndDegreeDepData)
    {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (hclosed : ∀ p', p = p' + 1 → DerivationModelCondition_2 p') (htrImpl : HasTrdeg ℂ K (p + 1))
    (differentiableOnEqExp : ValuationSubringAlgebraMapCondition_2 (natDegreeIdentity ℂ c y)) (X : Model ℂ K) (O : ValuationSubring K)
    (hO : LocalRingCondition X O) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
    (hD : DetIdentityCondition D z) (hzO : ∀ l, z l ∈ O) (hMem_2 : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hT : (∀ i, O.valuation (z i) = 1) → (∀ a, c a ∈ O) ∧ ∀ a j, y a j ∈ O) :
    srcStrictBound D c y ∈ O ∧ ∀ l, consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
  classical
  obtain ⟨hconst, π, hπ⟩ := hquotInProof ℂ K X O hO
  by_cases hallImpl : ∀ i, O.valuation (z i) = 1
  · obtain ⟨hc, hy⟩ := hT hallImpl
    have hcons : ∀ r : K, r ∈ O → ∀ a, adjugateEqPerm D (Fin.cons r (y a)) ∈ O := by
      intro r hr a
      unfold adjugateEqPerm
      refine univMembership O _ fun k j => ?_
      rw [Matrix.of_apply]
      refine hMem_2 k _ ?_
      exact Fin.cases (by simpa using hr) (fun j => by simpa using hy a j) j
    refine ⟨?_, fun l => mul_mem ?_ (prod_mem fun i _ => hzO i)⟩
    · unfold srcStrictBound; exact sum_mem fun a _ => hcons _ (hc a) a
    · unfold consInProof_2; exact sum_mem fun a _ => mul_mem (hc a) (hcons _ (hzO l) a)
  push Not at hallImpl
  obtain ⟨i, hi⟩ := hallImpl
  have hilt : O.valuation (z i) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hzO i)) hi
  have hDi : D i (z i) = 1 := by simpa using hD.1 i i
  have hValueNeZero : π ≠ 0 := hπ.1.1
  have hOMembership : π ∈ O := (O.valuation_le_one_iff _).mp ((hπ.1.2 π).mpr le_rfl).le
  have hWithZeroIdentity_3 : O.valuation π < 1 := (hπ.1.2 π).mpr le_rfl
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm ((hπ.1.2 _).mp hilt) (not_lt.mp fun hlt => ?_)
    have hvw : O.valuation (z i / π) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hValueNeZero))]
      exact hlt
    have hwO : z i / π ∈ O := (O.valuation_le_one_iff _).mp hvw.le
    have hzi : z i = π * (z i / π) := by rw [mul_div_cancel₀ _ hValueNeZero]
    have hlt1 : O.valuation (D i (z i)) < 1 := by
      rw [hzi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Valuation.map_add_lt _ (valuationLtOne_17 O hWithZeroIdentity_3 (hMem_2 i _ hwO))
        (valuationLtOne_17 O hvw (hMem_2 i _ hOMembership))
    rw [hDi, map_one] at hlt1
    exact lt_irrefl _ hlt1
  have hdisc : ValuationConditionValuationCondition O (z i) := by
    refine ⟨⟨fun h0 => by simp [h0] at hDi, fun a => ?_⟩, fun a ha => ?_⟩
    · rw [heq]; exact hπ.1.2 a
    · rw [heq]; exact hπ.2 a ha
  obtain ⟨hfi, hfl⟩ := hconsInProof_2 ℂ K p t O D z c y i hD hMem_2 hdisc (differentiableOnEqExp O hconst)
  have hprodImpl : ∀ l, consInProof_2 D c y (z l) * ∏ k ∈ Finset.univ.erase l, z k ∈ O := by
    intro l
    by_cases hl : l = i
    · subst hl; exact mul_mem hfi (prod_mem fun k _ => hzO k)
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) z
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩), ← mul_assoc,
        mul_comm (consInProof_2 D c y (z l)) (z i)]
      exact mul_mem (hfl l) (prod_mem fun k _ => hzO k)
  refine ⟨?_, hprodImpl⟩
  obtain _ | p' := p
  · rw [← hconsInProof ℂ K 0 t D z c y hD]
    refine sum_mem fun l _ => hMem_2 l _ ?_
    rw [Subsingleton.elim (α := Fin 1) l i]; exact hfi
  · exact hclosedInProof_4 K X p' t O D z c y i (hclosed p' rfl) htrImpl hO hD hzO hMem_2 hdisc.1 differentiableOnEqExp

end boundedDegree_27

theorem boundedDegree_27 : BoundedDegreeCondition_4 := by
  intro hMon hquotInProof tprodInProof finrankInProof_22 hconsInProof hconsInProof_2 hclosedInProof_4 K _ _ p t c y hclosed hmodImpl htrImpl differentiableOnEqExp
  classical
  obtain ⟨X, hX, hXm⟩ := hMon ℂ K (p + 1)
    (Finset.univ.image c ∪ Finset.univ.image fun algebraicIndependentElim : Fin t × Fin p => y algebraicIndependentElim.1 algebraicIndependentElim.2) hmodImpl htrImpl
  refine ⟨X, hX, fun b q hq => ?_⟩
  obtain ⟨z, hz, hDistStrictBound, hT⟩ := hXm b q hq
  obtain ⟨D, hD, hAdjoinMembership⟩ := (finrankInProof_22 ℂ K (p + 1) z).2 X b q htrImpl hDistStrictBound
  have key : ∀ (O : ValuationSubring K) (r : PrimeSpectrum (X.chartImpl b)), O ≠ ⊤ → r ≤ q →
      (O : Set K) = X.localRingImpl b r →
      srcStrictBound D c y ∈ O ∧ ∀ l, consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
    intro O r hO hr hOeq
    have hsub : X.localRingImpl b q ⊆ O := by rw [hOeq]; exact localRingInclusion hr
    refine boundedDegree_27.consMembership hquotInProof hconsInProof hconsInProof_2 hclosedInProof_4 c y hclosed htrImpl differentiableOnEqExp X O
      ⟨hO, b, r, hOeq⟩ D z hD (fun l => hsub (hz l)) (fun a w hw => ?_) (fun h => ?_)
    · have hw' : w ∈ (O : Set K) := hw
      rw [hOeq] at hw'
      have h2 := hAdjoinMembership r hr a w hw'
      rw [← hOeq] at h2
      exact h2
    · have h2 := hT O hsub h
      refine ⟨fun a => h2 _ (by simp), fun a j => h2 _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩
  refine ⟨z, D, hD, fun l => ⟨hz l, hAdjoinMembership q le_rfl l⟩, ?_, fun l => ?_⟩
  · exact tprodInProof ℂ K X (p + 1) b q _ htrImpl hX fun O r hO hr hOeq => (key O r hO hr hOeq).1
  · exact tprodInProof ℂ K X (p + 1) b q _ htrImpl hX fun O r hO hr hOeq => (key O r hO hr hOeq).2 l

end Arithmetic.RegularForms
