import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem aevalIff_71 (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hP : PlaceValuationIdentityCondition_5)
    {A : EqnLocallyOpensToBaseData k F} {P : PlaceImpl k F} {f : F} (hf : f ∈ pImpl k (A + Finsupp.single P 1)) :
    P.oneLeFinrank 0 (f * P.aevalIff_4 ^ (A P + 1)) := by
  have h := (hI k F _ f).mp hf P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  by_cases rEqZero : f = 0
  · exact Or.inl (by simp [rEqZero])
  have ht := P.aevalIffNeZero hP
  right
  rw [hM k F P _ _ rEqZero (zpow_ne_zero _ ht), P.valuationIdentityIdentity hM ht, P.evalIdentity_6 hP]
  rcases h with h | h
  · exact absurd h rEqZero
  · linarith

private theorem fMembership_51 (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hP : PlaceValuationIdentityCondition_5)
    {A : EqnLocallyOpensToBaseData k F} {P : PlaceImpl k F} {f : F} (hf : f ∈ pImpl k (A + Finsupp.single P 1))
    (honeImpl : P.oneLeFinrank 1 (f * P.aevalIff_4 ^ (A P + 1))) : f ∈ pImpl k A := by
  by_cases rEqZero : f = 0
  · rw [rEqZero]
    exact Submodule.zero_mem _
  rw [hI k F]
  intro Q
  by_cases hQ : Q = P
  · subst hQ
    have ht := Q.aevalIffNeZero hP
    right
    rcases honeImpl with h | h
    · exact absurd h (mul_ne_zero rEqZero (zpow_ne_zero _ ht))
    rw [hM k F Q _ _ rEqZero (zpow_ne_zero _ ht), Q.valuationIdentityIdentity hM ht, Q.evalIdentity_6 hP] at h
    linarith
  · have h := (hI k F _ f).mp hf Q
    simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
      add_zero] using h

private theorem finsuppLeSubmodule_2 (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) (hP : PlaceValuationIdentityCondition_5) (hV : PlaceAlgebraMapCondition) (A : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F) :
    ∃ g : F, pImpl k (A + Finsupp.single P 1) ≤ pImpl k A ⊔ Submodule.span k {g} := by
  by_cases hg : ∃ g ∈ pImpl k (A + Finsupp.single P 1), g ∉ pImpl k A
  · obtain ⟨g, hGLeSize, hgA⟩ := hg
    refine ⟨g, fun f hf => ?_⟩
    have hb : P.val (g * P.aevalIff_4 ^ (A P + 1)) ≠ 0 := by
      intro h0
      apply hgA
      apply fMembership_51 hI hM hP hGLeSize
      simpa [h0] using P.algebraMapInProof_8 hV (aevalIff_71 hI hM hP hGLeSize)
    set c := P.val (f * P.aevalIff_4 ^ (A P + 1)) / P.val (g * P.aevalIff_4 ^ (A P + 1)) with hc
    have hfc : f - c • g ∈ pImpl k A := by
      apply fMembership_51 hI hM hP (Submodule.sub_mem _ hf (Submodule.smul_mem _ c hGLeSize))
      have hcb : c * P.val (g * P.aevalIff_4 ^ (A P + 1)) = P.val (f * P.aevalIff_4 ^ (A P + 1)) :=
        div_mul_cancel₀ _ hb
      have e : (f - c • g) * P.aevalIff_4 ^ (A P + 1) =
          (f * P.aevalIff_4 ^ (A P + 1) - algebraMap k F (P.val (f * P.aevalIff_4 ^ (A P + 1)))) -
            algebraMap k F c * (g * P.aevalIff_4 ^ (A P + 1) -
              algebraMap k F (P.val (g * P.aevalIff_4 ^ (A P + 1)))) := by
        rw [Algebra.smul_def, ← hcb, map_mul]
        ring
      rw [e]
      refine P.subEqAddNeg hM hA (P.algebraMapInProof_8 hV (aevalIff_71 hI hM hP hf)) ?_
      have h := P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) (P.algebraMapInProof_8 hV (aevalIff_71 hI hM hP hGLeSize))
      rwa [zero_add] at h
    have hsplit : f = (f - c • g) + c • g := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hfc (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · simp only [not_exists, not_and, not_not] at hg
    exact ⟨0, fun f hf => Submodule.mem_sup_left (hg f hf)⟩

private theorem finiteDimensionalLeFinrank_10 (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hP : PlaceValuationIdentityCondition_5) (hV : PlaceAlgebraMapCondition) (A : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F)
    [FiniteDimensional k (pImpl k A)] :
    FiniteDimensional k (pImpl k (A + Finsupp.single P 1)) ∧
      Module.finrank k (pImpl k (A + Finsupp.single P 1)) ≤ Module.finrank k (pImpl k A) + 1 := by
  obtain ⟨g, hg⟩ := finsuppLeSubmodule_2 hI hM hA hC hP hV A P
  refine ⟨Submodule.finiteDimensional_of_le hg, ?_⟩
  have hspanImpl : Module.finrank k (Submodule.span k ({g} : Set F)) ≤ 1 := by
    simpa using finrank_span_le_card (R := k) ({g} : Set F)
  calc Module.finrank k (pImpl k (A + Finsupp.single P 1))
      ≤ Module.finrank k (pImpl k A ⊔ Submodule.span k {g} : Submodule k F) :=
        Submodule.finrank_mono hg
    _ ≤ Module.finrank k (pImpl k A) + Module.finrank k (Submodule.span k ({g} : Set F)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank k (pImpl k A) + 1 := by omega

omit [IrreducibleSubmoduleCondition k F] in
private theorem valueNonneg_402 {D : EqnLocallyOpensToBaseData k F} (hD : 0 ≤ D) : 0 ≤ D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp hD P

omit [IrreducibleSubmoduleCondition k F] in
private theorem dEqZero_17 {D : EqnLocallyOpensToBaseData k F} (hD : 0 ≤ D)
    (hdegImpl : D.asIdealEqP = 0) : D = 0 := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum at hdegImpl
  have hzeroImpl := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    (by simpa using Finsupp.le_def.mp hD P : (0 : ℤ) ≤ D P)).mp hdegImpl
  ext P
  by_cases hP : P ∈ D.support
  · simpa using hzeroImpl P hP
  · simpa using hP

omit [IrreducibleSubmoduleCondition k F] in
private theorem finsuppEqDep (P : PlaceImpl k F) :
    EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P (1 : ℤ) : EqnLocallyOpensToBaseData k F) = 1 := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_single_index rfl]

omit [IrreducibleSubmoduleCondition k F] in
private theorem subNonneg_4 {A B : EqnLocallyOpensToBaseData k F} (hAB : A ≤ B) : 0 ≤ B - A :=
  Finsupp.le_def.mpr fun P => by
    have h := Finsupp.le_def.mp hAB P
    simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
    omega

private theorem finiteDimensionalLeFinrank_14 (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hP : PlaceValuationIdentityCondition_5) (hV : PlaceAlgebraMapCondition) (n : ℕ) :
    ∀ A B : EqnLocallyOpensToBaseData k F, A ≤ B → (B - A).asIdealEqP = n → FiniteDimensional k (pImpl k A) →
      FiniteDimensional k (pImpl k B) ∧
        (Module.finrank k (pImpl k B) : ℤ) ≤ Module.finrank k (pImpl k A) + n := by
  induction n with
  | zero =>
    intro A B hAB hdegImpl hfin
    have hBA : B - A = 0 :=
      dEqZero_17 (subNonneg_4 hAB) (by simpa using hdegImpl)
    rw [sub_eq_zero.mp hBA]
    exact ⟨hfin, by simp⟩
  | succ n ih =>
    intro A B hAB hdegImpl hfin
    by_cases hBA : B = A
    · subst hBA
      exact ⟨hfin, by omega⟩
    obtain ⟨P, hlt⟩ : ∃ P, A P < B P := by
      by_contra hNeInProof
      simp only [not_exists, not_lt] at hNeInProof
      exact hBA (le_antisymm (Finsupp.le_def.mpr hNeInProof) hAB)
    have hnext : A + Finsupp.single P 1 ≤ B := by
      rw [Finsupp.le_def]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
          add_zero]
        exact Finsupp.le_def.mp hAB Q
    have coeffInProof_54 : (B - (A + Finsupp.single P 1)).asIdealEqP = (n : ℤ) := by
      rw [sub_add_eq_sub_sub, EqnLocallyOpensToBaseData.aevalLeTotalDegree, hdegImpl, finsuppEqDep]
      push_cast
      ring
    obtain ⟨hfin', hrank⟩ := finiteDimensionalLeFinrank_10 hI hM hA hC hP hV A P
    obtain ⟨hPullIdentity_6, hHnextHfin⟩ := ih _ B hnext coeffInProof_54 hfin'
    exact ⟨hPullIdentity_6, by push_cast; omega⟩

theorem hchainFiniteDimensional : PlaceConditionFinrankCondition := by
  intro hI hM hA hC fibreInProof_2 hP hV hN
  have hchain : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
      (A B : EqnLocallyOpensToBaseData k F), A ≤ B → FiniteDimensional k (pImpl k A) →
        FiniteDimensional k (pImpl k B) ∧
          (Module.finrank k (pImpl k B) : ℤ) ≤ Module.finrank k (pImpl k A) + (B - A).asIdealEqP := by
    intro k F _ _ _ _ A B hAB hfin
    have h0 : 0 ≤ (B - A).asIdealEqP := valueNonneg_402 (subNonneg_4 hAB)
    have h := finiteDimensionalLeFinrank_14 hI hM hA hC hP hV (B - A).asIdealEqP.toNat A B hAB (by omega) hfin
    rwa [Int.toNat_of_nonneg h0] at h
  have hfinite : FiniteDimensionalCondition := by
    intro k F _ _ _ _ E
    let D : EqnLocallyOpensToBaseData k F := Finsupp.mapRange (fun n : ℤ => |n|) abs_zero E
    have hD : 0 ≤ D := Finsupp.le_def.mpr fun P => by simp [D]
    have hWittVectorGt : E ≤ D := Finsupp.le_def.mpr fun P => by simp [D, le_abs_self]
    have hconst : pImpl k (0 : EqnLocallyOpensToBaseData k F) ≤ Submodule.span k {(1 : F)} := by
      intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f fun P => by simpa using hf P
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have : FiniteDimensional k (pImpl k (0 : EqnLocallyOpensToBaseData k F)) :=
      Submodule.finiteDimensional_of_le hconst
    have := (hchain k F 0 D (by simpa using hD) inferInstance).1
    exact Submodule.finiteDimensional_of_le (withZeroExpLeExpLe hI hWittVectorGt)
  exact ⟨hfinite, fun k F _ _ _ _ A B hAB => (hchain k F A B hAB (hfinite k F A)).2⟩

end Arithmetic.FunctionFieldCurves
