import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ComapCIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField Arithmetic.FunctionFieldCurves AgreeNormalIffTheory
open scoped NNReal Classical

theorem isSaturatedDegree : CutOutInWeightPositivityCondition := by
  intro hL hA isSaturated hG argumentInProof_3 isSaturated_13 hPL hPG L Ω F _ _ _ _ _ _ t hB hg C σ F' _ _ j groupInProof_3 hj
  refine ⟨comapCIdentity C σ j, fun n hn r e hli hR hinv =>
    ⟨toAddEquivInProof C σ j hA isSaturated hB hg groupInProof_3 hj hn e hli hR hinv, submoduleIff_12 C hB e hli hinv⟩, ?_⟩
  intro r e U a hli hR hinv hU familyInProof_4
  have lKCondition := hA.degree L Ω t hB (F × F') (F × F') (F × F')
  have hSubmoduleIdentity_78 : Submodule.span Ω (Set.range e) ≤ C.X.R 2 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hUmemImpl : ∀ p ∈ U, p.1 ∈ C.X.R 2 0 ∧ j.symm p.2 ∈ C.X.R 2 0 := fun p hp => by
    have h := Submodule.mem_prod.mp (hU hp)
    exact ⟨hSubmoduleIdentity_78 h.1, hSubmoduleIdentity_78 (submoduleMembership_111 σ j hj e h.2)⟩
  have hTe := toAddEquivInProof C σ j hA isSaturated hB hg groupInProof_3 hj le_rfl e hli hR hinv
  have hToAddEquivIdentity := lKCondition.sub _ _ _ (hPG L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e hTe).1 hU
  have key : ∀ n : ℕ, ∀ m : ℤ, m = 2 * ((n : ℤ) + 1) → ∀ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f →
      Submodule.span Ω (Set.range f) = C.X.R m 0 → (∀ γ i, C.ρ γ (f i) = f i) →
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
        FinrankIntegralIdentityCondition (expLenTagIdentity C.N σ j.toAddEquiv (C.hat m) (comapCIdentity C σ j m) f) (U ^ (n + 1)) ((n + 1) * a) := by
    intro n
    induction n with
    | zero =>
      intro m hm s f canonicalHeights_8 hs toAddEquivInProof_2
      obtain rfl : m = 2 := by simpa using hm
      simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
      have hSubalgebraEndMembership : ∀ i, f i ∈ C.X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hUf : U ≤ both Ω j.toAddEquiv f := fun p hp => (bothIff C σ j hj f hs p).mpr (hUmemImpl p hp)
      have supportInProof_11 := toAddEquivInProof C σ j hA isSaturated hB hg groupInProof_3 hj le_rfl f canonicalHeights_8 hSubalgebraEndMembership toAddEquivInProof_2
      refine ⟨hUf, (argumentInProof_3 L Ω t hB (F × F') _ U hToAddEquivIdentity).2.1 _ a
        (lKCondition.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f supportInProof_11).1 hUf) (fun b v hvImpl => ?_) familyInProof_4⟩
      have hv' : v ∈ Submodule.span Ω (tagIdentity_2 C.N σ j.toAddEquiv (C.hat 2) (comapCIdentity C σ j 2) e b) := by
        rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e hTe b).1]
        exact hU hvImpl
      exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.1 _
        (tagIdentityInclusion C σ j hB hj e f hR hinv canonicalHeights_8 hs toAddEquivInProof_2 b) v hv'
    | succ n ih =>
      intro m hm s f'' fHs hs'' eInProof_5
      obtain rfl : m = 2 * ((n : ℤ) + 1) + 2 := by rw [hm]; push_cast; ring
      have hm0 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
      obtain ⟨s', f, hs, canonicalHeights_8, toAddEquivInProof_2, -, -⟩ := (isSaturated L Ω F t hB hg C _ hm0).2.2.1
      obtain ⟨ih1, ih2⟩ := ih _ rfl s' f canonicalHeights_8 hs toAddEquivInProof_2
      have hSubalgebraEndMembership : ∀ i, f i ∈ C.X.R (2 * ((n : ℤ) + 1)) 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hFIdentity : ∀ i, f'' i ∈ C.X.R (2 * ((n : ℤ) + 1) + 2) 0 :=
        fun i => hs'' ▸ Submodule.subset_span ⟨i, rfl⟩
      have supportInProof_11 := toAddEquivInProof C σ j hA isSaturated hB hg groupInProof_3 hj hm0 f canonicalHeights_8 hSubalgebraEndMembership toAddEquivInProof_2
      have hIsSaturatedIdentity_12 := toAddEquivInProof C σ j hA isSaturated hB hg groupInProof_3 hj (by omega) f'' fHs hFIdentity eInProof_5
      have hle : U ^ (n + 1 + 1) ≤ both Ω j.toAddEquiv f'' := by
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun p hp p' hp' => ?_
        obtain ⟨x1, x2Impl⟩ := (bothIff C σ j hj f hs p).mp (ih1 hp)
        obtain ⟨y1Impl, y2⟩ := hUmemImpl p' hp'
        refine (bothIff C σ j hj f'' hs'' _).mpr ⟨mulMemAdd_3 hL C.X x1 y1Impl, ?_⟩
        rw [Prod.snd_mul, map_mul]
        exact mulMemAdd_3 hL C.X x2Impl y2
      refine ⟨hle, ?_⟩
      have hToAddEquiv : SubmoduleSpanCondition_2 (expLenTagIdentity C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1) + 2))
          (comapCIdentity C σ j (2 * ((n : ℤ) + 1) + 2)) f'')
          (Submodule.map₂ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U) := by
        rw [← Submodule.mul_eq_map₂, ← pow_succ]
        exact lKCondition.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f'' hIsSaturatedIdentity_12).1 hle
      have h := lKCondition.tensor _ _ _ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U ((n + 1) * a) a
        (lKCondition.sub _ _ _ (hPG L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f supportInProof_11).1 ih1) hToAddEquivIdentity hToAddEquiv
        (fun b v hvImpl v' hv' => ?_) ih2 familyInProof_4
      · rw [pow_succ, Submodule.mul_eq_map₂]
        convert h using 1
        push_cast
        ring
      · have hv2Impl : v ∈ Submodule.span Ω
            (tagIdentity_2 C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1))) (comapCIdentity C σ j (2 * ((n : ℤ) + 1))) f b) := by
          rw [(hPL L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f supportInProof_11 b).1]
          exact ih1 hvImpl
        have hSubmoduleEqBy_7 : v' ∈ Submodule.span Ω (tagIdentity_2 C.N σ j.toAddEquiv (C.hat 2) (comapCIdentity C σ j 2) e b) := by
          rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e hTe b).1]
          exact hU hv'
        exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.2 _ _ (LinearMap.mul Ω (F × F'))
          (fun w hw w' hw' => mulMemTagIdentity C σ j hL isSaturated hB hg hj hm0 le_rfl f e f'' hSubalgebraEndMembership hR toAddEquivInProof_2 hinv
            fHs hs'' eInProof_5 b hw hw') v hv2Impl v' hSubmoduleEqBy_7
  intro n
  have hm : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
  obtain ⟨s, f, hs, canonicalHeights_8, toAddEquivInProof_2, -, -⟩ := (isSaturated L Ω F t hB hg C _ hm).2.2.1
  obtain ⟨h1, h2⟩ := key n _ rfl s f canonicalHeights_8 hs toAddEquivInProof_2
  exact ⟨s, f, canonicalHeights_8, hs, toAddEquivInProof_2, h1, h2⟩

end Arithmetic.FunctionFieldCurves.Pair
