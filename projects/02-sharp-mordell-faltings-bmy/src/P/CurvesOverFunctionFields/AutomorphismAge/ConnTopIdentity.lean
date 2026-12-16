import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem connTopIdentity : ArithmeticConditionCondition_49 := by
  intro hS L _ S primInProof conn
  obtain ⟨hd, -, -, hfarImpl, hPar_8, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.topIdentity, β ∈ S.rangeBound := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.topIdentity, 0 < S.d β.1 := fun β h => (mem_filter.1 h).2
  have hfe := fun β h => ((hPar_8 primInProof β (hn β h)).2 h).2
  have one : ∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) →
      ∃ β ∈ S.topIdentity, β.1 ∉ s ∧ (S.signIdentity β).1 ∈ s := by
    rintro s ⟨i, i1Impl, i2Impl⟩ ⟨j, j1Impl, j2Impl⟩
    by_contra h
    push Not at h
    have := conn {k | k ∉ s ∧ 0 < S.d k ∨ ∃ β ∈ S.topIdentity, β.1 ∉ s ∧ (S.topInProof β).1 = k} ⟨j, .inl ⟨j1Impl, j2Impl⟩⟩ fun γ hγ => by
      by_cases n : γ ∈ S.rangeBound
      · rcases hγ with ⟨a, b⟩ | ⟨β, a, b, c⟩
        · exact .inr ⟨γ, mem_filter.2 ⟨n, b⟩, a, rfl⟩
        · rcases ((hfarImpl β (hn β a) ((hPar_8 primInProof β (hn β a)).2 a).1).2.2.2 γ n).1 c.symm with rfl | rfl <;>
            rw [S.hTopIdentity]
          · exact .inl ⟨b, hp β a⟩
          · exact .inl ⟨h β a b, hp _ (hfe β a)⟩
      · rwa [S.rangeBoundIffTop.1 n]
    rcases this.ge (Set.mem_univ i) with ⟨a, -⟩ | ⟨β, a, -, rfl⟩
    · exact a i1Impl
    · exact (hp β a).ne' ((primInProof.2 β (hn β a)).2 i2Impl)
  have alt : ∀ i, 0 < S.d i → S.d i = ∑ j, S.d j ∨ ∃ β ∈ S.topIdentity, β.1 ≠ i ∧ (S.signIdentity β).1 = i := fun i hi =>
    or_iff_not_imp_left.2 fun h => one {i} ⟨i, rfl, hi⟩ (by_contra fun h' => h (sum_eq_single i
      (fun j _ hj => (primInProof.1 j).1.eq_or_lt.elim .symm fun k => (h' ⟨j, hj, k⟩).elim) (by simp)).symm)
  refine ⟨one, fun h i => (primInProof.1 i).1.lt_of_ne fun e => ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have := hd i
    rw [← e, (primInProof.1 i).2 e.symm, FintFieldAlgRedData.val, h] at this
    simp at this
  · obtain ⟨γ, hγ⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨β, hβ⟩ : ∃ β, β ∈ S.topIdentity := by_contra fun k => k ⟨_, (hPar_8 primInProof γ hγ).1.2 fun e => k ⟨_, e⟩⟩
    exact (alt _ (hp β hβ)).elim (fun e => ⟨β, hβ, .inr e⟩) fun ⟨δ, a, b, c⟩ => ⟨δ, a, .inl (c ▸ b.symm)⟩
  · rw [← sum_subset (subset_univ (S.topIdentity.image (·.1))) fun i _ hi => (primInProof.1 i).1.eq_or_lt.elim .symm fun k =>
      (alt i k).elim (fun e => ((h1 i).not_ge (e ▸ h2)).elim) fun ⟨β, a, _, c⟩ =>
        (hi (mem_image.2 ⟨_, hfe β a, c⟩)).elim]
    refine (sum_le_card_nsmul _ _ c fun i _ => (h1 i).le).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) ((primInProof.1 S.pos.some).1.trans (h1 _).le)

end Arithmetic.FunctionFieldCurves.AutomorphismAge
