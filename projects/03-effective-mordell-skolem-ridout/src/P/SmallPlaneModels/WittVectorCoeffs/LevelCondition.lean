module
public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

private theorem levelMembership (F : LevelSubmoduleMonoLevelData k A) (n : ℕ) (z : ℤ) :
    (z : A) ∈ F.level n := by
  have hz : (z : A) = (z : k) • (1 : A) := by simp [Algebra.smul_def]
  rw [hz]
  exact F.mono (Nat.zero_le n) (Submodule.smul_mem _ _ F.one_mem)

private theorem powMemLevel (F : LevelSubmoduleMonoLevelData k A) (m : ℕ) (a : A)
    (ha : a ∈ F.level m) : ∀ j : ℕ, a ^ j ∈ F.level (j * m)
  | 0 => by simpa using F.one_mem
  | j + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact F.mul_mem (powMemLevel F m a ha j) ha

private theorem prodMemLevel (F : LevelSubmoduleMonoLevelData k A) {α : Type} (s : Finset α)
    (f : α → A) (e : α → ℕ) (h : ∀ i ∈ s, f i ∈ F.level (e i)) :
    ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem levelCondition_2 : LevelCondition_2 := fun _ _ _ _ _ F =>
  ⟨levelMembership F, fun m j a ha => powMemLevel F m a ha j,
    fun _ s f e h => prodMemLevel F s f e h⟩

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
