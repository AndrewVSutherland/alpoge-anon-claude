module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

open Matrix
noncomputable section
namespace ArithmeticProofFramework
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

private lemma aEqB_141 {m n : Type} [Fintype n] {A B : Matrix m n K}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => h _

theorem mulEqT_2 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  set f := Matrix.mulVecLin t
  obtain ⟨g₁, hg₁⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g₂, hg₂⟩ :=
    f.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g₁ ∘ₗ g₂), aEqB_141 fun x => ?_⟩
  have e : g₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun hg₂ (f.rangeRestrict x)
  simp [← Matrix.mulVec_mulVec]
  exact e ▸ congrArg Subtype.val (LinearMap.congr_fun hg₁ _)

theorem fEqCoeff [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) :
    ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨a, ha⟩ := mulEqT_2 s
  obtain ⟨b, hb⟩ := mulEqT_2 t
  refine ⟨a * (1 - b * t), b, eq_sub_iff_add_eq.mp (aEqB_141 fun x => ?_)⟩
  obtain ⟨y, hy⟩ := h ((1 - b * t) *ᵥ x) (by
    simp [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hb])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha]

namespace SubmoduleSystem.Sub
variable {M : SubmoduleSystem.{u} K}

theorem comapSubmoduleEqTop_2 {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : comap t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := fEqCoeff h
  ext x
  simp
  refine ⟨fun hx => ⟨arithmeticAction M.W a x, ?_⟩, by rintro ⟨y, rfl⟩; rw [arithmeticActionIdentity_4, h₀, arithmeticActionEqZero]⟩
  rw [arithmeticActionIdentity_4, eq_sub_of_add_eq hab, arithmeticActionIdentity_8, arithmeticActionEqEval, arithmeticActionIdentity, hx, map_zero, sub_zero]

theorem comapSubmoduleEqBot_4 {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) :
    comap t (⊥ : M.Sub μ) = ⊥ := by
  rw [comapSubmoduleEqTop_2 (s := (0 : Matrix κ κ K)) (Matrix.mul_zero t)
    fun x hx => ⟨0, by rw [h x hx, Matrix.zero_mulVec]⟩, matrixEqBot]

theorem subEqTop_10 {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) :
    map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← comapSubmoduleEqTop_2 (t := (0 : Matrix κ κ K)) (Matrix.zero_mul s) fun x _ => h x,
    comapSubmoduleEqTop]

end SubmoduleSystem.Sub
end ArithmeticProofFramework
