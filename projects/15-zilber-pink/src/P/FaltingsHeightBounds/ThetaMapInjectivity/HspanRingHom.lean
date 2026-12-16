module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

private theorem etaleInProof_10 (oneLeExpExp : IsDomainIsIntegrallyClosedCondition_4) {A B : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] {ι : Type} (w : ι → B)
    (u : ι → A) (k : ℕ) (hinj : Function.Injective (algebraMap A B)) (hk : IsUnit (k : A))
    (hu : ∀ i, algebraMap A B (u i) = w i ^ k)
    (infinitePlaceInProof_41 : ∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i)
    (hgen : Algebra.adjoin A (Set.range w) = ⊤) (i : ι) (hi : u i ≠ 0)
    (hanInProof hanInProof_2 : Type) [CommRing hanInProof] [CommRing hanInProof_2] [Algebra A hanInProof] [Algebra B hanInProof_2]
    [IsLocalization.Away (u i) hanInProof] [IsLocalization.Away (algebraMap A B (u i)) hanInProof_2]
    [Algebra hanInProof hanInProof_2]
    (hcomp : ∀ a, algebraMap hanInProof hanInProof_2 (algebraMap A hanInProof a) = algebraMap B hanInProof_2 (algebraMap A B a)) :
    Algebra.Etale hanInProof hanInProof_2 := by
  have hi' : algebraMap A B (u i) ≠ 0 := fun h ↦ hi (hinj (by rw [h, map_zero]))
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hi
  have hle' := powers_le_nonZeroDivisors_of_noZeroDivisors hi'
  have : IsDomain hanInProof :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (u i)) hanInProof hle
  have : IsDomain hanInProof_2 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers (algebraMap A B (u i))) hanInProof_2 hle'
  have : IsIntegrallyClosed hanInProof := isIntegrallyClosed_of_isLocalization hanInProof _ hle
  have hinv : ∀ m : ℕ, ∃ c : hanInProof,
      algebraMap hanInProof hanInProof_2 c * algebraMap B hanInProof_2 (algebraMap A B (u i)) ^ m = 1 := by
    intro m
    obtain ⟨v, hvImpl⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := hanInProof) (u i) m
    refine ⟨↑v⁻¹, ?_⟩
    rw [← hcomp, ← map_pow, ← hvImpl, ← map_mul, Units.inv_mul, map_one]
  refine oneLeExpExp hanInProof hanInProof_2 (algebraMap B hanInProof_2 (w i)) (algebraMap A hanInProof (u i)) k ?_ ?_
    (IsLocalization.Away.algebraMap_isUnit (u i)) (by rw [hcomp, hu, map_pow]) ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (u i) x
    have h1 : algebraMap B hanInProof_2 (algebraMap A B a) = 0 := by
      rw [← hcomp, ← ha, map_mul, hx, zero_mul]
    have h2 : a = 0 := (map_eq_zero_iff _ hinj).mp
      ((map_eq_zero_iff _ (IsLocalization.injective (M := Submonoid.powers _) hanInProof_2 hle')).mp h1)
    rw [h2, map_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_right
      (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit (S := hanInProof) (u i)).ne_zero)
  · simpa using hk.map (algebraMap A hanInProof)
  · have hB : ∀ b : B, algebraMap B hanInProof_2 b ∈ Algebra.adjoin hanInProof {algebraMap B hanInProof_2 (w i)} := by
      intro b
      have hb : b ∈ Algebra.adjoin A (Set.range w) := hgen ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        obtain ⟨a, n, han⟩ := infinitePlaceInProof_41 i j
        obtain ⟨c, hc⟩ := hinv n
        have han' := congrArg (algebraMap B hanInProof_2) han
        simp only [map_mul, map_pow] at han'
        have : algebraMap B hanInProof_2 (w j) =
            algebraMap hanInProof hanInProof_2 (c * algebraMap A hanInProof a) * algebraMap B hanInProof_2 (w i) := by
          rw [map_mul, hcomp]
          linear_combination algebraMap hanInProof hanInProof_2 c * han' - algebraMap B hanInProof_2 (w j) * hc
        rw [this]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin (Set.mem_singleton _))
      | algebraMap a =>
        rw [← hcomp]
        exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    rw [eq_top_iff]
    rintro x -
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B (u i)) x
    obtain ⟨c, hc⟩ := hinv n
    have : x = algebraMap hanInProof hanInProof_2 c * algebraMap B hanInProof_2 b := by
      linear_combination algebraMap hanInProof hanInProof_2 c * hb - x * hc
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hB b)

theorem hspanRingHom : ArithmeticAbelianHeightsCondition_276 := by
  intro oneLeExpExp A B _ _ _ _ _ _ ι _ w u k hinj hk hu hspanImpl infinitePlaceInProof_41 hgen
  rw [← RingHom.etale_algebraMap]
  have hs : Ideal.span (Set.range u \ {0}) = ⊤ := by
    rw [eq_top_iff, ← hspanImpl, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : u j = 0
    · rw [hj]
      exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨⟨j, rfl⟩, hj⟩
  refine RingHom.Etale.ofLocalizationSpan.ofIsLocalization' RingHom.Etale.respectsIso _ _ hs ?_
  rintro ⟨r, ⟨j, rfl⟩, hj⟩
  refine ⟨Localization.Away (u j), Localization.Away (algebraMap A B (u j)), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  show RingHom.Etale (IsLocalization.Away.map _ _ (algebraMap A B) (u j))
  let := (IsLocalization.Away.map (Localization.Away (u j))
    (Localization.Away (algebraMap A B (u j))) (algebraMap A B) (u j)).toAlgebra
  exact etaleInProof_10 oneLeExpExp w u k hinj hk hu infinitePlaceInProof_41 hgen j hj _ _
    (fun a ↦ by simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq])

end Arithmetic.AbelianHeights
