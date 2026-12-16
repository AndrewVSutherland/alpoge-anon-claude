import P.ArithmeticHyperbolicity.ModelsAndBlowups.CoordBlowupChartRing
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ExistsPowMulMemOfMemMap

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}

theorem specIdentity_17 {Y : Model k K} (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η)
    (hov : ∀ b c (q : PrimeSpectrum (Y.chartImpl b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉ q.asIdeal)
    (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.chartImpl b ≤ Y.chartImpl b ⊔ Y.chartImpl c)).toRingHom) ≫ ι b =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_right : Y.chartImpl c ≤ Y.chartImpl b ⊔ Y.chartImpl c)).toRingHom) ≫ ι c := by
  have := hopen c
  have hs : Y.x b / Y.x c ∈ Y.chartImpl c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hh : Spec.map (CommRingCat.ofHom (Y.chartImpl b ⊔ Y.chartImpl c).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.chartImpl b ≤ Y.chartImpl b ⊔ Y.chartImpl c)).toRingHom) ≫ ι b = η := by
    rw [← Category.assoc, ← Spec.map_comp, ← hη b]
    rfl
  have hr : ∀ Q, ∃ q, (ι c).base q = (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (le_sup_left : Y.chartImpl b ≤ Y.chartImpl b ⊔ Y.chartImpl c)).toRingHom) ≫ ι b).base Q := by
    intro Q
    have hu : (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉
        (PrimeSpectrum.comap (Subalgebra.inclusion
          (le_sup_left : Y.chartImpl b ≤ Y.chartImpl b ⊔ Y.chartImpl c)).toRingHom Q).asIdeal := by
      intro hmem
      have hmemImpl : Subalgebra.inclusion (le_sup_left : Y.chartImpl b ≤ Y.chartImpl b ⊔ Y.chartImpl c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ ∈ Q.asIdeal := hmem
      have honeImpl : Subalgebra.inclusion (le_sup_left : Y.chartImpl b ≤ Y.chartImpl b ⊔ Y.chartImpl c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ *
          (⟨Y.x b / Y.x c, (le_sup_right : Y.chartImpl c ≤ Y.chartImpl b ⊔ Y.chartImpl c) hs⟩ :
            ↥(Y.chartImpl b ⊔ Y.chartImpl c)) = 1 := by
        apply Subtype.ext
        have := Y.x_ne b
        have := Y.x_ne c
        simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, Subalgebra.coe_one]
        field_simp
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmemImpl (isUnit_iff_exists_inv.mpr ⟨_, honeImpl⟩))
    obtain ⟨q', hq'⟩ := (hov b c _).mpr hu
    exact ⟨q', hq'⟩
  obtain ⟨hAB, hEqImpl⟩ := hEqSpec (A := Y.chartImpl c) (B := Y.chartImpl b ⊔ Y.chartImpl c) (ι c) η (hη c)
    _ hh hr
  exact hEqImpl

theorem powIdentity_197 {Y : Model k K} (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η)
    (hov : ∀ b c (q : PrimeSpectrum (Y.chartImpl b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉ q.asIdeal)
    (J : X.IdealSheafData) (b c : Fin (Y.M + 1)) (a : Y.chartImpl b) (ha : a ∈ idealMvPolynomial_12 J (ι b)) :
    ∃ (e : ℕ) (a' : Y.chartImpl c), a' ∈ idealMvPolynomial_12 J (ι c) ∧ (a' : K) = a * (Y.x b / Y.x c) ^ e := by
  have h := congrArg (fun φ => idealMvPolynomial_12 J φ) (specIdentity_17 ι hopen η hη hov b c)
  simp only [specIdentity_13] at h
  have hz : Subalgebra.inclusion (le_sup_left : Y.chartImpl b ≤ Y.chartImpl b ⊔ Y.chartImpl c) a ∈
      (idealMvPolynomial_12 J (ι c)).map (Subalgebra.inclusion
        (le_sup_right : Y.chartImpl c ≤ Y.chartImpl b ⊔ Y.chartImpl c)).toRingHom := by
    rw [← h]
    exact Ideal.mem_map_of_mem _ ha
  have hs : Y.x b / Y.x c ∈ Y.chartImpl c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : ∀ y ∈ Y.chartImpl b ⊔ Y.chartImpl c, ∃ n : ℕ,
      ((⟨Y.x b / Y.x c, hs⟩ : Y.chartImpl c) : K) ^ n * y ∈ Y.chartImpl c := by
    intro y hy
    rw [sup_comm] at hy
    exact powMemChart Y c b y hy
  obtain ⟨n, a', ha', he⟩ := exists_pow_mul_mem_of_mem_map le_sup_right ⟨_, hs⟩ hB
    (idealMvPolynomial_12 J (ι c)) hz
  refine ⟨n, a', ha', ?_⟩
  rw [← he]
  simp only [Subalgebra.coe_inclusion]
  ring

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
