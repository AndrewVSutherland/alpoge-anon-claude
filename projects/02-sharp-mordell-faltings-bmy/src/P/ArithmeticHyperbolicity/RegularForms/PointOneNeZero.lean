import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace pointOneNeZero

open Arithmetic.V.SchemeSetting

variable {K : Type} [Field K] [Algebra ℂ K] {X : Model ℂ K} {P : Fin (X.M + 1) → ℂ}
  {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.chartImpl b)} {ev : detLog q →ₐ[ℂ] ℂ}

theorem uEqV_9 (logHeightLeFinrank : ∀ r v, FramesCondition X r P v ↔ ∃ h : r ∈ detLog q, ev ⟨r, h⟩ = v) {r : K}
    {u v : ℂ} (hu : FramesCondition X r P u) (hvImpl : FramesCondition X r P v) : u = v := by
  obtain ⟨h1, rfl⟩ := (logHeightLeFinrank _ _).1 hu
  obtain ⟨h2, rfl⟩ := (logHeightLeFinrank _ _).1 hvImpl
  rfl

theorem algebraMapInProof_2 (logHeightLeFinrank : ∀ r v, FramesCondition X r P v ↔ ∃ h : r ∈ detLog q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : FramesCondition X r P u) (hs : FramesCondition X s P v) : FramesCondition X (r * s) P (u * v) := by
  obtain ⟨hr', rfl⟩ := (logHeightLeFinrank _ _).1 hr
  obtain ⟨hs', rfl⟩ := (logHeightLeFinrank _ _).1 hs
  exact (logHeightLeFinrank _ _).2 ⟨mul_mem hr' hs', by rw [← map_mul]; rfl⟩

theorem addNePadicValRat (logHeightLeFinrank : ∀ r v, FramesCondition X r P v ↔ ∃ h : r ∈ detLog q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : FramesCondition X r P u) (hs : FramesCondition X s P v) : FramesCondition X (r + s) P (u + v) := by
  obtain ⟨hr', rfl⟩ := (logHeightLeFinrank _ _).1 hr
  obtain ⟨hs', rfl⟩ := (logHeightLeFinrank _ _).1 hs
  exact (logHeightLeFinrank _ _).2 ⟨add_mem hr' hs', by rw [← map_add]; rfl⟩

theorem prodIdentity_4 (logHeightLeFinrank : ∀ r v, FramesCondition X r P v ↔ ∃ h : r ∈ detLog q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, FramesCondition X (r i) P (v i)) :
    FramesCondition X (∏ i ∈ s, r i) P (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (logHeightLeFinrank _ _).2 ⟨one_mem _, by convert map_one ev⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact algebraMapInProof_2 logHeightLeFinrank (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem algebraMapEqSum (logHeightLeFinrank : ∀ r v, FramesCondition X r P v ↔ ∃ h : r ∈ detLog q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, FramesCondition X (r i) P (v i)) :
    FramesCondition X (∑ i ∈ s, r i) P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (logHeightLeFinrank _ _).2 ⟨zero_mem _, by convert map_zero ev⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact addNePadicValRat logHeightLeFinrank (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end pointOneNeZero

theorem pointOneNeZero : ArithmeticCondition_461 := by
  intro hPi hVMemL hCV K _ _ X p t b D z U W ψ c y h g hC hg w hw hh hw0
  obtain ⟨hP, hb1, -⟩ := hC.point w hw
  obtain ⟨q, ev, -, logHeightLeFinrank⟩ := hVMemL ℂ K X (ψ w) b hP (by rw [hb1]; exact one_ne_zero)
  have hderImpl : ∀ l, FramesCondition X (D l (consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i)) (ψ w)
      (fderiv ℂ (g l) w (Pi.single l 1)) := fun l =>
    (hCV K X (p + 1) b D z U W ψ U _ (g l) hC hC.isOpen.1 subset_rfl (hg l)).2 w hw l
  have hz : ∀ i, FramesCondition X (z i) (ψ w) (w i) := hC.value w hw
  have hsum := pointOneNeZero.algebraMapEqSum logHeightLeFinrank Finset.univ
    (fun l => z l * D l (consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    (fun l => w l * fderiv ℂ (g l) w (Pi.single l 1))
    fun l _ => pointOneNeZero.algebraMapInProof_2 logHeightLeFinrank (hz l) (hderImpl l)
  have hprodImpl := pointOneNeZero.algebraMapInProof_2 logHeightLeFinrank
    (pointOneNeZero.prodIdentity_4 logHeightLeFinrank Finset.univ z w fun i _ => hz i) hh
  have hkerImpl : ∀ l, D l (∏ i ∈ Finset.univ.erase l, z i) = 0 := by
    intro l
    refine Finset.prod_induction _ (fun x => D l x = 0) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [Derivation.leibniz, ha, ha', smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro i hi
      rw [hC.dual.1 l i]
      simp [(Finset.ne_of_mem_erase hi).symm]
  have hidImpl : ∑ l, z l * D l (consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) =
      (∏ i, z i) * srcStrictBound D c y := by
    rw [← hPi ℂ K p t D z c y hC.dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, hkerImpl l, smul_zero, zero_add, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ l)]
    ring
  rw [hidImpl] at hsum
  have hEqImpl := pointOneNeZero.uEqV_9 logHeightLeFinrank hsum hprodImpl
  have hNeInProof : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
  have key : ∀ l, fderiv ℂ (g l) w (Pi.single l 1) / elimInr_4 l w =
      w l * fderiv ℂ (g l) w (Pi.single l 1) / ∏ i, w i := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ l), elimInr_4]
    have h1 := hw0 l
    have h2 : ∏ i ∈ Finset.univ.erase l, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
    field_simp
  rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.sum_div, hEqImpl, mul_div_cancel_left₀ _ hNeInProof]

end Arithmetic.RegularForms
