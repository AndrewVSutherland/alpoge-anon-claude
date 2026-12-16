import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace unfoldHD

variable {K : Type} [Field K] [Algebra ℂ K] {S : Subalgebra ℂ K} {ev : S →ₐ[ℂ] ℂ}
  {V : K → ℂ → Prop}

theorem uEqV_9 (logHeightLeFinrank : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r : K} {v u : ℂ}
    (hvImpl : V r v) (hu : V r u) : v = u := by
  obtain ⟨_, rfl⟩ := (logHeightLeFinrank r v).1 hvImpl
  obtain ⟨_, rfl⟩ := (logHeightLeFinrank r u).1 hu
  rfl

theorem algebraMapInProof_2 (logHeightLeFinrank : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r s : K} {v u : ℂ}
    (hrv : V r v) (hsuImpl : V s u) : V (r * s) (v * u) := by
  obtain ⟨hr, rfl⟩ := (logHeightLeFinrank r v).1 hrv
  obtain ⟨hs, rfl⟩ := (logHeightLeFinrank s u).1 hsuImpl
  refine (logHeightLeFinrank _ _).2 ⟨S.mul_mem hr hs, ?_⟩
  rw [show (⟨r * s, S.mul_mem hr hs⟩ : S) = ⟨r, hr⟩ * ⟨s, hs⟩ from rfl, map_mul]

theorem algebraMapEqSum (logHeightLeFinrank : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((logHeightLeFinrank _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((logHeightLeFinrank _ _).1 (h i)).2
  refine (logHeightLeFinrank _ _).2 ⟨S.sum_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∑ i ∈ s, f i, S.sum_mem fun i _ => hm i⟩ : S) = ∑ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

theorem prodIdentity_4 (logHeightLeFinrank : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((logHeightLeFinrank _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((logHeightLeFinrank _ _).1 (h i)).2
  refine (logHeightLeFinrank _ _).2 ⟨S.prod_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∏ i ∈ s, f i, S.prod_mem fun i _ => hm i⟩ : S) = ∏ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i

theorem elimInrEqProd {n : ℕ} (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (a : ℂ) (i : Fin n) :
    a / elimInr_4 i w = a * w i / ∏ j, w j := by
  have hO : elimInr_4 i w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  rw [div_eq_div_iff hO hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  simp only [elimInr_4]
  ring

end unfoldHD

theorem unfoldHD : ArithmeticCondition_465 := by
  unfold ArithmeticCondition_465 ModelDerivationCondition_2
  intro hSubmoduleLeM hVMemL K _ _ X p t P D D' z z' c y w w' g g' h h' δ A hP hD hD' hvImpl hs hs' hδ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, logHeightLeFinrank⟩ := hVMemL ℂ K X P b hP hb
  have e1 : srcStrictBound D c y = adjugateEqPerm D z' * srcStrictBound D' c y := ((hSubmoduleLeM ℂ K p t D c y 0).2 D' z' hD').2.2
  refine ⟨unfoldHD.uEqV_9 logHeightLeFinrank hs (by rw [e1]; exact unfoldHD.algebraMapInProof_2 logHeightLeFinrank hδ hs'),
    fun hw l => ?_⟩
  have e2 : consInProof_2 D c y (z' l) = ∑ i, D i (z' l) * consInProof_2 D c y (z i) :=
    ((hSubmoduleLeM ℂ K p t D c y (z' l)).2 D z hD).1
  have e3Impl : consInProof_2 D c y (z' l) = adjugateEqPerm D z' * consInProof_2 D' c y (z' l) :=
    ((hSubmoduleLeM ℂ K p t D c y (z' l)).2 D' z' hD').2.1
  have h1 : ∀ i, (consInProof_2 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i =
      consInProof_2 D c y (z i) * ∏ j, z j := fun i => by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h1Impl : (consInProof_2 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l =
      consInProof_2 D' c y (z' l) * ∏ j, z' j := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have key : (∏ j, z' j) * ∑ i, (consInProof_2 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i *
      D i (z' l) = adjugateEqPerm D z' * (∏ j, z j) *
        ((consInProof_2 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l) := by
    simp_rw [h1, h1Impl]
    rw [show (∑ i, consInProof_2 D c y (z i) * (∏ j, z j) * D i (z' l)) =
        (∏ j, z j) * consInProof_2 D c y (z' l) by
      rw [e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, e3Impl]
    ring
  have hL := unfoldHD.algebraMapInProof_2 logHeightLeFinrank (unfoldHD.prodIdentity_4 logHeightLeFinrank Finset.univ z' w' fun j =>
      (hvImpl j).2.1) (unfoldHD.algebraMapEqSum logHeightLeFinrank Finset.univ _ (fun i => g i * w i * A i l) fun i =>
      unfoldHD.algebraMapInProof_2 logHeightLeFinrank (unfoldHD.algebraMapInProof_2 logHeightLeFinrank (hvImpl i).2.2.1 (hvImpl i).1)
        ((hvImpl l).2.2.2.2 i))
  have hR := unfoldHD.algebraMapInProof_2 logHeightLeFinrank (unfoldHD.algebraMapInProof_2 logHeightLeFinrank hδ
      (unfoldHD.prodIdentity_4 logHeightLeFinrank Finset.univ z w fun j => (hvImpl j).1))
      (unfoldHD.algebraMapInProof_2 logHeightLeFinrank (hvImpl l).2.2.2.1 (hvImpl l).2.1)
  rw [key] at hL
  have E := unfoldHD.uEqV_9 logHeightLeFinrank hL hR
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).1
  have hW' : ∏ j, w' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).2
  calc ∑ i, g i / elimInr_4 i w * A i l = (∑ i, g i * w i * A i l) / ∏ j, w j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [unfoldHD.elimInrEqProd w (fun j => (hw j).1)]; ring
    _ = δ * (g' l * w' l / ∏ j, w' j) := by
        field_simp
        linear_combination E
    _ = δ * (g' l / elimInr_4 l w') := by
        rw [unfoldHD.elimInrEqProd w' (fun j => (hw j).2)]

end Arithmetic.RegularForms
