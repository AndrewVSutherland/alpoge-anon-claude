module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.WittLinearExtension.RandomPointCertificates.SubmoduleUniv2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {carrierInProof_14 : Type} [Fintype carrierInProof_14]

def InjectiveClsCondition (cls : carrierInProof_14 → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → carrierInProof_14) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
def submoduleUniv (cls : carrierInProof_14 → OnePoint K) (lab : carrierInProof_14 → OneCoordFiltration M) {k : ℕ} (x : Fin k → carrierInProof_14) : MonotoneCharZeroCondition p M :=
  submoduleInProof_34 p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then lab (x h.choose) else 0

variable {p}

open Classical in
theorem clsSubmoduleUniv [Nonempty carrierInProof_14] (cls : carrierInProof_14 → OnePoint K) (lab : carrierInProof_14 → OneCoordFiltration M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → MonotoneCharZeroCondition p M → ℝ) {ℓ hMap_8 ε : ℝ} (hlab : ∀ θ, radius (lab θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ hMap_8 * dist w w') (hDecIdentity : 0 ≤ hMap_8) (hε : 0 ≤ ε)
    (hyp : ∀ w : MonotoneCharZeroCondition p M, radius w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then submonoidEnd.isIntegralToSubring (cls θ) (lab θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → carrierInProof_14, if InjectiveClsCondition cls A x then radius (submoduleUniv p cls lab x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → carrierInProof_14, if InjectiveClsCondition cls A x then
          (∑ j, Ψ (cls (x j)) (submoduleUniv p cls lab x)) - (submoduleUniv p cls lab x).ringHomEqSupport else 0) +
        k * (ε + ℓ ^ 2 + ℓ * hMap_8) := by
  classical
  have hℓ : 0 ≤ ℓ := (valueNonneg _).trans (hlab (Classical.arbitrary carrierInProof_14))
  have hc0 : 0 ≤ ℓ ^ 2 + ℓ * hMap_8 := by positivity
  set T : Fin k → (Fin k → carrierInProof_14) → ℝ := fun j x =>
    submonoidEnd.isIntegralToSubring (cls (x j)) (lab (x j)) (submoduleUniv p cls lab x) - Ψ (cls (x j)) (submoduleUniv p cls lab x) with hT
  have hptImpl : ∀ x : Fin k → carrierInProof_14, (if InjectiveClsCondition cls A x then radius (submoduleUniv p cls lab x) ^ 2 else 0) =
      (if InjectiveClsCondition cls A x then (∑ j, Ψ (cls (x j)) (submoduleUniv p cls lab x)) - (submoduleUniv p cls lab x).ringHomEqSupport
        else 0) + ∑ j, (if InjectiveClsCondition cls A x then T j x else 0) := by
    intro x
    by_cases hg : InjectiveClsCondition cls A x
    · simp only [if_pos hg]
      have hdfImpl : submoduleUniv p cls lab x = submoduleUniv_4 p cls lab x := by
        unfold submoduleUniv submoduleUniv_4
        congr
        funext v
        unfold clsLab
        congr
      have H : submonoidEnd.DegMatrixCondition (Finset.univ.image (cls ∘ x)) (clsLab cls lab x) (submoduleUniv_4 p cls lab x) :=
        submoduleInProof_52 p (Finset.univ.image (cls ∘ x)) (clsLab cls lab x)
      rw [← hdfImpl] at H
      have hs : ∑ v ∈ Finset.univ.image (cls ∘ x), submonoidEnd.isIntegralToSubring v (clsLab cls lab x v) (submoduleUniv p cls lab x) =
          ∑ i, submonoidEnd.isIntegralToSubring (cls (x i)) (lab (x i)) (submoduleUniv p cls lab x) :=
        univEqCls lab hg.1 (fun v z => submonoidEnd.isIntegralToSubring v z (submoduleUniv p cls lab x))
      have e1 : radius (submoduleUniv p cls lab x) ^ 2 =
          (∑ i, submonoidEnd.isIntegralToSubring (cls (x i)) (lab (x i)) (submoduleUniv p cls lab x)) - (submoduleUniv p cls lab x).ringHomEqSupport := by
        rw [← H.eq]
        unfold submonoidEnd.TotalDegreeTopCondition
        rw [hs]
      rw [e1]
      simp only [hT]
      rw [Finset.sum_sub_distrib]
      ring
    · simp [if_neg hg]
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → carrierInProof_14, if InjectiveClsCondition cls A x then T j x else 0) ≤
      ε + (ℓ ^ 2 + ℓ * hMap_8) := by
    intro j
    rw [← updateInProof_6 j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
    set y : {i // i ≠ j} → carrierInProof_14 := fun i => x i with hy
    set w := submoduleUniv_4 p cls lab y with hw
    set ValuationConditionInlCondition : Prop := Function.Injective (cls ∘ y) ∧ ∀ i, cls (y i) ∈ A with hGLeMul
    set A' : Set (OnePoint K) := if ValuationConditionInlCondition then A \ Set.range (cls ∘ y) else ∅ with hA'
    have hAdjoinIdentity_2 : A' ⊆ A := by
      simp only [hA']
      split_ifs
      · exact Set.diff_subset
      · exact Set.empty_subset _
    have hrestImpl : ∀ θ, (fun i : {i // i ≠ j} => Function.update x j θ i) = y :=
      fun θ => funext fun i => Function.update_of_ne i.2 _ _
    have hgood : ∀ θ, InjectiveClsCondition cls A (Function.update x j θ) ↔ cls θ ∈ A' := by
      intro θ
      constructor
      · rintro ⟨hinj, hinImpl⟩
        have hG : ValuationConditionInlCondition := by
          refine ⟨fun a b hab => Subtype.ext (@hinj a b ?_), fun i => ?_⟩
          · simpa [hy, Function.comp, Function.update_of_ne a.2, Function.update_of_ne b.2] using hab
          · simpa [hy, Function.update_of_ne i.2] using hinImpl i
        simp only [hA', if_pos hG]
        refine ⟨by simpa using hinImpl j, ?_⟩
        rintro ⟨i, hi⟩
        apply i.2
        apply hinj
        simpa [hy, Function.comp, Function.update_of_ne i.2] using hi
      · intro hθ
        by_cases hG : ValuationConditionInlCondition
        · simp only [hA', if_pos hG] at hθ
          obtain ⟨hLamMembership_3, algOfSizeAlgebraMap_3⟩ := hθ
          obtain ⟨hinj, hinImpl⟩ := hG
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a = j <;> by_cases hb : b = j
            · rw [ha, hb]
            · exfalso
              apply algOfSizeAlgebraMap_3
              refine ⟨⟨b, hb⟩, ?_⟩
              subst ha
              simpa [hy, Function.comp, Function.update_of_ne hb] using hab.symm
            · exfalso
              apply algOfSizeAlgebraMap_3
              refine ⟨⟨a, ha⟩, ?_⟩
              subst hb
              simpa [hy, Function.comp, Function.update_of_ne ha] using hab
            · have := @hinj ⟨a, ha⟩ ⟨b, hb⟩
                (by simpa [hy, Function.comp, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
              exact congrArg Subtype.val this
          · by_cases hi : i = j
            · subst hi
              simpa using hLamMembership_3
            · simpa [hy, Function.update_of_ne hi] using hinImpl ⟨i, hi⟩
        · simp only [hA', if_neg hG] at hθ
          exact hθ.elim
    have hwn : radius w ≤ k * ℓ := by
      refine (submoduleUnivLeCard cls y hℓ hlab).trans (mul_le_mul_of_nonneg_right ?_ hℓ)
      exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin k))
    have hClsBound : ∀ θ, (if InjectiveClsCondition cls A (Function.update x j θ) then T j (Function.update x j θ) else 0) ≤
        (if cls θ ∈ A' then submonoidEnd.isIntegralToSubring (cls θ) (lab θ) w - Ψ (cls θ) w else 0) +
          (if cls θ ∈ A' then ℓ ^ 2 + ℓ * hMap_8 else 0) := by
      intro θ
      by_cases hg : InjectiveClsCondition cls A (Function.update x j θ)
      · have hθ : cls θ ∈ A' := (hgood θ).1 hg
        rw [if_pos hg, if_pos hθ, if_pos hθ]
        have hxj : Function.update x j θ j = θ := by simp
        have hd : dist (submoduleUniv p cls lab (Function.update x j θ)) w ≤ radius (lab θ) := by
          have h1 := distLeLab_2 (p := p) lab hg.1 j
          rw [hrestImpl θ, hxj] at h1
          have hdfImpl : submoduleUniv p cls lab (Function.update x j θ) = submoduleUniv_4 p cls lab (Function.update x j θ) := by
            unfold submoduleUniv submoduleUniv_4
            congr
            funext v
            unfold clsLab
            congr
          rw [hdfImpl]
          exact h1
        have hd' : dist (submoduleUniv p cls lab (Function.update x j θ)) w ≤ ℓ := hd.trans (hlab θ)
        simp only [hT, hxj]
        have c1 := submonoidEnd.subLeDist_5 (submoduleUniv p cls lab (Function.update x j θ)) w (cls θ) (lab θ)
        have c2 := hΨ (cls θ) w (submoduleUniv p cls lab (Function.update x j θ))
        rw [dist_comm] at c2
        have m1 : radius (lab θ) * dist (submoduleUniv p cls lab (Function.update x j θ)) w ≤ ℓ * ℓ :=
          mul_le_mul (hlab θ) hd' dist_nonneg hℓ
        have prodEqMul : hMap_8 * dist (submoduleUniv p cls lab (Function.update x j θ)) w ≤ hMap_8 * ℓ :=
          mul_le_mul_of_nonneg_left hd' hDecIdentity
        have e3Impl : ℓ ^ 2 + ℓ * hMap_8 = ℓ * ℓ + hMap_8 * ℓ := by ring
        rw [e3Impl]
        linarith
      · have hθ : cls θ ∉ A' := fun h => hg ((hgood θ).2 h)
        rw [if_neg hg, if_neg hθ, if_neg hθ, add_zero]
    calc (𝔼 θ, if InjectiveClsCondition cls A (Function.update x j θ) then T j (Function.update x j θ) else 0)
        ≤ 𝔼 θ, ((if cls θ ∈ A' then submonoidEnd.isIntegralToSubring (cls θ) (lab θ) w - Ψ (cls θ) w else 0) +
            (if cls θ ∈ A' then ℓ ^ 2 + ℓ * hMap_8 else 0)) := Finset.expect_le_expect fun θ _ => hClsBound θ
      _ = (𝔼 θ, if cls θ ∈ A' then submonoidEnd.isIntegralToSubring (cls θ) (lab θ) w - Ψ (cls θ) w else 0) +
            𝔼 θ, (if cls θ ∈ A' then ℓ ^ 2 + ℓ * hMap_8 else 0) := Finset.expect_add_distrib _ _ _
      _ ≤ ε + (ℓ ^ 2 + ℓ * hMap_8) := by
          gcongr
          · exact hyp w hwn A' hAdjoinIdentity_2
          · refine (Finset.expect_le_expect fun θ _ => ?_).trans
              (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
            split_ifs
            · exact le_rfl
            · exact hc0
  calc (𝔼 x : Fin k → carrierInProof_14, if InjectiveClsCondition cls A x then radius (submoduleUniv p cls lab x) ^ 2 else 0)
      = 𝔼 x : Fin k → carrierInProof_14, ((if InjectiveClsCondition cls A x then (∑ j, Ψ (cls (x j)) (submoduleUniv p cls lab x)) -
          (submoduleUniv p cls lab x).ringHomEqSupport else 0) + ∑ j, (if InjectiveClsCondition cls A x then T j x else 0)) :=
        Finset.expect_congr rfl fun x _ => hptImpl x
    _ = (𝔼 x : Fin k → carrierInProof_14, if InjectiveClsCondition cls A x then (∑ j, Ψ (cls (x j)) (submoduleUniv p cls lab x)) -
          (submoduleUniv p cls lab x).ringHomEqSupport else 0) + ∑ j, 𝔼 x : Fin k → carrierInProof_14, (if InjectiveClsCondition cls A x then T j x else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    _ ≤ (𝔼 x : Fin k → carrierInProof_14, if InjectiveClsCondition cls A x then (∑ j, Ψ (cls (x j)) (submoduleUniv p cls lab x)) -
          (submoduleUniv p cls lab x).ringHomEqSupport else 0) + ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * hMap_8)) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end ZeroFreeHalfPlane
