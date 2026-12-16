module

public import P.EffectiveHeightBounds.LinearRecurrences.ComputableCondition
import P.EffectiveHeightBounds.LinearRecurrences.ValueNonnegLogBound
import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity
import P.EffectiveHeightBounds.LinearRecurrences.HeightLogHeight
import P.EffectiveHeightBounds.LinearRecurrences.AddDivDivLeDivOfNonnegRight

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma powEqMul_109 (a : K) (i : ℕ) : formHeightInProof (a ^ i) = i * formHeightInProof a := by
  have h := heightLogHeight_3 heightIdentity_3 K a (i : ℤ)
  rw [zpow_natCast] at h
  rw [h]
  simp

private lemma powLeAdd_47 {hβ hγ L r : ℕ} (b c : K) (hb : formHeightInProof b ≤ hβ)
    (hc : formHeightInProof c ≤ hγ) (hr : r ≤ L) :
    formHeightInProof (c * b ^ r) ≤ (hγ : ℝ) + L * hβ := by
  have hmul := (addDivDivLeDivOfNonnegRight heightIdentity_3 K c (b ^ r)).1
  rw [powEqMul_109] at hmul
  have hb0Impl : 0 ≤ formHeightInProof b := (valueNonnegLogBound K).2.2.1 b
  have hAevalDistinct : (r : ℝ) ≤ L := by exact_mod_cast hr
  have hpowImpl : (r : ℝ) * formHeightInProof b ≤ L * hβ :=
    calc (r : ℝ) * formHeightInProof b ≤ L * formHeightInProof b := mul_le_mul_of_nonneg_right hAevalDistinct hb0Impl
      _ ≤ L * hβ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)
  linarith

private lemma sumLeAdd_11 {k L hβ hγ r : ℕ} (β γ : Fin k → K)
    (formHeightInProof_10 : ∀ j, formHeightInProof (β j) ≤ hβ) (formHeightInProof_12 : ∀ j, formHeightInProof (γ j) ≤ hγ) (hr : r ≤ L)
    (G : Finset (Fin k)) :
    formHeightInProof (∑ j ∈ G, γ j * β j ^ r) ≤ k * ((hγ : ℝ) + L * hβ + 1) := by
  have hsum := (valueNonnegLogBound K).1 (Fin k) G (fun j => γ j * β j ^ r)
  have hRangeEqBy_2 : ∑ j ∈ G, formHeightInProof (γ j * β j ^ r) ≤ G.card * ((hγ : ℝ) + L * hβ) := by
    have h := Finset.sum_le_sum (s := G)
      (fun j _ => powLeAdd_47 (β j) (γ j) (formHeightInProof_10 j) (formHeightInProof_12 j) hr)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (G.card : ℝ) ≤ k := by
    have h := Finset.card_le_univ G
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogCard : (G.card : ℝ) * Real.log 2 ≤ G.card * 1 :=
    mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)
  have hnn : (0 : ℝ) ≤ hγ + L * hβ + 1 := by positivity
  have hsplit : (G.card : ℝ) * ((hγ : ℝ) + L * hβ + 1) =
      G.card * ((hγ : ℝ) + L * hβ) + G.card * 1 := by ring
  calc formHeightInProof (∑ j ∈ G, γ j * β j ^ r)
      ≤ G.card * ((hγ : ℝ) + L * hβ + 1) := by linarith
    _ ≤ k * ((hγ : ℝ) + L * hβ + 1) := mul_le_mul_of_nonneg_right hcard hnn

theorem univImage_12 : NumberFieldInjectiveCondition_10 := by
  intro K _ _ k L hβ hγ β γ hinj hNeInProof hL hdescInProof formHeightInProof_10 formHeightInProof_12 r hr
  classical
  set V : Finset K := Finset.univ.image (fun j => β j ^ L)
  set grp : K → K := fun v =>
    ∑ j ∈ Finset.univ.filter (fun j => β j ^ L = v), γ j * β j ^ r with addSubgroupOfInProof_3
  set W : Finset K := V.filter (fun v => grp v ≠ 0)
  have hmemV : ∀ w : W, ∃ j, β j ^ L = (w : K) := fun w => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 w.2).1
    exact ⟨j, hj⟩
  refine ⟨W.card, fun s => (W.equivFin.symm s : K), fun s => grp (W.equivFin.symm s),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · refine And.intro (fun s => ?_) (fun s t hst m hm hpowImpl => ?_)
    · obtain ⟨j, hj⟩ := hmemV (W.equivFin.symm s)
      change (W.equivFin.symm s : K) ≠ 0
      rw [← hj]
      exact pow_ne_zero _ (hNeInProof j)
    · obtain ⟨j, hj⟩ := hmemV (W.equivFin.symm s)
      obtain ⟨i, hi⟩ := hmemV (W.equivFin.symm t)
      apply hst
      have oneLeExpExp : (β j / β i) ^ L = 1 := by
        apply hdescInProof
        refine ⟨L * m, Nat.mul_pos hL hm, ?_⟩
        rw [pow_mul, div_pow, hj, hi]
        exact hpowImpl
      have heq : β j ^ L = β i ^ L := by
        rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof i))] at oneLeExpExp
      apply W.equivFin.symm.injective
      apply Subtype.ext
      rw [← hj, ← hi, heq]
  · intro s
    exact (Finset.mem_filter.1 (W.equivFin.symm s).2).2
  · intro s
    obtain ⟨j, hj⟩ := hmemV (W.equivFin.symm s)
    simp only [← hj, powEqMul_109]
    exact mul_le_mul_of_nonneg_left (formHeightInProof_10 j) (Nat.cast_nonneg L)
  · intro s
    have h := sumLeAdd_11 β γ formHeightInProof_10 formHeightInProof_12 hr.le
      (Finset.univ.filter (fun j => β j ^ L = (W.equivFin.symm s : K)))
    push_cast
    exact h
  · intro m
    have htermImpl : ∀ j, γ j * β j ^ (L * m + r) = (γ j * β j ^ r) * (β j ^ L) ^ m := by
      intro j
      rw [pow_add, ← pow_mul]
      ring
    simp_rw [htermImpl]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V)
      (g := fun j => β j ^ L) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    have hSLeUniv : ∀ v ∈ V, ∑ i ∈ Finset.univ.filter (fun i => β i ^ L = v),
        γ i * β i ^ r * (β i ^ L) ^ m = grp v * v ^ m := by
      intro v _
      simp only [addSubgroupOfInProof_3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl hSLeUniv,
      ← Finset.sum_filter_of_ne (p := fun v => grp v ≠ 0) (fun v _ h => left_ne_zero_of_mul h)]
    exact ((Equiv.sum_comp W.equivFin.symm (fun w : W => grp w * (w : K) ^ m)).trans
      (Finset.sum_coe_sort W (fun v => grp v * v ^ m))).symm

end Arithmetic.Roth.Subspace
