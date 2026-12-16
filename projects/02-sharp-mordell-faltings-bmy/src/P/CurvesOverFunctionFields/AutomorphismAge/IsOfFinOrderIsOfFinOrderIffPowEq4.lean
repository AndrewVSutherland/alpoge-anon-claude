import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

namespace MinimalPeriodPosIffMemPeriodicPtsTheory

open Function

theorem submoduleZModEqAlg {α : Type} (f : α → α) (hf : ∀ x, 0 < minimalPeriod f x) (Z : Finset α) : (∀ x, f x ∈ Z ↔ x ∈ Z) →
    ∃ R ⊆ Z, (∀ x ∈ Z, f x = x → x ∈ R) ∧
      ∀ w : α → ℤ, (∀ x, w (f x) = w x) → ∑ x ∈ Z, w x = ∑ x ∈ R, minimalPeriod f x * w x := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    intro hZImpl
    rcases Z.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    let O := (range (minimalPeriod f y)).image fun k => f^[k] y
    have spanInProof_21 : ∀ x, x ∈ O ↔ ∃ k, f^[k] y = x := fun x => ⟨fun h => (mem_image.1 h).imp fun _ h => h.2, fun ⟨k, h⟩ =>
      mem_image.2 ⟨_, mem_range.2 (Nat.mod_lt k (hf y)), iterate_mod_minimalPeriod_eq.trans h⟩⟩
    have it : ∀ {β : Type} (w : α → β), (∀ x, w (f x) = w x) → ∀ x ∈ O, w x = w y := fun w hw x hx => by
      obtain ⟨k, rfl⟩ := (spanInProof_21 x).1 hx
      clear hx
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', hw, ih]
    have hEvalIdentity_37 : O ⊆ Z := fun x hx => (it (· ∈ Z) (fun x => propext (hZImpl x)) x hx).symm ▸ hy
    have derivationGtGt : y ∈ O := (spanInProof_21 y).2 ⟨0, rfl⟩
    have back : ∀ x, f^[minimalPeriod f x - 1] (f x) = x := fun x => by
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (hf x), iterate_minimalPeriod]
    obtain ⟨R, r1, r2, addBound⟩ := ih (Z \ O) (sdiff_ssubset hEvalIdentity_37 ⟨y, derivationGtGt⟩) fun x => by
      rw [mem_sdiff, mem_sdiff, hZImpl, spanInProof_21, spanInProof_21]
      exact and_congr_right fun _ => not_congr ⟨fun ⟨k, h⟩ => ⟨_, by rw [iterate_add_apply, h, back]⟩,
        fun ⟨k, h⟩ => ⟨k + 1, by rw [iterate_succ_apply', h]⟩⟩
    refine ⟨insert y R, insert_subset hy (r1.trans sdiff_subset), fun x hx h => ?_, fun w hw => ?_⟩
    · by_cases h1 : x ∈ O
      · refine mem_insert.2 (.inl ?_)
        refine (it (x = ·) (fun z => propext ⟨fun e => ?_, fun e => e ▸ h.symm⟩) x h1) ▸ rfl
        rw [← back z, ← e, iterate_fixed h]
      · exact mem_insert_of_mem (r2 x (mem_sdiff.2 ⟨hx, h1⟩) h)
    · rw [sum_insert fun h => (mem_sdiff.1 (r1 h)).2 derivationGtGt, ← addBound w hw, ← sum_sdiff hEvalIdentity_37, add_comm, sum_congr rfl (it w hw),
        sum_const, card_image_of_injOn (by simpa using iterate_injOn_Iio_minimalPeriod), card_range, nsmul_eq_mul]

end MinimalPeriodPosIffMemPeriodicPtsTheory

theorem isOfFinOrderIsOfFinOrderIffPowEq_4 : DistConditionCondition_4 := by
  intro hA hH L K _ _ _ _ X E φ e ζ d s hp
  have hφ : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hp.pos, hp.pow⟩
  have pr := ((hA L K X).2.2 φ φ).2.2.2.2.2.1 hφ
  obtain ⟨h, Z, z1Impl, z2Impl⟩ := hH L K φ hφ
  have inv : ∀ P, mapsToIdentity φ (arithmeticActionImpl φ P) = mapsToIdentity φ P := fun P =>
    Function.minimalPeriod_apply (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (pr P).1)
  obtain ⟨R, r1, r2, addBound⟩ := MinimalPeriodPosIffMemPeriodicPtsTheory.submoduleZModEqAlg (arithmeticActionImpl φ) (fun P => (pr P).1) (Z ∪ E.support) fun P => by
    simp only [mem_union, z1Impl, inv, Finsupp.mem_support_iff, hp.inv]
  have e1 : (s : ℤ) = ∑ Q ∈ R, E Q * mapsToIdentity φ Q := by
    rw [← hp.card, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_of_support_subset _ subset_union_right _ fun _ _ => rfl, addBound _ hp.inv]
    exact sum_congr rfl fun Q _ => mul_comm _ _
  refine ⟨h, R, ?_, e1, fun Q hQ => ?_, fun P h1 h2 => r2 P (mem_union_right _ (by simp [h1])) h2⟩
  · rw [sum_subset subset_union_left (s₂ := Z ∪ E.support) fun P _ hP => by
      rw [not_not.1 (mt (z1Impl P).2 hP), Nat.div_self hφ.orderOf_pos]; rfl, addBound _ fun P => by rw [inv]] at z2Impl
    have e2 : (d : ℤ) + 2 = 2 * genusImpl L K + s := by exact_mod_cast hp.deg
    rw [show (d : ℤ) = 2 * genusImpl L K - 2 + s by omega, z2Impl, e1, add_assoc, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun Q _ => ?_)
    have : (mapsToIdentity φ Q : ℤ) * (orderOf φ / mapsToIdentity φ Q : ℕ) = orderOf φ := by exact_mod_cast Nat.mul_div_cancel' (pr Q).2
    change (mapsToIdentity φ Q : ℤ) * _ + _ = _
    linear_combination this
  · refine (mem_union.1 (r1 hQ)).symm.imp (fun h => (hp.red Q).resolve_left (Finsupp.mem_support_iff.1 h)) fun h => ?_
    exact (Nat.le_of_dvd hφ.orderOf_pos (pr Q).2).lt_of_ne ((z1Impl Q).1 h)

end Arithmetic.FunctionFieldCurves.AutomorphismAge
