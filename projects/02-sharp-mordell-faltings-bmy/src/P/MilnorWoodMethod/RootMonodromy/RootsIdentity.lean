import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy.MapOnEqOfLeOfCardLeTheory

variable {k d : ℕ}

theorem rootsIdentity (hP : TopBotFinrankBoundBotData) (hk : 0 < k) (u : ComputableIrreducibleCondition k d) {T₀ : ℂ}
    (h : (u.F T₀).Separable) :
    ∃ W : Set ℂ, IsOpen W ∧ T₀ ∈ W ∧ ∃ Y : ℂ → ℂ → ℂ,
      (∀ y ∈ (u.F T₀).roots.toFinset, DifferentiableOn ℂ (Y y) W) ∧
      ∀ T ∈ W, (u.F T).Separable ∧ (u.F T).roots = (u.F T₀).roots.toFinset.val.map fun y => Y y T := by
  classical
  obtain ⟨hcov, hopen, hrestImpl⟩ := hP k d hk
  obtain ⟨hmonImpl, -, -, -, t2SpaceInProof_4⟩ := hrestImpl u
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := hcov (u, T₀) h
  have hsymm : ∀ (x : U) i, (H.symm (x, i)).1.1.1 = x.1 := by
    intro x i
    have := hH (H.symm (x, i))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let W : Set ℂ := {T | ((u, T) : ComputableIrreducibleCondition k d × ℂ) ∈ U} ∩ {T | (u.F T).Separable}
  have isOpenInProof_31 : IsOpen W := by
    refine IsOpen.inter (hU.preimage (by fun_prop)) ?_
    exact hopen.preimage (f := fun T : ℂ => ((u, T) : ComputableIrreducibleCondition k d × ℂ)) (by fun_prop)
  let Y : ℂ → ℂ → ℂ := fun y T => if hT : ((u, T) : ComputableIrreducibleCondition k d × ℂ) ∈ U ∧ (u.F T₀).IsRoot y then
    (H.symm (⟨(u, T), hT.1⟩, (H ⟨⟨((u, T₀), y), hT.2⟩, hxU⟩).2)).1.1.2 else 0
  have oneLeExpExp : ∀ (x : U) i, (x.1.1.F x.1.2).IsRoot (H.symm (x, i)).1.1.2 := by
    intro x i
    have h1 := (H.symm (x, i)).1.2
    rw [hsymm] at h1
    exact h1
  have hY : ∀ y (hy : (u.F T₀).IsRoot y) T (hT : T ∈ W), Y y T =
      (H.symm (⟨(u, T), hT.1⟩, (H ⟨⟨((u, T₀), y), hy⟩, hxU⟩).2)).1.1.2 := by
    intro y hy T hT
    simp only [Y]
    split_ifs with h'
    · rfl
    · exact absurd ⟨hT.1, hy⟩ h'
  have hcont : ∀ y, (u.F T₀).IsRoot y → ContinuousOn (Y y) W := by
    intro y hy
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (Y y) = fun T : W =>
        (H.symm (⟨(u, T.1), T.2.1⟩, (H ⟨⟨((u, T₀), y), hy⟩, hxU⟩).2)).1.1.2 := by
      funext T
      exact hY y hy T.1 T.2
    rw [this]
    fun_prop
  have hmem : ∀ y, (u.F T₀).IsRoot y → ∀ T ∈ W, (u.F T).IsRoot (Y y T) := by
    intro y hy T hT
    rw [hY y hy T hT]
    exact oneLeExpExp ⟨(u, T), hT.1⟩ _
  refine ⟨W, isOpenInProof_31, ⟨hxU, h⟩, Y, fun y hy => ?_, fun T hT => ⟨hT.2, ?_⟩⟩
  · have hy' : (u.F T₀).IsRoot y := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy)
    exact t2SpaceInProof_4 W (Y y) isOpenInProof_31 (hcont y hy') fun T hT => ⟨hT, hT.2, hmem y hy' T hT⟩
  · have hz : ∀ y (hy : (u.F T₀).IsRoot y),
        H ⟨⟨((u, T₀), y), hy⟩, hxU⟩ = (⟨(u, T₀), hxU⟩, (H ⟨⟨((u, T₀), y), hy⟩, hxU⟩).2) :=
      fun y hy => Prod.ext (Subtype.ext (hH _)) rfl
    have hinj : Set.InjOn (fun y => Y y T) ((u.F T₀).roots.toFinset : Set ℂ) := by
      intro y hy y' hy' hyyImpl
      have hy₁ : (u.F T₀).IsRoot y := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy)
      have hy₂ : (u.F T₀).IsRoot y' := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy')
      simp only [hY y hy₁ T hT, hY y' hy₂ T hT] at hyyImpl
      have hw := H.symm.injective (Subtype.ext (Subtype.ext (Prod.ext
        ((hsymm _ _).trans (hsymm _ _).symm) hyyImpl)))
      have hi := congrArg Prod.snd hw
      have hzzImpl := H.injective ((hz y hy₁).trans ((congrArg _ hi).trans (hz y' hy₂).symm))
      exact congrArg (fun w => w.1.1.2) hzzImpl
    have hnd : ((u.F T₀).roots.toFinset.val.map fun y => Y y T).Nodup :=
      Multiset.Nodup.map_on (fun y hy y' hy' => hinj hy hy') (u.F T₀).roots.toFinset.nodup
    symm
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).2 fun a ha => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
      have hy₁ : (u.F T₀).IsRoot y := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy)
      exact (Polynomial.mem_roots hT.2.ne_zero).2 (hmem y hy₁ T hT)
    · rw [Multiset.card_map, Finset.card_val, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h),
        IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree, (hmonImpl T).2, (hmonImpl T₀).2]

end Arithmetic.MilnorWood.RootMonodromy.MapOnEqOfLeOfCardLeTheory
