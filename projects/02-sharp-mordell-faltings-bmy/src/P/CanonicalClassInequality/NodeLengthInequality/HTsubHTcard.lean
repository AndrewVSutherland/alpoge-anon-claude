import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod
import P.CanonicalClassInequality.NodeLengthInequality.UnivSup2
import P.CanonicalClassInequality.NodeLengthInequality.UnivBound

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem hTsubHTcard : PointsSpanCondition := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB hg X b S M hM
  have hC := hK.aevalEqAlgebraMap
  choose T hTsub hTcard using fun i =>
    (S.placeNotMemRangeBound hC.ratFunc_8 i).exists_subset_card_eq (2 * S.d i + 1).toNat
  have hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.endInProof) ∉ S.rangeBound := fun i P hP => hTsub i hP
  have hcard : ∀ i, 2 * S.d i < (T i).card := by
    intro i
    rw [hTcard i]
    have := Int.self_le_toNat (2 * S.d i + 1)
    omega
  set B : Finset S.endInProof := Finset.univ.sigma T with hBdefImpl
  choose y hy using hM.hitImpl
  have hspImpl : ∀ β ∈ B, M.sp (y β) = β := by
    intro β hβ
    have hn : β ∉ S.rangeBound := hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
    rcases hy β with h | h
    · exact h
    · rw [h, S.rangeBoundIffTop.mp hn]
  have hinj : ∀ β ∈ B, ∀ β' ∈ B, y β = y β' → β = β' := by
    intro β hβ β' hβ' h
    rw [← hspImpl β hβ, ← hspImpl β' hβ', h]
  refine ⟨B.image y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
    rw [hspImpl β hβ]
    exact hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
  · intro x hx x' hx' hxx'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    rw [hspImpl β hβ, hspImpl β' hβ'] at hxx'
    rw [hxx']
  · intro ψ hψ
    have hreg : ∀ (q : X.R 2 0) β, (y β).oneLeFinrank 0 (q.1 * M.gen X β ^ 2) := fun q β =>
      PointsImpl.genInProof_13 hK hB X b hM.pre q.2 (hy β)
    let e := B.equivFin
    let ev : X.R 2 0 →ₗ[Ω] Fin B.card → Ω :=
      { toFun := fun q k => (y (e.symm k).1).val (q.1 * M.gen X (e.symm k).1 ^ 2)
        map_add' := fun q q' => by
          funext k
          simp only [Submodule.coe_add, add_mul, Pi.add_apply]
          exact (y _).addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hreg q _) (hreg q' _)
        map_smul' := fun a q => by
          funext k
          simp only [Submodule.coe_smul, smul_mul_assoc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          exact (y _).algebraMapIdentity_12 hC a (hreg q _) }
    have hbound : ∀ q, b.1 (ψ q) ≤ PointsImpl.univSup b.1 (ev q) := by
      intro q
      refine (hψ q).trans ((PointsImpl.univBound hK hB hg X b hM T hT hcard y hspImpl q.2).trans ?_)
      refine Finset.sup_le fun β hβ => ?_
      have := Finset.le_sup (f := fun k => b.1 (ev q k)) (Finset.mem_univ (e ⟨β, hβ⟩))
      simpa [ev, e, PointsImpl.univSup] using this
    obtain ⟨c, hc1, hc2Impl⟩ := PointsImpl.castSuccEqLast b.1 (hK.spanRange_3.norm Ω _ _ b.1) ev ψ hbound
    refine ⟨fun x => if h : M.sp x ∈ B then c (e ⟨M.sp x, h⟩) else 0, fun x => ?_, fun q => ?_⟩
    · dsimp only
      split_ifs
      · exact hc1 _
      · simp
    · rw [hc2Impl q, Finset.sum_image hinj, ← Finset.sum_coe_sort B, ← e.sum_comp]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h := hspImpl β.1 β.2
      simp [ev, h]

end Arithmetic.Parshin.CanonicalClassInequality
