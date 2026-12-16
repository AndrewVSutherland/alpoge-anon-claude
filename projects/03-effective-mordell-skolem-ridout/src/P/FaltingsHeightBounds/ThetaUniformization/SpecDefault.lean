module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry

private lemma abelianVarietyIdentity {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {W U : Y.Opens} (hWU : W ≤ U) (hP : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    AbelianVariety.sectionValue P W (Y.presheaf.map (homOfLE hWU).op s) =
      AbelianVariety.sectionValue P U s := by
  have hPU : ⊤ ≤ P ⁻¹ᵁ U := fun y hy => hWU (hP hy)
  unfold AbelianVariety.sectionValue
  simp only [hP, hPU, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma germToFunctionFieldIdentity_3 {Y : Scheme} [IrreducibleSpace Y] {W U : Y.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U) (s : Γ(Y, U)) :
    (Y.germToFunctionField W).hom (Y.presheaf.map (homOfLE hWU).op s) =
      (Y.germToFunctionField U).hom s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem specDefault : ArithmeticAbelianHeightsCondition_119 := by
  intro polynomialPadicAlgCl_2 F _ A σ U t u N M hM hu hN n c f h V hV hVneImpl hf hvalImpl hsum
  choose LiminfLimUnderTheory hUkImpl s hs hsvImpl using hvalImpl
  obtain ⟨z0, hz0Impl⟩ := hVneImpl
  let pt : Spec (.of ℂ) := default
  let x0 : A.toOver.left := (Additive.toMul (A.levelMapImpl u N M z0)).left.base pt
  have hx0 : ∀ k, x0 ∈ LiminfLimUnderTheory k := fun k =>
    (hsvImpl k z0 hz0Impl).1 (show pt ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  let S : A.toOver.left.Opens :=
    ⟨⋂ k, (LiminfLimUnderTheory k : Set A.toOver.left), isOpen_iInter_of_finite fun k => (LiminfLimUnderTheory k).isOpen⟩
  obtain ⟨W, hWa, hExistsIsAffineOpenMemAndSubsetMem, hBallMembership_2⟩ := exists_isAffineOpen_mem_and_subset (U := S) (Set.mem_iInter.2 hx0)
  have hWU : ∀ k, W ≤ LiminfLimUnderTheory k := fun k x hx => Set.mem_iInter.1 (hBallMembership_2 hx) k
  have hWne : Nonempty W := ⟨⟨x0, hExistsIsAffineOpenMemAndSubsetMem⟩⟩
  let s' : Fin n → Γ(A.toOver.left, W) := fun k =>
    A.toOver.left.presheaf.map (homOfLE (hWU k)).op (s k)
  let V' := V ∩ {z | ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M z)).left ⁻¹ᵁ W}
  have hcont : Continuous fun z : Fin A.dim → ℂ => N.mulVec (((M : ℂ)⁻¹) • z) :=
    Continuous.matrix_mulVec continuous_const (continuous_const_smul _)
  have hIsOpenEqInter : IsOpen V' := hV.inter ((hu.subalgebraBall W 0).1.preimage hcont)
  have hLogEqBy_6 : z0 ∈ V' := by
    refine ⟨hz0Impl, ?_⟩
    intro y _
    obtain rfl : y = pt := Subsingleton.elim (α := ↥(Spec (CommRingCat.of ℂ))) y pt
    exact hExistsIsAffineOpenMemAndSubsetMem
  refine polynomialPadicAlgCl_2 F A σ U t u N M hM hu hN W hWne hWa V' hIsOpenEqInter ⟨z0, hLogEqBy_6⟩ (fun z hz => hz.2) n c s'
    ?_ ?_
  · have hgerm : (fun k => (A.toOver.left.germToFunctionField W).hom (s' k)) = f :=
      funext fun k => (germToFunctionFieldIdentity_3 (hWU k) (s k)).trans (hs k)
    rw [hgerm]
    exact hf
  · intro z hz
    calc ∑ k, c k * AbelianVariety.sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W (s' k)
        = ∑ k, c k * h k z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(hsvImpl k z hz.1).2]
          exact congrArg (c k * ·) (abelianVarietyIdentity _ (hWU k) hz.2 (s k))
      _ = 0 := hsum z hz.1

end Arithmetic.AbelianHeights
