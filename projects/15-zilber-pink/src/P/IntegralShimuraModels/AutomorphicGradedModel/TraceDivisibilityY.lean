import P.IntegralShimuraModels.AutomorphicGradedModel.SMemEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open Matrix Module PureShimura.L PureShimura.Dt

theorem traceDivisibilityY : ModelSubmoduleCondition_5 := by
  intro dimInProof_2 m0 k prodEqZero traceDivisibility_2 sp hx pc grImpl subgroupZMod_3 rc D D' C C' σ α y y' y'' u v h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  obtain ⟨a, a', -, isUnitComap, -⟩ := C.wf _ _ _ _ m
  obtain ⟨b, b', -⟩ := C'.wf _ _ _ _ m'
  have ho := fun x => subgroupZMod_3 D' (linExpSym C') σ _ _ v x (pc D' D' C' C') m'
  obtain ⟨β, varLocalHeight, -, li, caImpl, z, r⟩ := sMemEval (T := linExpSym C) (T' := linExpSym C') m0 traceDivisibility_2 hx grImpl (pc D D' C C') h m m' c c' t fun x p =>
    (ho _ (matrixInProof_395 h.1 ((c' x).1 p y a))).imp fun _ => And.right
  obtain ⟨v', w, -⟩ := (m0 D' (linExpSym C') σ _ _ v m').1
  have d := ((dimInProof_2 D U y).2 (t y a).1).2.1
  have im : ∀ (γ : PrimrecConstCondition D'.n D.n ℚ), ∀ x ∈ D.X, matrixInProof_4 γ *ᵥ x ∈ submoduleInProof_2 (U.map γ.mulVecLin) := fun γ x p => by
    rw [submoduleIdentity_3]; exact ⟨x, (t x p).2.1, rfl⟩
  have c1 : SupportMonomialCondition v (U.map α.mulVecLin) (U.map β.mulVecLin) := torZModMapMul w.c (by
    rintro _ ⟨x, p, rfl⟩
    rw [mulVecLin_apply, ← idealSpanEqMatrix, mulVec_mulVec, (idealSpanIff isUnitComap w.c).1 li, ← mulVec_mulVec]
    exact idealSpanMembership (fun z q => Submodule.mem_map_of_mem q) ((iffMulLeExacts isUnitComap).1 caImpl _ (matrixIff_10.2 p)))
  let W := LinearMap.ker (toBilin' (isKillingDistinct D'.L ℝ) y'')
  have c2 := (prodEqZero D' v v' w).2.1 (D'.cenImpl (U.map α.mulVecLin)) ((W.restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℝ).compLeft _)) fun x p => by
    have q : HdImpl D' (matrixInProof_4 α *ᵥ y) x := submoduleIff_4.1 (submoduleMembership p) _ (im α y a)
    obtain ⟨x', -, l⟩ := ho x q
    have := rc D' C' σ (matrixInProof_4 α *ᵥ y) _ v x x' m' q l
    rw [((sp D').2 _ b).2.2 _ (mulVecLinIdentity_2 h.1 d) _ (im α y a) _ (submoduleMembership p), Complex.ofReal_zero, mul_zero, map_zero] at this
    exact ⟨x', (toBilin'_apply' _ _ _).trans (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      Complex.I_ne_zero)), l⟩
  have c3Impl : submoduleInProof_2 (D'.cenImpl (U.map β.mulVecLin)) ≤ W := submoduleIff.2 fun x p => by
    have := (iffMulLeExacts w.c).1 c2 _ ((iffMulLeExacts w.symm.c).1 (k D' v v' w _ _ c1).2.2.2.1 _ (matrixIff_10.2 p))
    rwa [w.lieLeNorm, matrixIff_10] at this
  have zc : y'' - matrixInProof_4 β *ᵥ y' ∈ submoduleInProof_2 (D'.cenImpl (U.map β.mulVecLin)) := submoduleIff_4.2 fun x p => by
    rw [mulVecDotProductEq, neg_eq_zero]
    exact wMembership (W := ⊥) (by rintro _ ⟨x, p, rfl⟩; exact z x p) x p
  have e : y'' = matrixInProof_4 β *ᵥ y' := sub_eq_zero.1 (((sp D').2 _ b').2.1 _ (by
    have := valueEqZero_5 (L := D'.L) (y'' - matrixInProof_4 β *ᵥ y')
    rwa [subIdentity, sub_mulVec, submoduleIff_4.1 zc _ (im β y' a'), sub_zero] at this) (by
    rw [lamNeZero_2, sub_dotProduct, ← toBilin'_apply', c3Impl zc]
    exact (sub_eq_zero.2 (((sp D').2 _ b).2.2 _ (mulVecLinIdentity_2 varLocalHeight d) _ (im β y' a') _ zc).symm).ge))
  exact ⟨β, (r e).1, li, e⟩

end PureShimura.AdelicGaloisAction.ShimuraDatumOperations
