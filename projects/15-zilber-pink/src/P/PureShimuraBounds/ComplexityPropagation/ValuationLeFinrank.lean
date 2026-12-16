import P.PureShimuraBounds.ComplexityPropagation.FinrankLeMinpoly
import P.PureShimuraBounds.ComplexityPropagation.ComapCast

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.TopHidingTheory
open PureShimura PureShimura.L Matrix AckLeAckLtAckRightTheory IntermediateField Module
open PureShimura.Top.U hiding subringInProof_5
open PureShimura.W (aevalIff_2 IsStarProjectionCondition)
variable {F G : Sc} {R n m : ℕ} {D H : Dt}

theorem valuationLeFinrank (h : WithTopCondition F G) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (dimInProof_2 : PureShimura.F.LieValuationPrimesCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (li : CardCondition_2 F) (ssImpl : SSImpl F) (pderivGt : MatrixEncardCondition_2 F) (sub : MatrixSubmoduleCondition_4 F) :
    SubalgebraCastCondition G := fun D c 𝔱 U R b r => by
  have g := h.1
  have s := (submoduleIff_6.1 b.1).1.mono (le1Impl g R)
  have u := (pderivGt.1 D c 𝔱 R b).1 U r
  obtain ⟨H, φ, inj, hom, la, z⟩ := Top.MulVecNegTopTheory.valueEqZero_126 addBound_3 sp r.1.1 ((dimInProof_2 D U c).2 r.1).2.1
  have iq := Top.MulVecNegTopTheory.linearMapEqBot inj
  have e : U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (Top.MulVecNegTopTheory.uEqSubmodule la).trans (Submodule.map_top _)
  have hq := Top.MulVecNegTopTheory.castInProof_8 hom ℚ
  rw [← Top.MulVecNegTopTheory.matrixEqCast_2] at z
  obtain ⟨H', β, β', ψ, b1Impl, -, -, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := sub D H _ (φ.map Int.cast) c s (finrankLeMinpoly iq) hq (e ▸ u) (b.2.2.2.mono (le1Impl g R)) z
  rw [← e] at aclInProof
  have i : Function.Injective (ψ.map (Int.cast : ℤ → ℚ)).mulVec := fun x y q => by
    rw [phiInProof_2, ← mulVec_mulVec, ← mulVec_mulVec] at q
    simpa [b3Impl] using congrArg (β' *ᵥ ·) (LinearMap.ker_eq_bot.1 iq q)
  have w : ψ.map (Int.cast : ℤ → ℝ) = matrixInProof_4 (φ.map Int.cast) * matrixInProof_4 β := by rw [← mulIdentity_4, ← phiInProof_2]; exact (Top.MulVecNegTopTheory.matrixEqCast_2 ψ).symm
  have Λ := HeckeFrobenius.MapComapEqMapInjectiveOfInjectiveTheory.comapCast addBound_3 dimInProof_2 sp b.2.1 r (φ := ψ) (fun x y q => AdelicGaloisAction.injectiveMatrix (i ((AdelicGaloisAction.castInProof ψ x).symm.trans
      ((congrArg zeroLocusGt q).trans (AdelicGaloisAction.castInProof ψ y))))) (fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    have a := fun {n} (L : LieLattice n) x => show (ad L ℤ x).map (Int.castRingHom ℚ) = ad L ℚ _ from NumberFieldLamCondition.algebraMapIdentity_2 (c := L.c) _ x
    simp only [Matrix.map_mul, a, valuationStrictBound]
    rw [show ψ.map (Int.castRingHom ℚ) = _ from phiInProof_2, Matrix.mul_assoc, b1Impl.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]))
    aclInProof (by rw [w, ← mulVec_mulVec, ← Matrix.mul_assoc, show matrixInProof_4 β *ᵥ _ = _ from b4Impl]; exact (congrArg (· * matrixInProof_4 β) z).trans (Matrix.zero_mul _))
  obtain ⟨s1, s2⟩ := submoduleIff_6.1 pointSubmoduleLePow
  refine ⟨H', _, ψ, _, Λ, submoduleMono (h.valuationBound_10 R 2) pointSubmoduleLePow, SubringCoeffCondition.mono (h.valuationBound_10 R 3) fun x q => ?_, phiInProof.mono (h.valuationBound_10 R 2), fun k => subringMono (subringCardSubringMono g (factorialBoundIdentity g s1.1)
    (b.2.2.2.mono (up g R 0 3) k) (submoduleInProof_157 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1) (phiInProof.map (Int.castRingHom ℝ)) s2 k)) (h.valuationBound_10 R 4)⟩
  obtain ⟨y, y1Impl, y2⟩ := (Submodule.span_le (p := Submodule.map (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin (Submodule.span ℚ
    {x ∈ 𝔱.comap (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin | submoduleInProof_32 (F (F (F R))) x}))).2 (fun v a => by
      obtain ⟨y, y1Impl, rfl⟩ := Λ.tor.ge a.1
      exact ⟨y, Submodule.subset_span ⟨y1Impl, submoduleEqM li s1.1 s1.2.1 i (phiInProof.map (Int.castRingHom ℚ)) a.2⟩, rfl⟩)
    (((ssImpl D _ U 𝔱 s).2.2.2 u).1 (b.2.2.1.mono (le1Impl g R)) (Λ.tor.le ⟨x, q, rfl⟩))
  exact i y2 ▸ y1Impl

end PureShimuraBounds.ComplexityBounds.TopHidingTheory
