import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ComplexityPropagation.IsLocalizationLiftAlgHom

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.TopHidingTheory
open PureShimura PureShimura.L Matrix AckLeAckLtAckRightTheory IntermediateField Module
open PureShimura.Top.U hiding subringInProof_5
open PureShimura.W (aevalIff_2 IsStarProjectionCondition)
variable {F G : Sc} {R n m : ℕ} {D H : Dt}

theorem valuationStrictBound {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin m) A) (x) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec M x)
theorem submoduleEqM (li : CardCondition_2 F) (b : ContainsSpecialLinearImpl R) (l : m ≤ R) {M : Matrix (Fin n) (Fin m) ℚ} (i : Function.Injective M.mulVec) (s : subringInProof_5 R M) {x}
    (t : submoduleInProof_32 R (M *ᵥ x)) : submoduleInProof_32 (F R) x := by
  obtain ⟨y, e, q⟩ := (li R _ _ _ _ ⊥ b ((Fintype.card_fin m).trans_le l) (s.map (Rat.castHom ℂ))
    fun j => algebraMapIff_2 (Rat.castHom ℂ) (t j)).2 x (valuationStrictBound (Rat.castHom ℂ) M x).symm
  exact i ((Rat.castHom ℂ).injective.comp_left ((valuationStrictBound (Rat.castHom ℂ) M y).trans e)) ▸ q
theorem subringInProof_329 (g : submoduleCompletion F) {L : LieLattice n} (s : submoduleInProof_25 R L) : subringInProof_5 (F (F R)) (isKillingDistinct L ℚ) := fun i j => by
  have c := (Finset.card_fin n).trans_le s.2.1
  have := sumMembership_12 g (factorialBoundIdentity g s.1) (c.trans (le1Impl g R)) fun x _ => sumMemMul (K := ℚ) g s.1 c (fun y => subringInProof_14 (s.2.2 i x y) (b2Impl s.1))
    fun y => subringInProof_14 (s.2.2 j y x) (b2Impl s.1)
  simpa [isKillingDistinct, trace, mul_apply] using this
theorem finrankLeMinpoly {ι : Matrix (Fin n) (Fin m) ℚ} (i : LinearMap.ker ι.mulVecLin = ⊥) : ι.rank = m := by
  have := ι.mulVecLin.finrank_range_add_finrank_ker
  rwa [i, finrank_bot, finrank_fin_fun] at this

end PureShimuraBounds.ComplexityBounds.TopHidingTheory
