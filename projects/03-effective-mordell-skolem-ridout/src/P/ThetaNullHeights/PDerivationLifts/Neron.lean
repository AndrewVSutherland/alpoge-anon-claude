module
public import P.ThetaNullHeights.PDerivationLifts.CharZeroPrimeCondition
public import P.ThetaNullHeights.PDerivationLifts.HaveICharP
public import P.ThetaNullHeights.PDerivationLifts.SecondAlgebraMap
public import P.ThetaNullHeights.PDerivationLifts.MapDvdFinSuccEquiv
public import P.ThetaNullHeights.PDerivationLifts.CastMvPolynomial
public import P.ThetaNullHeights.PDerivationLifts.WeightedHomogeneousComponentIs

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
namespace LiftCondition_14
open MvPolynomial Arithmetic.V.EffectiveForm

theorem isWeightedHomogeneousGtElim {ι k : Type} [Field k] (c : MvPolynomial ι k) :
    (rename (some : ι → Option ι) c).IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using isWeightedHomogeneous_C (fun o : Option ι => o.elim 1 fun _ => 0) a
  | add f g hf hg => simpa using hf.add hg
  | mul_X f i hf =>
    simpa using hf.mul (isWeightedHomogeneous_X k (fun o : Option ι => o.elim 1 fun _ => 0) (some i))

theorem neron (hA : CharZeroPrimeCondition_2) (hJImpl : PrimeCharPCondition_128) (hR : MvPolynomialIsHomogeneousCondition_48)
    (hB : CharZeroPrimeCondition_5) (hH : CharZeroPrimeCondition_3) : LiftCondition_14 := by
  intro hIJ hIntermediateFieldIdentity ι α β γ K _ _ _ _ s s' ρ b n w θ u v π ha hS p _ hp d m z i hz
  obtain ⟨c, hc0, hc⟩ := hS p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) d z hz
  refine ⟨c, hc0, fun j a => ?_⟩
  set G : MvPolynomial (Option ι) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) :=
    (rename some c * (X (some (v j)) * X (some (θ a))) ^ p * X (some (u i)) ^ b * X none ^ (p + b)) ^ m with hG
  have submoduleInProof_679 : G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) ((p + b) * m) := by
    have hX : ∀ l : ι, (X (some l) : MvPolynomial (Option ι) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 0 := fun l => by
      simpa using isWeightedHomogeneous_X (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun o : Option ι => o.elim 1 fun _ => 0) (some l)
    have hT : (X none : MvPolynomial (Option ι) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 1 := by
      simpa using isWeightedHomogeneous_X (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun o : Option ι => o.elim 1 fun _ => 0) none
    have h := (((((isWeightedHomogeneousGtElim c).mul (((hX (v j)).mul (hX (θ a))).pow p)).mul
      ((hX (u i)).pow b)).mul (hT.pow (p + b))).pow m)
    convert h using 1
    simp [smul_eq_mul, mul_comm]
  obtain ⟨P, hP⟩ := hB hIntermediateFieldIdentity ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G fun S _ _ O t y f hf => by
    have := hA hIJ hJImpl hR ι α β γ K s' ρ b n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) ha c hc S O t y f hf i j a
    simpa [G, aeval_rename, Function.comp_def] using pow_mem this m
  obtain ⟨P', hHPLtOfLeOfLt, hP'⟩ := hH ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G _ P submoduleInProof_679 hP
  refine ⟨P', hHPLtOfLeOfLt, fun S _ _ t y D hD hF => ?_⟩
  dsimp only
  rw [hP' S t y D hD hF]
  simp [G, aeval_rename, Function.comp_def]

end LiftCondition_14

public theorem neron_4 : LiftCondition_14 :=
  LiftCondition_14.neron LiftCondition_14.haveICharP_7 LiftCondition_14.secondAlgebraMap
    LiftCondition_14.mapDvdFinSuccEquiv LiftCondition_14.castMvPolynomial
    LiftCondition_14.weightedHomogeneousComponentIs

end Arithmetic.AbelianHeights.ThetaNullHeight
