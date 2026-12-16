import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.SpreadingOutSubrings.PriorityUp
import P.PureShimuraVarieties.LieLattices.CutOutInWeight

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.K
open PureShimura Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [LstSubgroupCondition K E] {T : intermediateFieldInProof K} {L : LieLattice n} {D : Dt}

class submoduleInProof_25 (s : Sc) {n : ℕ} (L : LieLattice n) (j : outParam ℕ) : Prop where h : MatrixDerivationCondition L (s.mvPolynomialInProof_3 j)
class Dd (s : Sc) (D : Dt) (j : outParam ℕ) : Prop where h : mvPowerSeries_3 D (s.mvPolynomialInProof_3 j)
theorem submoduleInProof_25.dim (h : submoduleInProof_25 s L j) : mulIdentity s n j := ⟨h.h.1⟩
theorem mulIdentity.mulIdentityNatAbs {c : ℤ} (h : |c| ≤ s.mvPolynomialInProof_3 j) : mulIdentity s c.natAbs j := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs c).trans_le h)⟩
instance submoduleInProof_25.c [h : submoduleInProof_25 s L j] {x y z} : mulIdentity s (L.c x y z).natAbs j := .mulIdentityNatAbs (h.h.2 x y z)
instance Dd.idealInProof [h : Dd s D j] : submoduleInProof_25 s D.L j := ⟨h.h.2.1⟩
instance Dd.dim [h : submoduleInProof_25 s D.L j] : mulIdentity s D.n j := h.dim
instance Dd.y [h : Dd s D j] : CsImpl ℝ s D.y₀ j := ⟨h.h.2.2⟩
theorem CsImpl.sNeMass {A : Matrix (Fin m) (Fin n) ℚ} (h : subalgebraInProof_3 (s.mvPolynomialInProof_3 j) A) : CsImpl ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
section
variable {A : Matrix (Fin m) (Fin n) ℚ} [CsImpl ℚ s A j]
instance CsImpl.matrixInProof_4 : CsImpl ℝ s (matrixInProof_4 A) (j + 1) := .instCast
instance CsImpl.matrixInProof_8 [LstSubgroupCondition K ℂ] [subringPadicAlgCl K ℂ] : CsImpl K s (InvariantKernel.matrixInProof_8 A) (j + 1) := .instCast
instance CsImpl.matrixInProof_6 {A : FlipCondition n ℚ} [CsImpl ℚ s A j] : CsImpl ℝ s (W.matrixInProof_6 A) (j + 1) := .instCast
instance CsImpl.isAdicCompleteIdeal {x : MatrixMvPolynomialCondition n ℚ} [CsImpl ℚ s x j] : CsImpl ℝ s (isAdicCompleteIdeal x) (j + 1) := ⟨fun y => (CsImpl.totalDegreeEqAeval (q := x y.1)).al y.2⟩
instance CsImpl.adjoinEqA [LstSubgroupCondition K ℂ] [subringPadicAlgCl K ℂ] {γ : memPts D.n} [∀ x y, mulIdentity s (γ.1 x y).natAbs j] : CsImpl K s (AutomorphicForms.adjoinEqA D γ) (j + 1) := .aevalIdentity_86
variable [LstSubgroupCondition ℝ α] {f : α → MatrixMvPolynomialCondition n ℝ} [h : MvPolynomialCarrier_3 ℝ s f i] [mulIdentity s n k]
instance valuationSubringInProof.aevalIff_2 : valuationSubringInProof ℝ s (fun a => W.aevalIff_2 A (f a)) (max i (max j k) + 3) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (MvPolynomialCarrier_3.valuationStrictBound (M := fun _ => PureShimura.matrixInProof_4 A)).up
instance valuationSubringInProof.arithmeticActionImpl {γ : memPts n} [∀ x y, mulIdentity s (γ.1 x y).natAbs l] : valuationSubringInProof ℝ s (fun a => arithmeticAction γ (f a)) (max i (max l k) + 3) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (MvPolynomialCarrier_3.valuationStrictBound (M := fun _ => γ.1.map (Int.cast : ℤ → ℝ))).up
instance valuationSubringInProof.comapIdentity : valuationSubringInProof ℝ s (fun a => comapIdentity (f a)) i := ⟨h.p.c, fun y => (valuationSubringInProof.instValuationSubring_3 (h := .eNNRealIdentity (h := h.p))).h y.2⟩
end
section
variable [CommRing E] [subringPadicAlgCl K E] [u : submoduleInProof_25 s L j]
instance valuationSubringInProof.ad [LstSubgroupCondition K α] {f : α → Fin n → E} [h : MvPolynomialCarrier_3 K s f i] : valuationSubringInProof K s (fun a => ad L E (f a)) (max i j + 3) :=
  have := h.p; have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.p.c⟩; have := u.dim
  (inferInstance : valuationSubringInProof K s (fun a => ∑ x, f a x • (L.c x).map (Int.cast : ℤ → E)) _).up
instance CsImpl.isKillingDistinct : CsImpl K s (isKillingDistinct L E) (j + 4) :=
  have := u.dim
  ⟨(show Matrix.of (fun x y => ((L.c x).map (Int.cast : ℤ → E) * (L.c y).map (Int.cast : ℤ → E)).trace) = PureShimura.isKillingDistinct L E from
    Matrix.ext fun x y => by simp [PureShimura.isKillingDistinct, trace, mul_apply]) ▸ integralBound s _⟩
end
variable [u : submoduleInProof_25 s D.L j]
instance valuationSubringInProof.e2 [LstSubgroupCondition K α] [LstSubgroupCondition K ℂ] [subringPadicAlgCl K ℂ] {f : α → MatrixMvPolynomialCondition D.n ℂ} [h : MvPolynomialCarrier_3 K s f i] : valuationSubringInProof K s (fun a => D.e2 (f a)) (max i j + 7) :=
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.p.c⟩
  (inferInstance : valuationSubringInProof K s (fun a => 1 + PureShimura.ad D.L ℂ (f a) + (2 : ℂ)⁻¹ • PureShimura.ad D.L ℂ (f a) ^ 2) _).up
variable [LstSubgroupCondition ℝ α] {f g : α → MatrixMvPolynomialCondition D.n ℝ} [h : MvPolynomialCarrier_3 ℝ s f i]
instance valuationSubringInProof.polynomialMvPolynomial : valuationSubringInProof ℝ s (fun a => N.polynomialMvPolynomial D (f a)) (max i j + 7) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (inferInstance : valuationSubringInProof ℝ s (fun a => 1 + (2 : ℝ) • PureShimura.ad D.L ℝ (f a) ^ 2) _).up
instance valuationSubringInProof.summableGtExp : valuationSubringInProof ℝ s (fun a => D.summableGtExp (f a)) (max i j + 10) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (inferInstance : valuationSubringInProof ℝ s (fun a => -(isKillingDistinct D.L ℝ * N.polynomialMvPolynomial D (f a))) _).up
instance valuationSubringInProof.instValuationSubringMax [MvPolynomialCarrier_3 ℝ s g k] : valuationSubringInProof ℝ s (fun a => InvariantKernel.instValuationSubringMax D (f a) (g a)) (max i (max j k) + 14) :=
  (inferInstance : valuationSubringInProof ℝ s (fun a => g a ⬝ᵥ D.summableGtExp (f a) *ᵥ g a) _).up
instance valuationSubringInProof.ofRealIdentity_2 : valuationSubringInProof ℝ s (fun a => D.ofRealIdentity_2 (f a)) (max i j + 3) := valuationSubringInProof.ad (f := fun a => PureShimura.comapIdentity (f a))
instance valuationSubringInProof.pm : valuationSubringInProof ℝ s (fun a => D.pm (f a)) (max i j + 8) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (inferInstance : valuationSubringInProof ℝ s (fun a => (2 : ℂ)⁻¹ • (I • D.ofRealIdentity_2 (f a) - D.ofRealIdentity_2 (f a) ^ 2)) _).up
instance valuationSubringInProof.natDegreeNeEval_2 : valuationSubringInProof ℝ s (fun a => D.natDegreeNeEval_2 (f a)) (max i j + 8) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (inferInstance : valuationSubringInProof ℝ s (fun a => -((2 : ℂ)⁻¹ • (I • D.ofRealIdentity_2 (f a) + D.ofRealIdentity_2 (f a) ^ 2))) _).up

end PureShimuraBounds.K
