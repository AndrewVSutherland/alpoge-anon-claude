module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.CoefficientNets.DifferentialEqAevalAeval
public import P.ResidueBoxFamilies.CoefficientNets.DistLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.InjectiveIffBijectiveBijectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] in
theorem addIdentity_250 (v : SpecAlgebraicClosureCarrier) (x y : Φ × Fin (r + 1) → ℤ) :
    polynomialIdentityGt_2 v (x + y) = polynomialIdentityGt_2 v x + polynomialIdentityGt_2 v y := by
  funext p
  cases v with
  | none => rfl
  | some s =>
    change (matrixInProof_53 r s).mulVec ((fun l => x (p.1, l)) + fun l => y (p.1, l)) p.2 = _
    rw [Matrix.mulVec_add]
    rfl

def zMod_175 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (γ : Γ) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (zMod_23 p.1 (T γ), zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1) - polynomialIdentityGt_2 v (lift (zMod_23 p.1 (T γ)))))

omit [DecidableEq Φ] [Fintype Γ] in
theorem bijectiveGtZMod_7 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) (γ : Γ) :
    Function.Bijective fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_175 v T p γ := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨Z₁, A₁⟩ ⟨Z₂, A₂⟩ h
  simp only [zMod_175, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hZImpl : Z₁ = Z₂ := by
    funext α
    have := congrFun h1 α
    simpa [zMod_23] using this
  subst hZImpl
  refine Prod.ext rfl ?_
  funext α
  have := congrFun h2 α
  simpa [zMod_23] using this

def algebraMapIdentity (v : SpecAlgebraicClosureCarrier) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : ∀ α, ZMod (q α) :=
  zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1))

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [Fintype Γ] in
theorem zModIdentity_214 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) : algebraMapIdentity v (zMod_175 v T p γ) = algebraMapIdentity v p := by
  funext α
  simp only [algebraMapIdentity, zMod_175, zMod_23, Pi.sub_apply]
  push_cast
  ring

def zMod_256 (v : SpecAlgebraicClosureCarrier) :
    ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ≃ ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  toFun p := (p.1, zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1)))
  invFun p := (p.1, zMod_23 p.2 (-polynomialIdentityGt_2 v (lift p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [zMod_23]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [zMod_23]

theorem zModGt_110 (v : SpecAlgebraicClosureCarrier) (X : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : IsUniformLocal X) :
    IsUniformLocal fun o => algebraMapIdentity v (X o) :=
  comapGt FamilyOperations.toFunInvFunMap _ (comapGt (FamilyOperations.uniqueApplySymmApply (zMod_256 v)) X hX)

def famZMod_22 (v : SpecAlgebraicClosureCarrier) (Y : FamImpl w (∀ α, ZMod (q α))) : FamImpl w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :=
  Y.comapSubmodule (algebraMapIdentity v) (zModGt_110 v)

theorem zModFamZMod_2 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) (Y : FamImpl w (∀ α, ZMod (q α))) :
    Le (zMod_175 v T) (famZMod_22 (q' := q') v Y) (aevalIff : FamImpl w Γ) 0 := by
  refine ⟨bijectiveGtZMod_7 v T, fun A X _ => ?_⟩
  have e : (fun o => algebraMapIdentity v (zMod_175 v T (A o) (X o))) = fun o => algebraMapIdentity v (A o) :=
    funext fun o => zModIdentity_214 v T (A o) (X o)
  change dist (Y.Y (fun o => algebraMapIdentity v (A o)) ⊞₂ _) (Y.Y (fun o => algebraMapIdentity v (zMod_175 v T (A o) (X o))) ⊞₂ _) ≤ 0
  rw [e, dist_self]

def rangeWittVector (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) :
    Φ × Fin (r + 1) → ℤ :=
  polynomialIdentityGt_2 v (lift p.1) - polynomialIdentityGt_2 v (lift (zMod_23 p.1 (T γ))) + polynomialIdentityGt_2 v (T γ)

end ArtinLSeries.ShiftedCoefficientFamilies.InjectiveIffBijectiveBijectiveTheory
