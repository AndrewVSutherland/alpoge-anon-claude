import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix MvPowerSeries PadicFrobenius
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open Ideal (span)
section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
variable {p} {m : ℕ} (U V : PadEtaleLamMvPolynomialMvPowerData p W m)
variable {U V}
end
def MvPolynomialTopCondition_129 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e r _ => ∀ m (U V : PadEtaleLamMvPolynomialMvPowerData p e.W m) π, MvPolynomialIsHomogeneousCondition U V π → U.TrdegOverCondition → Nontrivial V.S → ∀ z ∈ U.mvPowerSeries_2,
  ∃ (f : U.S →+* SubmoduleSystemMatrixCondition 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f
section
variable (p : ℕ) {n l m : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
variable {p H μ σ} {k : ℕ} {a : HasDerivAtCondition n m R} {U J : PadEtaleLamMvPolynomialMvPowerData p W m}
end
def ValuationSubringLiftCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : SingleSubmoduleSpanCoprimeData n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → HasDerivAtCondition n m R →
    PadEtaleLamMvPolynomialMvPowerData p W m → Prop) : Prop := XCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : PadEtaleLamMvPolynomialMvPowerData p W m), valuationSubringInProof_5 p W → Lift p σ → Q p H μ σ a U
theorem ValuationSubringLiftCondition.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q} (hEqInProof_47 : ValuationSubringLiftCondition (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) Q) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : ValuationSubringLiftCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) Q := PureShimura.PadicFrobenius.XCondition.up hEqInProof_47
def MvPolynomialTopCondition_84 : Prop := SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : FlipCondition _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  IsUnitCondition H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring F) → SubalgebraSubringCondition H g
def MvPolynomialTopCondition_16 : Prop := ValuationSubringLiftCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (coeffEqSum H μ (a.G.map x)) →
    ∃ I : subringInProof_21 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : subringInProof_21 p H μ σ k a U), (∀ V π, MvPolynomialIsHomogeneousCondition U V π → ∃ I', I.SubalgebraAbsoluteValueCondition I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, IsRegularIsAdicCompleteCondition p A → Lift p φ → repEqZero p H a φ (z.comp I.x) G → (AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G ↔ z.comp I.c.φ = φ.comp z)
def MvPolynomialTopCondition_137 : Prop := ValuationSubringLiftCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 6)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : subringInProof_21 p H μ σ 0 a U) k,
  (∀ u : FlipCondition n U.S, I₀.c.G = derivationSubmodule p H μ U.S * u → SubalgebraSubringCondition H u) →
  ∃ (J : PadEtaleLamMvPolynomialMvPowerData p W m) (I : subringInProof_21 p H μ σ k a J) (π : U.S →+* J.S), InjectiveRangeCondition_2 I π I₀.x
def MvPolynomialTopCondition_104 : Prop := ValuationSubringLiftCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : subringInProof_21 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, IsRegularIsAdicCompleteCondition p A →
  Lift p φ → repEqZero p H I.c φ z G → (∃ Z u, SubmoduleCondition H μ ⊤ Z ∧ DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u ∧ affineHeightIdeal p k u 1 ∧ G = derivationSubmodule p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ PeriodPairMatrixPrimData p H μ σ N, ∃ G', submoduleInProof_38 p H μ ⊤ G' ∧ CommuteIsHomogeneousCondition φ G G' (x.map (z.comp U.j))
def MvPolynomialTopCondition_70 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : HasDerivAtCondition _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.SubringLamCondition p H μ Λ' → (∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (RingHom.id R) η Γ) → repEqZero p H a' a.φ η G' → CommuteIsHomogeneousCondition a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    IsRegularIsAdicCompleteCondition p A → Lift p φ → repEqZero p H a φ z G₁ → repEqZero p H a' φ (z.comp η) G₂ → CommuteIsHomogeneousCondition φ G₁ G₂ (Γ.map z)
def MvPolynomialTopCondition_149 : Prop := XCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : HasDerivAtCondition n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → FlipCondition n (MvPowerSeries ι A)) Γ', IsRegularIsAdicCompleteCondition p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Γ s) ∧ ∀ d : KillKillData (MvPowerSeries ι A), (∀ c, d (C c) = 0) → MvPowerSeriesLiftCondition H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def MvPolynomialTopCondition_103 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e _ => ∀ N, (∀ Γ : FlipCondition e.s.N e.W, mvPolynomialInProof_6 p e.H (ChevalleyGroups.evalGt ⊤ e.μ) N Γ → affineHeightIdeal p (2 * N + 1) (Γ.map e.toRingHomSubtype) Γ →
    ∃ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃ g, IsUnitCondition e.H.L g ∧ Γ * derivationSubmodule p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (FlipCondition e.s.N e.W), ↑s ⊆ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N ∧ ∀ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃! x', x' ∈ s ∧
    ∃ g : FlipCondition e.s.N e.W, IsUnit g ∧ x = g * x'
def MvPolynomialTopCondition_115 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) →
  SubmoduleCondition e.H e.μ ⊤ Z → DerivationSubmoduleDiagonalCondition e.H (ChevalleyGroups.evalGt ⊤ e.μ) u → affineHeightIdeal p (4 * N + 1) u 1 → IsUnit (coeffEqSum e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (derivationSubmodule p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃ g, IsUnitCondition e.H.L g ∧
    constInProof φ (derivationSubmodule p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def MvPolynomialTopCondition_121 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (FlipCondition e.s.N e.W)), ↑S ⊆ EvalCondition_2 e.H e.μ e.toRingHomSubtype →
  (∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, affineHeightIdeal p k g 1 ∨ g ∈ ChevalleyGroups.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    subalgebraValuationSubring e.H π i ∧ (∀ ν (u : e.Wˣ), mvPolynomialInProof_23 e.H π i ν → e.toRingHomSubtype u = u → affineHeightIdeal p 1 (h * e.H.finrankEqSubmodule ν u) (e.H.finrankEqSubmodule ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = EvalCondition_2 e.H e.μ e.toRingHomSubtype
end PureShimura.PadicEtaleCharts
