module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

def InjectiveAlgebraMapCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
    ∀ h : R, h ≠ 0 → IsLocalization.Away h (localizationAwayMap K h) ∧ ∀ h', h' ∣ h → localizationAwayMap K h' ≤ localizationAwayMap K h

def SubmonoidIsLocalizationCondition_8 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι),
    ∃ e : B ⊗[A] chartImpl A y c ≃ₐ[B] chartImpl B y c, ∀ t : chartImpl A y c, (e ((1 : B) ⊗ₜ[A] t) : K) = t

def SubmonoidIsLocalizationCondition : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    (∀ c, Algebra.Smooth A (chartImpl A y c) → Algebra.Smooth B (chartImpl B y c)) ∧
    (∀ (L : Type) [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L],
      ChartMembershipChartCondition A L y → ChartMembershipChartCondition B L y) ∧
    ∀ (L : Type) [CommRing L] (c : ι) (x : B →+* L) (e : chartImpl A y c →+* L),
      (∀ a, e (algebraMap A _ a) = x (algebraMap A B a)) →
        ∃ e' : chartImpl B y c →+* L, ∀ b, e' (algebraMap B _ b) = x b

def ArithmeticAbelianHeightsCondition_45 : Prop := SubmonoidIsLocalizationCondition_8 → SubmonoidIsLocalizationCondition

def SubmonoidIsLocalizationCondition_3 : Prop :=
  ∀ (A B K ι ν : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (g : ℕ) (y : ι → K)
    (P : DerivDerivationVolumeMinorData A ν g y), ∃ P' : DerivDerivationVolumeMinorData B ν g y,
      (∀ j f, P'.deriv j f = P.deriv j f) ∧ P'.carrierInProof_2 = P.carrierInProof_2 ∧ P'.volume = P.volume ∧
      (∀ E, P'.minor E = algebraMap A B (P.minor E)) ∧ ∀ c, P.ChartDerivCondition c → P'.ChartDerivCondition c

def SubmonoidIsLocalizationCondition_4 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    evalEqZero_4 B y = idealMvPolynomial_18 A B y ∧ (MvPolynomialAevalCondition_11 A y → MvPolynomialAevalCondition_11 B y)

def SubmonoidIsLocalizationCondition_5 : Prop :=
  ∀ (A B K ι J : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [Fintype J] (M : Submonoid A) [IsLocalization M B]
    (y : ι → K) (m : ℕ) (l : J → iteratedPreimage A y m →ₗ[A] A),
    (∃ s : J → iteratedPreimage A y m, ∀ t, t = ∑ j, l j t • s j) →
      ∃ l' : J → iteratedPreimage B y m →ₗ[B] B,
        (∀ j (t : K) (ht : t ∈ iteratedPreimage A y m), ∃ ht' : t ∈ iteratedPreimage B y m,
          l' j ⟨t, ht'⟩ = algebraMap A B (l j ⟨t, ht⟩)) ∧
        ∃ s : J → iteratedPreimage B y m, ∀ t, t = ∑ j, l' j t • s j

def SubmonoidIsLocalizationCondition_7 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [Finite ι] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m r : ℕ),
    Function.Injective (algebraMap A K) → Function.Injective (algebraMap B K) →
    Module.finrank A (iteratedPreimage A y m) = r → Module.rank B (iteratedPreimage B y m) ≤ r

def SubmonoidIsLocalizationCondition_6 : Prop :=
  ∀ (A B σ : Type) [CommRing A] [CommRing B] [Algebra A B] [Fintype σ] [DecidableEq σ]
    (M : Submonoid A) [IsLocalization M B] (f : σ → A) (W : A), PartDerivationExpandOnFunData ℤ f W →
      Nonempty (PartDerivationExpandOnFunData ℤ (fun i => algebraMap A B (f i)) (algebraMap A B W))

end Arithmetic.AbelianHeights.MinorPatches
