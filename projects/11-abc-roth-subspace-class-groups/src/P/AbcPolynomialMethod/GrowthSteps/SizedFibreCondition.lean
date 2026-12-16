import P.AbcPolynomialMethod.Specialization.Preimage
import P.AbcPolynomialMethod.GrowthSteps.Tower

noncomputable section

namespace ExplicitBounds.WittVectorMonotoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def IsUnitMvPolynomialCondition_2 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (mvPolynomialInProof_13 c T 𝓜.dl) ∧ evalMvPolynomial c T Θ 𝓜.W = 0 ∧
    ∀ f, mvPolynomialInProof_13 c T 𝓜.dl * v f = evalMvPolynomial c T Θ (𝓜.el f)

def PrimeMvPolynomialCondition_29 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, WittVectorDegrees.AnalyticAtCondition Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ submoduleDep_3 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (mapDomainEqDegree p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (aevalIdentity p _ S)) (N i)).coeff j ∈ submoduleDep_3 p _ S 1 t

def PrimeCharPCondition_139 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → SharpInequalityReduction.CoeffCondition_7 n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ SharpInequalityReduction.CoeffCondition_7 n
        θ' θ

def PrimeCharPCondition_52 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ), 0 < n → R ∈ submoduleDep p _ K 1 k → ∃ R' : SharpInequalityReduction.ExplicitBoundsCarrier_2 K
        n (Option ζ),
      R' ∈ submoduleDep_2 p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def IdealMvPolynomialCondition_95 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    AevalConditionIsUnitCondition_3 𝓜 I → AevalConditionIsUnitCondition_4 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → AevalCondition_3 I c →
      ∃ ρ : Pt p Φ (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
          (v : Pt p Φ A),
          IsUnitMvPolynomialCondition_2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : ProjectiveVarietiesCondition fun _ : Fin s => n, t ≤ asIdealEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (carrierInProof : WittVector p A) (v' : Pt p Φ A),
            IsUnitMvPolynomialCondition_2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierInProof v' ∧
            ∀ f, SharpInequalityReduction.CoeffCondition_7 n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def SizedFibreCondition : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    AevalConditionIsUnitCondition_3 𝓜 I → AevalConditionIsUnitCondition_4 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p), AevalCondition_3 I c →
      ∀ Q₀ : SharpInequalityReduction.ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ submoduleDep p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → SharpInequalityReduction.ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n (Fin s))
          (h : MvPolynomial (Fin s) (ResidueGeometry.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          grpOver p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ submoduleDep p _ _ 1 e ∧ ∀ (κ : AbcToolkit.icc_4 Φ B s) (l E : ℕ) R₀, R₀ ∈ submoduleDep p _ _ 1 k
              →
            κ.SubfieldWittVectorCondition 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ submoduleDep p _ _ 1 e ∧
              AbcToolkit.icc_4.SubfieldWittVectorCondition 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end ExplicitBounds.WittVectorMonotoneTheory
