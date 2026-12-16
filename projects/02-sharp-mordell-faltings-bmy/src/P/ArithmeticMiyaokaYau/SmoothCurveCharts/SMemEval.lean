import P.ArithmeticMiyaokaYau.SmoothCurveCharts.CastSuccEqLast
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
open KaehlerDifferential SmoothCurve

lemma finiteTypeInProof_11 (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (P : Algebra.Presentation R B (Fin (n + 1)) (Fin n)) : Algebra.FiniteType R B :=
  Algebra.FiniteType.of_surjective (MvPolynomial.aeval P.val)
    (fun x => ⟨P.σ x, P.aeval_val_σ x⟩)

variable (A R subsemiringMvPolynomial B S K E : Type) [CommRing A] [IsDomain A] [CommRing R] [CommRing subsemiringMvPolynomial] [CommRing B] [CommRing S]
  [IsLocalRing S] [IsDomain S] [Field K] [Field E]
  [Algebra A E] [Algebra E K] [Algebra A K] [IsScalarTower A E K] [IsFractionRing A E]
  [Algebra A subsemiringMvPolynomial] [Algebra subsemiringMvPolynomial K] [IsScalarTower A subsemiringMvPolynomial K] [Algebra.FormallyUnramified A subsemiringMvPolynomial]
  [Algebra R subsemiringMvPolynomial] [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
  [Algebra subsemiringMvPolynomial S] [IsScalarTower R subsemiringMvPolynomial S] [Algebra S K] [IsScalarTower subsemiringMvPolynomial S K] [IsFractionRing S K]

include A E in
theorem sMemEval (M : Submonoid R) [IsLocalization M subsemiringMvPolynomial] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q]
    (hE : Module.finrank K Ω[K⁄E] = 1) (rank : NodalFamilyLemmas.ComplexCarrier) (sub : NodalFamilyLemmas.DerivationConditionIdealCondition)
    (d : Derivation R B B) (hd : IsDualising d) :
    Algebra.FormallySmooth subsemiringMvPolynomial S ↔ ∃ b, d b ∉ q := by
  have : Algebra.FormallyEtale R subsemiringMvPolynomial := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  obtain ⟨n, P, hP⟩ := hd
  have : Algebra.FiniteType R B := finiteTypeInProof_11 R B P
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R B S
  constructor
  · intro hs
    by_contra hno
    push Not at hno
    let eRImpl := LinearEquiv.ofBijective _ (bijectiveKaehlerDifferential R subsemiringMvPolynomial S)
    have : Module.Finite S Ω[S⁄subsemiringMvPolynomial] := Module.Finite.equiv eRImpl
    have hK : Module.finrank K Ω[K⁄subsemiringMvPolynomial] = 1 := by
      rw [← (LinearEquiv.ofBijective _ (bijectiveKaehlerDifferential A subsemiringMvPolynomial K)).finrank_eq]
      exact finrankEqOne_4 A E K hE
    obtain ⟨ω, hω⟩ := existsFreeFreeOfFlatOfIsLocalRing subsemiringMvPolynomial S K hK
    obtain ⟨ω', hScIdentity_4⟩ := eRImpl.surjective ω
    have hcyc : ∀ x : Ω[S⁄R], ∃ c : S, x = c • ω' := by
      intro x
      obtain ⟨c, hc⟩ := hω (eRImpl x)
      exact ⟨c, eRImpl.injective (by rw [map_smul, hScIdentity_4, hc])⟩
    let _ : Algebra B (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap B S)).toAlgebra
    let _ : Algebra R (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower B S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R B (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap S _) (algebraMap R S x) = (algebraMap S _) (algebraMap B S (algebraMap R B x))
      rw [IsScalarTower.algebraMap_apply R B S x])
    obtain ⟨d₁, d₂, u, f, hNeInProof⟩ := rank R B d ⟨n, P, hP⟩ (IsLocalRing.ResidueField S) (fun b => by
      change IsLocalRing.residue S (algebraMap B S (d b)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact hno b)
    obtain ⟨D₁, hPowBound_73⟩ := castSuccEqLast R B S _ d₁
    obtain ⟨D₂, hPowBound_75⟩ := castSuccEqLast R B S _ d₂
    apply hNeInProof
    have := intermediateFieldIdentity_4 R S _ ω' hcyc D₁ D₂ (algebraMap B S u) (algebraMap B S f)
    rwa [hPowBound_73, hPowBound_73, hPowBound_75, hPowBound_75] at this
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, hsmImpl⟩ := sub R B d ⟨n, P, hP⟩ q inferInstance ⟨b, hb⟩
    have := hsmImpl.isStandardSmooth
    have hu : IsUnit (algebraMap B S r) := IsLocalization.map_units S (⟨r, hr⟩ : q.primeCompl)
    let _ : Algebra (Localization.Away r) S := (IsLocalization.Away.lift r hu).toAlgebra
    have : IsScalarTower B (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      change algebraMap B S x = IsLocalization.lift _ (algebraMap B _ x)
      rw [IsLocalization.lift_eq])
    have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply R B (Localization.Away r) x,
        ← IsScalarTower.algebraMap_apply B (Localization.Away r) S, ← IsScalarTower.algebraMap_apply R B S])
    have : Algebra.FormallyEtale B (Localization.Away r) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
    have : Algebra.FormallyEtale (Localization.Away r) S := Algebra.FormallyEtale.of_restrictScalars (R := B)
    have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R (Localization.Away r) S
    exact Algebra.FormallySmooth.localization_base M

end Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
