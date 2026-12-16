module
public import P.ThetaNullHeights.SiegelMatrices.ConeEqn
public import P.ThetaNullHeights.SiegelMatrices.ConeHomogeneous

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Fintype

variable {g M s : ℕ} (T : ConeConeFrameData g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.expBound d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (hConeMemRange : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (hMatrixGt : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (hspanImpl : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

theorem coneGt_6
    (hsatImpl : ∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f))
    (hn : ∀ α, ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • Δ α) {e b p₀ : ℕ} (hs : s ≤ p₀)
    (h : T.cone.PrimeSubfieldCondition_5 g e b fun _ => p₀) :
    (coneInProof_27 T f Δ hf hq hConeMemRange hΔ hMatrixGt hspanImpl).PrimeSubfieldCondition_5 g e b fun _ => p₀ := by
  intro d p _ hp x hx
  have hps : ¬ p ∣ s.factorial := fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hdvd) (not_le.mpr (hs.trans_lt hp))
  have hnInProof : ∀ (S : Type) [CommRing S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S]
      (y : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.Pt p (T.cone.θ ⊕ T.cone.η) S),
      (coneInProof_27 T f Δ hf hq hConeMemRange hΔ hMatrixGt hspanImpl).IsPointInProof y → T.cone.IsPointInProof y := by
    intro S _ _ y ⟨hy, α, hα⟩
    refine ⟨fun F hF => ?_, α, ?_⟩
    · obtain ⟨a, ha⟩ := hsatImpl F hF
      refine ExplicitInequalitiesImpl.aevalEqZero_62 (N := s.factorial) (n := a) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) hps hy ?_
      show (s.factorial : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) ^ a * F ∈ Ideal.span (Set.range f)
      rwa [← Nat.cast_pow, ← nsmul_eq_mul]
    · obtain ⟨n, a, hna, he⟩ := hn α
      have hpn : ¬ p ∣ n := fun hdvd =>
        hps ((Nat.Prime.prime (Fact.out : p.Prime)).dvd_of_dvd_pow (hdvd.trans hna))
      have hu := (ExplicitInequalitiesImpl.isUnitWittVector_4 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S hpn).map
        (WittVector.constantCoeff (p := p) (R := S))
      rw [he, nsmul_eq_mul, map_mul, map_natCast, ← WittVector.constantCoeff_apply, map_mul]
      rw [← WittVector.constantCoeff_apply] at hα
      exact hu.mul hα
  obtain ⟨P, hdegImpl, hNeInProof, hPowEqMatrix⟩ := h d p hp x fun j => hnInProof _ _ (hx j)
  exact ⟨P, hdegImpl, hNeInProof, fun S _ _ y hy => hPowEqMatrix S y (hnInProof S y hy)⟩

theorem restrictImpl_2 : ConeConeCondition := by
  intro g M s T e b p₀ hT hs h
  obtain ⟨f, hf, hsatImpl, hqb, hch⟩ := hT.valuationConditionIff
  have hch' := fun α => (hch α).2
  choose n Δ hna hNatAbsIdentity boundedDegree_143 hMatrixGt hspanImpl using hch'
  have hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f) :=
    fun y => (hqb y).imp fun _ h => ⟨h.1, h.2.2⟩
  have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α :=
    fun α => ⟨n α, (hna α).elim fun a ha => ne_zero_of_dvd_ne_zero
      (pow_ne_zero a (Nat.factorial_ne_zero s)) ha, hNatAbsIdentity α⟩
  exact ⟨coneInProof_27 T f Δ (fun j => (hf j).2.2) hq (fun α => (hch α).1) hΔ hMatrixGt hspanImpl,
    coneHspan_2 T f Δ _ hq _ hΔ hMatrixGt hspanImpl fun j => (hf j).1,
    coneHspan T f Δ _ hq _ hΔ hMatrixGt hspanImpl hT (fun j => (hf j).2.1) boundedDegree_143 hqb,
    coneGt_6 T f Δ _ hq _ hΔ hMatrixGt hspanImpl hsatImpl
      (fun α => (hna α).elim fun a ha => ⟨n α, a, ha, hNatAbsIdentity α⟩) hs h⟩

end Arithmetic.AbelianHeights.SizedThetaPresentations
