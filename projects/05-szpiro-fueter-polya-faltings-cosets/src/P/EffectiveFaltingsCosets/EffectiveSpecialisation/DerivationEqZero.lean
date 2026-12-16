module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Closed
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.RegAt
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MatrixIdentity
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.SumEqZero
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.IsAlgebraic
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ValueEqZero
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MatrixNeZero
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.FinrankEqM
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ValueEqZero2


@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem derivationEqZero_6 (errInProof_15 : CharZeroDerivationCondition_9) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {deg : carrierInProof_17 → ℕ}
    (relsInProof : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : MvPolynomialHomogeneousIsData_2 ρ) (hω : ω.ClosedImpl) (Z : IsAlgClosedCharZeroCondition_2 k r)
    (aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.matrixIdentity_3 ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.matrixIdentity_3 ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.matrixIdentity_3 ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.matrixIdentity_3 ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.matrixIdentity_3 ω I₀ I) = 0) →
        (∀ i j, Z.natDegreeIdentity ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.natDegreeIdentity ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, hIsRatIdentity, hDetDistinct⟩ := matrixIdentity_42 Z.D (Z.derivationInProof_27 ω) I₀ hI₀
  have hLe_2 : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have logHeightLeNum : ∀ I, Z.matrixIdentity_3 ω I₀ I = (Matrix.of fun i p => Z.natDegreeIdentity ω (I i) (δ p)).det := hIsRatIdentity
  have hvalImpl : ∀ a p, Z.natDegreeIdentity ω a (δ p) = Z.matrixIdentity_3 ω I₀ (Function.update I₀ p a) :=
    fun a p => (hDetDistinct a p).trans (logHeightLeNum _).symm
  set N := submoduleInProof_265 (fun p => δ p) fun aMembership : Fin ω.g × Fin Z.n => Z.natDegreeIdentity ω aMembership.1 (δ aMembership.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h aMembership => h aMembership.1 aMembership.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (IsAlgClosedCharZeroCondition_2.valueEqZero_517 relsInProof hω aevalInProof_85 δ hLe_2 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v hvImpl u hu
    rw [hmem] at hvImpl hu ⊢
    exact errInProof_15 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.natDegreeIdentity ω t (δ q)) hcomm
      (fun t p q => IsAlgClosedCharZeroCondition_2.degAevalDegEq relsInProof hω aevalInProof_85 δ hLe_2 t p q) v u hvImpl hu
  obtain ⟨m, e, σ, heN, sumApply, hspanImpl, hkill⟩ := sumEqZero_12 (fun p => δ p) N hN
  have hspan' : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => hspanImpl u ((hmem u).2 hu)
  have hfin := IsAlgClosedCharZeroCondition_2.finrankEqM δ logHeightLeNum hvalImpl e σ (fun s => (hmem _).1 (heN s)) sumApply hspan'
  obtain ⟨c, R, hDerivation_18, hDerivation_16⟩ :=
    valueEqZero_344 fun I => derivationInProof_29 (Z.matrixIdentity_3 ω I₀ I)
  have hkerImpl : (⨅ i, LinearMap.ker (derivationInProof_29 (Z.matrixIdentity_3 ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (derivationInProof_29 (Z.matrixIdentity_3 ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, derivationIdentity_21] at hX ⊢
    · exact hDerivation_16 X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := matrixNeZero_27 Z.D
    (fun i => derivationInProof_29 (Z.matrixIdentity_3 ω I₀ (R i))) hDerivation_18 (by rw [hkerImpl, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => hDerivation_16 X hX I, fun P V hV hIntermediateFieldIdentity => ?_⟩
  ·
    refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine isAlgebraicInProof_20 _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivationInProof_29 (Z.matrixIdentity_3 ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (IsAlgClosedCharZeroCondition_2.intermediateFieldIffMatrixIdentity I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact IsAlgClosedCharZeroCondition_2.valueEqZero_508 relsInProof hω aevalInProof_85 δ hLe_2 e σ hspan'
      (fun u hu => hkill u ((hmem u).2 hu)) P V
      (fun j => (IsAlgClosedCharZeroCondition_2.matrixIdentityIff δ logHeightLeNum hvalImpl (V j)).1 (hV j)) hIntermediateFieldIdentity

end Corollaries.GeneratedCotangent
