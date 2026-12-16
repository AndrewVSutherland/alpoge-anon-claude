module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.DerivationEqZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial GeneratedCotangent

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
  {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {ω : MvPolynomialHomogeneousIsData_2 ρ} {Z : IsAlgClosedCharZeroCondition_2 k r}

theorem valueEqZero_1029
    (hbrImpl : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.natDegreeIdentity ω a δ') - δ' (Z.natDegreeIdentity ω a δ) = Z.natDegreeIdentity ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  rw [IsAlgClosedCharZeroCondition_2.xEqSum δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hbrImpl]
  simp only [hδ]
  split_ifs <;> simp

theorem subEqZeroEq
    (hbrImpl : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.natDegreeIdentity ω a δ') - δ' (Z.natDegreeIdentity ω a δ) = Z.natDegreeIdentity ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.natDegreeIdentity ω a (δ q)) = δ q (Z.natDegreeIdentity ω a (δ p)) := by
  have h := hbrImpl a (δ p) (δ q)
  have h0 : Z.natDegreeIdentity ω a 0 = 0 := by simp [IsAlgClosedCharZeroCondition_2.natDegreeIdentity]
  rw [valueEqZero_1029 hbrImpl δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

private theorem rangeIdentity_23 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.natDegreeIdentity ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (IsAlgClosedCharZeroCondition_2.xEqSum δ hδ X)

private theorem rangeIdentity_13 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.natDegreeIdentity ω a X = ∑ p, Z.natDegreeIdentity ω (I₀ p) X * Z.natDegreeIdentity ω a (δ p) := by
  have h := congrArg (Z.derivationInProof_27 ω a) (IsAlgClosedCharZeroCondition_2.xEqSum δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, IsAlgClosedCharZeroCondition_2.derivationIdentity_43] using h

theorem valueEqZero_1335
    (hbrImpl : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.natDegreeIdentity ω a δ') - δ' (Z.natDegreeIdentity ω a δ) = Z.natDegreeIdentity ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (hspanImpl : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (hkill : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.natDegreeIdentity ω a (δ q)) = 0)
    (hIntermediateFieldIdentity : ∀ i j, Z.natDegreeIdentity ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.natDegreeIdentity ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.natDegreeIdentity ω (I₀ p) (V j) * δ p (Z.natDegreeIdentity ω a (δ q)) = 0 := fun j a q => by
    rw [← rangeIdentity_23 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.natDegreeIdentity ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.natDegreeIdentity ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.natDegreeIdentity ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.natDegreeIdentity ω (P i) (δ p), fun _ _ => rfl⟩
  have hSumIdentity_9 : ∀ j p, Z.natDegreeIdentity ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (hspanImpl _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have hCoeffIdentity_16 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hIntermediateFieldIdentity i j, rangeIdentity_13 δ hδ (P i) (V j)]
    simp only [hH, hSumIdentity_9, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hVEqNatDegree : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [rangeIdentity_23 δ hδ]
    exact hkill _ (hu c) s p
  have hInfLeLeftIdentity : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, hVEqNatDegree, hV]
  have hMulVecIdentity_2 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => valueEqZero_332 (V c) (mul_eq_one_comm.mp hCoeffIdentity_16) (hInfLeLeftIdentity c) s j
  have hDerivation_3 : ∀ i j a, V i (Z.natDegreeIdentity ω a (V j)) = 0 := fun i j a => by
    rw [rangeIdentity_13 δ hδ a (V j)]
    simp [hSumIdentity_9, Finset.sum_mul, Derivation.leibniz, hMulVecIdentity_2, hVEqNatDegree, hV]
  refine ⟨fun i j => ?_, hDerivation_3⟩
  rw [IsAlgClosedCharZeroCondition_2.xEqSum δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← hbrImpl (I₀ p) (V i) (V j), hDerivation_3, hDerivation_3, sub_zero, zero_smul]

theorem derivationEqZero_7 (errInProof_15 : CharZeroDerivationCondition_9)
    (hbrImpl : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.natDegreeIdentity ω a δ') - δ' (Z.natDegreeIdentity ω a δ) = Z.natDegreeIdentity ω a ⁅δ, δ'⁆)
    (I₀ : Fin Z.n → Fin ω.g) (hI₀ : Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I₀ ≠ 0)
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
      (valueEqZero_1029 hbrImpl δ hLe_2 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v hvImpl u hu
    rw [hmem] at hvImpl hu ⊢
    exact errInProof_15 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.natDegreeIdentity ω t (δ q)) hcomm
      (fun t p q => subEqZeroEq hbrImpl δ hLe_2 t p q) v u hvImpl hu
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
  · refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine isAlgebraicInProof_20 _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivationInProof_29 (Z.matrixIdentity_3 ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (IsAlgClosedCharZeroCondition_2.intermediateFieldIffMatrixIdentity I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact valueEqZero_1335 hbrImpl δ hLe_2 e σ hspan'
      (fun u hu => hkill u ((hmem u).2 hu)) P V
      (fun j => (IsAlgClosedCharZeroCondition_2.matrixIdentityIff δ logHeightLeNum hvalImpl (V j)).1 (hV j)) hIntermediateFieldIdentity

end Corollaries.LogCotangent
