import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.MvPowerSeries
import P.EllipticTranscendence.MultiplicityEstimates.MulMemOfReal
import P.EllipticTranscendence.MultiplicityEstimates.ZMemRange

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory

open MvPowerSeries IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

noncomputable section

section CMFieldPropertiesImpl

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem derivationEqB : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), finRangeFoldr δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [succIdentity_8]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, derivationEqB]
    rfl

theorem derivationIdentity_61 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    finRangeFoldr δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [succIdentity_8]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, derivationEqB, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, derivationIdentity_61]
      rfl

theorem powEqZero_50 (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, powEqZero_50 D k]

theorem valueEqZero_649 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → finRangeFoldr δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [succIdentity_8]
    by_cases ht : μ.tail = 0
    · rw [ht, derivationEqB]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, powEqZero_50]
    · rw [valueEqZero_649 (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), powEqZero_50]

end CMFieldPropertiesImpl

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {m : ℕ}

def polynomialInProof_2 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : addSubmonoidInProof →+* MvPowerSeries (Fin m) ℂ :=
  mvPowerSeries_20 (fun j => Λ.natDegreeBound (u j)) (MvPolynomial.aeval (Λ.maxLeRange w)).toRingHom

theorem polynomialIdentity_192 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : addSubmonoidInProof) :
    polynomialInProof_2 Λ u w b = addSubmonoidMvPowerSeries Λ u w b := rfl

theorem coeffEqMvPolynomial_22 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : addSubmonoidInProof) (μ : Fin m →₀ ℕ) :
    coeff μ (polynomialInProof_2 Λ u w b) =
      MvPolynomial.aeval (Λ.maxLeRange w) (factorialInProof_153 (fun j => Λ.natDegreeBound (u j)) μ b) :=
  mvPowerSeriesEqFactorial _ _ _ _

theorem polynomialIdentity_30 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : addSubmonoidInProof) :
    polynomialInProof_2 Λ u w (c • b) = c • polynomialInProof_2 Λ u w b := by
  ext μ
  rw [coeffEqMvPolynomial_22, factorialIdentity_6, map_smul, coeff_smul, coeffEqMvPolynomial_22, smul_eq_mul]

theorem constantCoeffEqMvPolynomial (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : addSubmonoidInProof) :
    constantCoeff (polynomialInProof_2 Λ u w b) = MvPolynomial.aeval (Λ.maxLeRange w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeffEqMvPolynomial_22, factorialInProof_153]
  simp [derivationEqB]

theorem coeffEqMvPolynomial_7 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : addSubmonoidInProof) (k : Fin m) :
    coeff (Finsupp.single k 1) (polynomialInProof_2 Λ u w b) = MvPolynomial.aeval (Λ.maxLeRange w) (Λ.natDegreeBound (u k) b) := by
  rw [coeffEqMvPolynomial_22, factorialInProof_153, derivationIdentity_61]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem polynomialEqZero_7 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.natDegreeBound v (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, polynomialIdentity_39, mulIdentity_247]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem mvPolynomialEqZero_128 (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.detEqFromCols i).lattice) :
    MvPolynomial.aeval (Λ.maxLeRange w) (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [eisensteinSeriesUpperHalfPlane, nodeInProof, MvPolynomial.aeval_X, castAddIdentity, natAddIdentity_3, Polynomial.coe_aeval_eq_eval]
  rw [PeriodPairMatrixPrimData.traceEqZero, PeriodPairMatrixPrimData.inlEqValueNonpos, PeriodPairMatrixPrimData.derivWeierstrassPInProof, evalEqPeriodPair _ _ _ hw, sub_self]

theorem polynomialEqZero_12 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.detEqFromCols i).lattice) :
    polynomialInProof_2 Λ u w (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 := by
  ext μ
  rw [coeffEqMvPolynomial_22, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [factorialInProof_153, derivationEqB, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact mvPolynomialEqZero_128 Λ w i hw
  · rw [factorialInProof_153, valueEqZero_649 _ μ _ hμ (fun k => polynomialEqZero_7 Λ _ i), smul_zero, map_zero]

theorem zNotMemLattice (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem periodPairNeZero_5 (hinj : PeriodPairLatticeCondition_10) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := zNotMemLattice L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem addDistinct_4 (hinj : PeriodPairLatticeCondition_10) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ subringMvPowerSeries_2 J) (hγ' : γ' ∈ subringMvPowerSeries_2 J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.detEqFromCols i).lattice)
    (hoff' : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.detEqFromCols i).lattice)
    (hdist : γ - γ' ∈ addSubgroupInProof_27 Λ J → γ = γ') (hNeInProof : γ ≠ γ') :
    ∃ i ∈ J, Λ.inlEqValueNonpos i (p1 i + γ i) ≠ Λ.inlEqValueNonpos i (p1 i + γ' i) ∨
      Λ.derivWeierstrassPInProof i (p1 i + γ i) ≠ Λ.derivWeierstrassPInProof i (p1 i + γ' i) := by
  by_contra hallImpl
  push Not at hallImpl
  apply hNeInProof
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.detEqFromCols i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := hallImpl i hi
      have hx' : PeriodPair.weierstrassP (Λ.detEqFromCols i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.detEqFromCols i) (p1 i + γ' i) := by
        simpa [PeriodPairMatrixPrimData.inlEqValueNonpos] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) (p1 i + γ' i) := by
        simpa [PeriodPairMatrixPrimData.derivWeierstrassPInProof] using hy
      have := hinj _ _ _ (hoff i hi) (hoff' i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.detEqFromCols i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory
