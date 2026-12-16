import P.FixedDegreeWittMethod.CharacteristicPElimination.MvPolynomialIdentity
import P.FixedDegreeWittMethod.CharacteristicPElimination.MonicEqZero
import P.FixedDegreeWittMethod.CharacteristicPElimination.ExistsSubmoduleSubfield

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : DataImpl p α β κ)

private theorem algebraMapIdentity_228 {r w : D.Field} (hr : r ∈ D.evalEqZero_4)
    (hw : w ∈ D.isUnitGtElim D.matrixIdentityLen) :
    ∃ Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * (r * w) ∧
      D.mvPolynomialElimInr Q ∈ (D.dataAt 0 ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.matrixIdentityLen ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.matrixIdentityLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen := by
      calc (D.n * D.N + 1) * D.matrixIdentityLen = 1 * ((D.n * D.N + 1) * D.matrixIdentityLen) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.matrixIdentityLen) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.addBound_59)
  have hkkImpl : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.matrixIdentityLen := by
      have hw : D.k ≤ D.matrixIdentity_59 := by
        unfold matrixIdentity_59
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold matrixIdentityLen
      calc D.k ≤ D.matrixIdentity_59 := hw
        _ ≤ 2 * D.matrixIdentity_59 := by omega
        _ ≤ 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.matrixIdentityLen ≤ (D.n * D.N + 1) * D.matrixIdentityLen := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.hPowBound_30)))
  obtain ⟨Z, -, hInrEqElim, hZImpl⟩ := D.monicEqZero hr hkkImpl
  obtain ⟨O, hO, hProdEqBy_2⟩ := D.mvPolynomialIdentity_29 hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, hInrEqElim, hProdEqBy_2, mvPolynomialInProof_80]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right hZImpl) ?_
  have hO' : D.mvPolynomialElimInr O ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * D.matrixIdentityLen : ℕ) :=
    ((D.primeCharP_2 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hO' ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem powZeroPowOne (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) : D.ContainsSpecialLinearNumberField 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.isUnitGtElim (D.polynomialMvPolynomial_7 0) ≤ D.isUnitGtElim D.matrixIdentityLen :=
    D.iSupMonoLe (by
      exact_mod_cast Nat.le_of_add_right_le (D.powBoundInProof_149 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * y ∧
      D.mvPolynomialElimInr Q' ∈ (D.dataAt 0 ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.algebraMapIdentity_228 hr (hle hw)) ?_
    rintro x z ⟨tgtInProof, hx, hQx⟩ ⟨subringInProof_60, hz, hQz⟩
    exact ⟨tgtInProof + subringInProof_60, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
