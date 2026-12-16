import P.FixedDegreeWittMethod.CharacteristicPElimination.ExistsSubmoduleSubfield
import P.FixedDegreeWittMethod.CharacteristicPElimination.RenameElimInr

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : DataImpl p α β κ)

private theorem pullIdentity_13 (F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) : D.subfieldInProof_34 (pull p (PrimeFieldClosure p) D.n .inl F) = D.mvPolynomialElimInr F := by
  have h1 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PrimeFieldClosure p) _ (fun s => aevalIdentity p (fun _ : α ⊕ β => D.n) (PrimeFieldClosure p) (Sum.inl s)) F := rfl
  rw [subfieldInProof_34, mvPolynomialElimInr, h1, Arithmetic.WittVectorMethod.CharPElimination.pullEqWittVector]
  simp only [Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalIdentity_3]
  rfl

private theorem toRingHomEqEval (l : β) :
    WittVector.map (pull p (PrimeFieldClosure p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (PrimeFieldClosure p) D.n D.den D.num l) = D.valueEqZero_46 (some (.inl l)) := by
  simp only [rel, valueEqZero_46, mvPolynomialInProof_88, mvPolynomialWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval, Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalIdentity_3, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (hbkImpl : 2 * b ≤ D.k') (he : e * D.N ≤ b) {A : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)}
    {Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α} (hA : A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b) (hQ : Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b)
    (h : algebraMap _ D.Field D.subfieldInProof_12 ^ e * D.subfieldInProof_22 A = algebraMap _ D.Field Q) :
    D.mvPolynomialElimInr D.subfieldInProof_12 ^ (e + D.n * (2 * b - 1)) * D.subfieldInProof_34 (D.T A) -
      D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * (2 * b)) * D.mvPolynomialElimInr Q ∈
        D.submoduleSubfield_9 * submoduleDep p _ (PrimeFieldClosure p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨dBImpl, hpd⟩ : ∃ dBImpl, pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) D.subfieldInProof_12 = dBImpl := ⟨_, rfl⟩
  have hdB : aevalIdentityInl p (PrimeFieldClosure p) D.n (β := β) D.den = dBImpl := D.pullEqSubfield.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = dBImpl ^ e * A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have hgvImpl : ev (PrimeFieldClosure p) _ D.valuationIdentity_4 A' = 0 := by
    change D.subfieldInProof_22 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.subfieldEqAlgebraMap, D.subfieldEqAlgebraMap, h, sub_self]
  have hvan : EvalCondition p (PrimeFieldClosure p) D.n D.den D.num A' :=
    D.specIdentity p (PrimeFieldClosure p) α β D.Field D.n D.den D.num D.valuationIdentity_4 A' D.nStrictBound D.injectiveGtValuationIdentity D.subfieldNeZero
      D.subfieldIdentity_14 hgvImpl
  have hfacts := D.primeCharP_2 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have hSubfieldIdentity_23 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b :=
    hfacts.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have hpowImpl : dBImpl ^ e ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (e * D.N : ℕ) := by
    have := powMemDep (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.denSubmoduleDep (β := β) D.nStrictBound D.hDenLeN) e
    rw [hdB] at this
    simpa [Nat.cast_mul] using this
  have hSubfieldEqBy : A' ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep (mulMemDep hpowImpl hA) ?_)
      (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hSubfieldIdentity_23 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.submoduleDepSubfield (2 * b) A' (by omega) hSubfieldEqBy hvan
  rw [hdB] at hT
  have hPowEqBy_138 : D.T A' = dBImpl ^ e * D.T A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * dBImpl ^ D.n := by
    have hQ1Impl : D.T (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q) = pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * dBImpl ^ D.n := by
      rw [← mul_one (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q), D.topLeMapMatrix, D.T_one, mul_one, hdB]
    rw [hA', map_sub, hQ1Impl, ← hpd, ← map_pow, D.topLeMapMatrix]
  have hkeyImpl : dBImpl ^ (e + D.n * (2 * b - 1)) * D.T A - dBImpl ^ (D.n * (2 * b)) * pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q =
      dBImpl ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hPowEqBy_138, h2]
    ring
  have mvPolynomialInProof_1019 : (submoduleInProof_15 p (PrimeFieldClosure p) D.n (2 * b) (rel p (PrimeFieldClosure p) D.n D.den D.num)).map D.subfieldInProof_34.toLinearMap ≤ D.submoduleSubfield_9 :=
    ((D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2 (some ∘ Sum.inl) _ D.valueEqZero_46 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.toRingHomEqEval l]).trans (Arithmetic.WittVectorMethod.IntegerPointTransfer.unfoldSubmoduleLe hbkImpl _)
  have hdegImpl : ∀ c : ℝ, (submoduleDep p _ (PrimeFieldClosure p) 1 c).map D.subfieldInProof_34.toLinearMap ≤ submoduleDep p _ (PrimeFieldClosure p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.subfieldInProof_34.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← hkeyImpl] at h1
  have h2 := mul_le_mul' mvPolynomialInProof_1019 (hdegImpl _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.pullIdentity_13,
    D.pullIdentity_13] at h2
  exact h2

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
