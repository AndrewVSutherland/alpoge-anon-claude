module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EffectiveForm
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.DegAeval

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial GeneratedCotangent

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def derivationInProof_115 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    rw [Algebra.smul_def, Derivation.leibniz, algebraMapEqZero_5, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem derivationInProof_106 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) (y : K) :
    derivationInProof_115 (k := k) δ y = δ y := rfl

theorem LogForms.submoduleEqTop_10 (ω : LogForms ρ) (hspImpl : ω.ValuationIdentityElimCondition) (Z : IsAlgClosedCharZeroCondition_2 k r) (hZImpl : ω.AevalCondition Z.o Z.ξ) :
    Submodule.span Z.K (Set.range fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) = ⊤ := by
  by_contra hNeInProof
  obtain ⟨f, rEqZero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hNeInProof)
  set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, v i * w i := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
    intro u
    simp
  have hform : ∀ a, Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (∑ i, v i • Z.D i) = 0 := by
    intro a
    have h : Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (∑ i, v i • Z.D i) = f (fun i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) := by
      rw [hf]
      simp only [IsAlgClosedCharZeroCondition_2.natDegreeIdentity, hδ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
  have hkill := hspImpl Z.K Z.o Z.ξ hZImpl (derivationInProof_115 (∑ i, v i • Z.D i)) fun a => hform a
  have hValueNonneg : ∑ i, v i • Z.D i = 0 :=
    dEqZero_6 Z.ξ Z.adjoin _ fun l => hkill l
  have hv0Impl : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v hValueNonneg
  exact rEqZero (LinearMap.ext fun w => by simp [hf, hv0Impl])

theorem LogForms.mvPolynomialIdentity_204 (ω : LogForms ρ) (hclImpl : ω.Closed) (Z : IsAlgClosedCharZeroCondition_2 k r) (hZImpl : ω.AevalCondition Z.o Z.ξ)
    (a : Fin ω.g) (δ δ' : Derivation ℚ Z.K Z.K) :
    δ (Z.natDegreeIdentity ω.mvPolynomialInProof_64 a δ') - δ' (Z.natDegreeIdentity ω.mvPolynomialInProof_64 a δ) = Z.natDegreeIdentity ω.mvPolynomialInProof_64 a ⁅δ, δ'⁆ := by
  have h := hclImpl Z.K Z.o Z.ξ hZImpl a (derivationInProof_115 δ) (derivationInProof_115 δ')
  simpa [LogForms.value, IsAlgClosedCharZeroCondition_2.natDegreeIdentity, Derivation.commutator_apply] using h

end Corollaries.LogCotangent
