import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition3

noncomputable section

namespace Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

open MvPolynomial Module

namespace MvPolynomialIsHomogeneousCondition_73

def mvPolynomialInProof_91 (F : Type) [Field F] (q D : ℕ) : MvPolynomial (Fin q) F →ₗ[F] (univImage q D → F) :=
  LinearMap.pi fun ν => lcoeff F ν.1

theorem finsuppEqK {q D : ℕ} {ν : Fin q →₀ ℕ} (h : ν ∈ univImage q D) : ν.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [Finsupp.degree_eq_sum]
  simpa using ht

theorem submoduleEqTop_39 {F : Type} [Field F] {q D : ℕ} {β : Type} (e : β → MvPolynomial (Fin q) F)
    (hspanImpl : ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) :
    Submodule.span F (Set.range (mvPolynomialInProof_91 F q D ∘ e)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun F (univImage q D)).span_eq,
    Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  refine ⟨monomial ν.1 1, hspanImpl _ (isHomogeneous_monomial _ (finsuppEqK ν.2)), ?_⟩
  ext ν'
  change (monomial ν.1 (1 : F)).coeff ν'.1 = Pi.basisFun F (univImage q D) ν ν'
  rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with hvalImpl hsub hsub
  · rfl
  · exact absurd (Subtype.ext hvalImpl.symm) hsub
  · exact absurd (congrArg Subtype.val hsub).symm hvalImpl
  · rfl

end MvPolynomialIsHomogeneousCondition_73

open MvPolynomialIsHomogeneousCondition_73 in
theorem hspanExistsLinearIndependent_3 : MvPolynomialIsHomogeneousCondition_73 := by
  intro F _ q D β e _ hspanImpl
  obtain ⟨κ, a, -, hspImpl, hli⟩ := exists_linearIndependent' F (mvPolynomialInProof_91 F q D ∘ e)
  have htop : Submodule.span F (Set.range ((mvPolynomialInProof_91 F q D ∘ e) ∘ a)) = ⊤ :=
    hspImpl.trans (submoduleEqTop_39 e hspanImpl)
  let σ := (Pi.basisFun F (univImage q D)).indexEquiv (Basis.mk hli htop.ge)
  refine ⟨a ∘ σ, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun μ ν : univImage q D => (e ((a ∘ σ) μ)).coeff ν).row :=
    hli.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

end Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData
