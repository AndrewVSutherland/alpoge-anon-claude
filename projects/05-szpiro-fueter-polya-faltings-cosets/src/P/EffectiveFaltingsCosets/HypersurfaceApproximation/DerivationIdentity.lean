module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.AlgebraMapIff
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.baseChangeEqAlgebraMap
open MvPolynomial

variable (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

theorem aevalIdentity_170 {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hinImpl : S.ω.AevalCondition o ξ)
    (hP : P.SrcCompatAevalIffTgtData ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) :
    S.homogeneousRestrictScalars D P a = ∑ l, aeval ξ (S.ω.c a o l) * D (ξ l) := by
  change S.G.natDegreeIdentity S.homogeneous a (D.restrictScalars S.k) P = _
  rw [LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ hP hinImpl]
  simp only [LogForms.value, Derivation.coe_restrictScalars]

theorem derivationIdentity {g : ℕ} {θ : S.k} {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.CharZeroPointLamGData g θ P o ξ C) :
    ∃ (n : ℕ) (D : Fin n → Derivation S.E Ω Ω) (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g),
      (∀ i j, e i (σ j) = if i = j then 1 else 0) ∧
      (∀ i a, algebraMap S.E Ω (e i a) ∈
        IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => algebraMap S.E Ω (Γ.lam x.1 x.2))) ∧
      (∀ i, S.homogeneousRestrictScalars (D i) P = fun a => algebraMap S.E Ω (e i a)) ∧
      (∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0) ∧
      ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
        D' = ∑ s, S.homogeneousRestrictScalars D' P (σ s) • D s := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let F₀ : IntermediateField ℚ S.E :=
    IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => Γ.lam x.1 x.2)
  let A : Fin Γ.p → Fin S.ω.g → F₀ := fun i b => ⟨Γ.lam i b, IntermediateField.subset_adjoin _ _ ⟨(i, b), rfl⟩⟩
  obtain ⟨m, e₀, σ, hδ, hkerImpl⟩ := algebraMapIff_27 A
  let e : Fin m → Fin S.ω.g → S.E := fun s a => (e₀ s a : S.E)
  have hEvalIdentity_3 : ∀ i j, e i (σ j) = if i = j then 1 else 0 := fun i j => by
    simp only [e, hδ i j]
    split_ifs <;> rfl
  have hlam : ∀ s i, ∑ b, Γ.lam i b * e s b = 0 := by
    intro s i
    have hrep : ∀ b, e s b = ∑ s', e s (σ s') * algebraMap F₀ S.E (e₀ s' b) := fun b => by
      rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [hEvalIdentity_3, if_neg fun h => hs' h.symm, zero_mul])
        (by simp), hEvalIdentity_3, if_pos rfl, one_mul]
      rfl
    exact (hkerImpl S.E (e s)).2 hrep i
  choose D hD using fun s => (Γ.constant (e s)).1 (hlam s)
  have hValuationEqOne : ∀ s j, D s (algebraMap C Ω (Γ.u j)) = 0 := fun s => (Γ.kernel (D s)).2 fun i => by
    rw [hD s]
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, hlam s i, map_zero]
  have hmem : ∀ s a, algebraMap S.E Ω (e s a) ∈
      IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => algebraMap S.E Ω (Γ.lam x.1 x.2)) := by
    intro s a
    let φ := IsScalarTower.toAlgHom ℚ S.E Ω
    have h : φ (e s a) ∈ F₀.map φ := (IntermediateField.mem_map F₀).2 ⟨_, (e₀ s a).2, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  refine ⟨m, D, e, σ, hEvalIdentity_3, hmem, hD, hValuationEqOne, fun D' hD' => ?_⟩
  have hk := (Γ.kernel D').1 hD'
  letI : Algebra F₀ Ω := ((algebraMap S.E Ω).comp (algebraMap F₀ S.E)).toAlgebra
  have hvImpl := (hkerImpl Ω (S.homogeneousRestrictScalars D' P)).1 fun i => by
    have h := hk i
    simp only [Algebra.smul_def] at h
    exact h
  have hsum : ∀ (f : Fin m → Derivation S.E Ω Ω) (t : Ω), (∑ i, f i) t = ∑ i, f i t := fun f t => by
    change ((∑ i, f i : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  set v : Fin S.ω.g → Ω := S.homogeneousRestrictScalars D' P with hvdef
  let D'' : Derivation S.E Ω Ω := D' - ∑ s, v (σ s) • D s
  have hD'' : ∀ x, D'' x = D' x - ∑ s, v (σ s) * D s x := fun x => by
    simp only [D'', Derivation.sub_apply, hsum, Derivation.smul_apply, smul_eq_mul]
  have h0 : ∀ a, S.ω.value a o ξ (D''.restrictScalars S.k) = 0 := by
    intro a
    simp only [LogForms.value, Derivation.coe_restrictScalars, hD'', mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ s, ∑ l, aeval ξ (S.ω.c a o l) * (v (σ s) * D s (ξ l)) = v (σ s) * algebraMap S.E Ω (e s a) :=
      fun s => by
        rw [← congrFun (hD s) a, aevalIdentity_170 S Γ.mvPolynomialInProof_35 Γ.hasImpl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h1]
    rw [← aevalIdentity_170 S Γ.mvPolynomialInProof_35 Γ.hasImpl, sub_eq_zero]
    exact hvImpl a
  have hValueNeZero_17 := S.spanning Ω o ξ Γ.mvPolynomialInProof_35 (D''.restrictScalars S.k) h0
  have hu0 : ∀ j, D'' (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
    rw [hD'', hD' j, Finset.sum_eq_zero fun s _ => by rw [hValuationEqOne s j, mul_zero], sub_zero]
  have hzeroImpl : D'' = 0 := by
    ext x
    rw [Derivation.zero_apply]
    refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D''.restrictScalars ℚ)
      (S := Set.range (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)) ?_
      (Γ.basis.isAlgebraic_field.isAlgebraic x)
    rintro _ ⟨j | t, rfl⟩
    · exact hu0 j
    · exact hValueNeZero_17 t
  exact sub_eq_zero.1 hzeroImpl

end Corollaries.LogCotangent.baseChangeEqAlgebraMap
