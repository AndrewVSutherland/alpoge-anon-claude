import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace SubgroupOfCondition_2

variable {K : Ground} {A : AbelianVariety K}

theorem lamNeZero {m : ℕ} (c : A.Charts m) : m ≠ 0 := by
  rintro rfl
  let x : Spec (.of Algebraic) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (1 : A.Point (algebraMap K Algebraic)).left.base x ∈ (⊤ : A.X.left.Opens) := trivial
  rw [← c.cover] at h
  obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact j.elim0

theorem mvPolynomialIffEtaleCoordinates (aevalAevalInProof : GroundAbelianVarietyCondition) (presentation : DependentEqnMvPolynomialDependent) {r : ℕ} (c : A.Charts (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : LogForms ρ) (G : ω.GroupLaw)
      (f : Additive (A.Point (algebraMap K Algebraic)) ≃+ G.Point Algebraic), Homogeneous ρ ∧ ω.ValuationIdentityElimCondition ∧
      ω.Closed ∧ (∀ b, ω.Λ b = ∅) ∧ ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x := by
  obtain ⟨n, ρ, T, e, hρ, chartImpl, he⟩ := aevalAevalInProof K A r c
  obtain ⟨ω, G, span, closed, hΛ, hG⟩ := presentation K r (Fin n) ρ hρ T chartImpl
  obtain ⟨e', heImpl⟩ := hG Algebraic
  exact ⟨n, ρ, ω, G, e.trans e', hρ, span, closed, hΛ, fun P x => (heImpl _ x).trans (he P x)⟩

variable {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : LogForms ρ} {G : ω.GroupLaw}

theorem subringIffEval {c : A.Charts (r + 1)} {f : Additive (A.Point (algebraMap K Algebraic)) ≃+ G.Point Algebraic}
    (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x) {X : Set A.X.left} {n' : ℕ}
    {σ : Fin n' → MvPolynomial (Fin (r + 1)) K}
    (hσ : ∀ P y, c.EtaleCoordinates_2 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0))
    (P : A.Point (algebraMap K Algebraic)) : (f (.ofMul P)).subringInProof_3 σ ↔ Set.range P.left ⊆ X :=
  (hσ P _ ((hf P _).1 ⟨(f (.ofMul P)).1.rep_nonzero, (f (.ofMul P)).1.mk_rep⟩)).symm

theorem valueEqZero_145 (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.heightOneSpectrumValuation_2 z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro h
  obtain ⟨o, ho⟩ := Finite.exists_max fun j => v.valuation F (z j)
  obtain ⟨j, hj⟩ := h o (hΛ o)
  exact absurd (ho j) (not_le.2 hj)

def preimageImpl {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N) : Subgroup M :=
  Subgroup.toAddSubgroup.symm (H.comap f.toAddMonoidHom)

theorem mem_preimageImpl {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N)
    (b : M) : b ∈ preimageImpl f H ↔ f (.ofMul b) ∈ H :=
  Iff.rfl

end SubgroupOfCondition_2

open SubgroupOfCondition_2 in
theorem cutPresentation : SubgroupOfCondition_2 := by
  intro aevalAevalInProof cut presentation effectiveFaltingsIffRoot K _ A m c X hX
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (lamNeZero c)
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  obtain ⟨A₀, B₀, h⟩ := effectiveFaltingsIffRoot K r (Fin n) (Fin n') ρ hρ ω G span closed σ hEqInvOfMulEqOneLeftIdentity
  refine ⟨B₀, fun F _ hKLeF P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic z (f (.ofMul P)) ((hf P _).2 hz) ((subringIffEval hf hσ P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimageImpl f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimageImpl, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← subringIffEval hf hσ, ofMul_mul, map_add]
      exact hb _ ((mem_preimageImpl f H b).1 hb')
  · exact .inr (by simpa [valueEqZero_145 hΛ] using hz')

end AbelianSetting
