module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero)

private theorem existsDerivation_16 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E Ω]
    (D : Derivation ℚ Ω Ω) : ∃ D' : Derivation S.E Ω Ω, ∀ x, D' x = D x := by
  have hE : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun c x => ?_
            map_one_eq_zero' := D.map_one_eq_zero
            leibniz' := D.leibniz }, fun _ => rfl⟩
  have hc : D (algebraMap S.E Ω c) = 0 :=
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 D (hE.isAlgebraic c).algebraMap
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero,
    smul_eq_mul]

private theorem existsDerivation_18 {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (D : Derivation F Ω Ω) : ∃ D' : Derivation ℚ Ω Ω, ∀ x, D' x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => map_rat_smul D c x
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem CharZeroPointLamGData.derivationEqAlgebraMap {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.CharZeroPointLamGData g θ P o ξ C) :
    ∃ t : Fin Γ.p → Fin Γ.a → C, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)) := by
  classical
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t with hy
  have hbasis : IsTranscendenceBasis ℚ y := Γ.basis
  obtain ⟨e, he⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (E := ℚ) (C := Ω) (K := Ω) hbasis
  have hexpImpl : ∀ (D : Derivation ℚ Ω Ω) x, D x = ∑ k, D (y k) * e k x := by
    intro D x
    have h0 : (D - ∑ k, D (y k) • e k) x = 0 := by
      refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 _ ?_ (hbasis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j, rfl⟩
      simp [he, -Fintype.sum_sum_type]
    simpa [sub_eq_zero, -Fintype.sum_sum_type] using h0
  have hcomm : ∀ k l x, e k (e l x) = e l (e k x) := by
    intro k l x
    rw [← sub_eq_zero, ← Derivation.commutator_apply, hexpImpl]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.commutator_apply, he, he]
    split_ifs <;> simp
  choose cardInProof_2 heE using fun k => existsDerivation_16 S (e k)
  have hElimGtIdentity : ∀ (D : Derivation S.E Ω Ω) b, S.homogeneousRestrictScalars D P b = S.ω.value b o ξ (D.restrictScalars S.k) :=
    fun D b => S.G.evalIdentity_11 S.homogeneous b (D.restrictScalars S.k) Γ.hasImpl Γ.mvPolynomialInProof_35
  have hAevalIdentity_115 : ∀ (D : Derivation S.E Ω Ω) b, S.homogeneousRestrictScalars D P b = ∑ l, aeval ξ (S.ω.c b o l) * D (ξ l) :=
    fun D b => hElimGtIdentity D b
  have hlinImpl : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b =
      ∑ k, D (y k) * ∑ b, Γ.lam i b • S.homogeneousRestrictScalars (cardInProof_2 k) P b := by
    intro D i
    obtain ⟨D₀, hFactorialIdentity⟩ := existsDerivation_18 D
    have aevalInProof_89 : ∀ l, D (ξ l) = ∑ k, D (y k) * cardInProof_2 k (ξ l) := fun l => by
      rw [← hFactorialIdentity, hexpImpl]
      simp only [hFactorialIdentity, heE]
    simp only [hAevalIdentity_115, Algebra.smul_def, aevalInProof_89, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  set τ : Fin Γ.p → Fin Γ.a → Ω := fun i j => ∑ b, Γ.lam i b • S.homogeneousRestrictScalars (cardInProof_2 (Sum.inl j)) P b with hτ
  have hCardIdentity_111 : ∀ (s : Γ.T) j, cardInProof_2 (Sum.inr s) (algebraMap C Ω (Γ.u j)) = 0 := by
    intro s j
    rw [heE]
    simpa [hy] using he (Sum.inr s) (Sum.inl j)
  have hzeroImpl : ∀ s i, ∑ b, Γ.lam i b • S.homogeneousRestrictScalars (cardInProof_2 (Sum.inr s)) P b = 0 :=
    fun s => (Γ.kernel _).1 (hCardIdentity_111 s)
  have hform : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b = ∑ j, τ i j * D (algebraMap C Ω (Γ.u j)) := by
    intro D i
    rw [hlinImpl, Fintype.sum_sum_type]
    simp only [hzeroImpl, mul_zero, Finset.sum_const_zero, add_zero, hy, Sum.elim_inl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hclosed : ∀ s i j, e (Sum.inr s) (τ i j) = 0 := by
    intro s i j
    have hc : ∀ b, cardInProof_2 (Sum.inr s) (S.homogeneousRestrictScalars (cardInProof_2 (Sum.inl j)) P b) =
        cardInProof_2 (Sum.inl j) (S.homogeneousRestrictScalars (cardInProof_2 (Sum.inr s)) P b) := by
      intro b
      have h : cardInProof_2 (Sum.inr s) (S.ω.value b o ξ (cardInProof_2 (Sum.inl j))) -
          cardInProof_2 (Sum.inl j) (S.ω.value b o ξ (cardInProof_2 (Sum.inr s))) =
          S.ω.value b o ξ (fun x => cardInProof_2 (Sum.inr s) (cardInProof_2 (Sum.inl j) x) - cardInProof_2 (Sum.inl j) (cardInProof_2 (Sum.inr s) x)) :=
        S.closed Ω o ξ Γ.mvPolynomialInProof_35 b ((cardInProof_2 (Sum.inr s)).restrictScalars S.k) ((cardInProof_2 (Sum.inl j)).restrictScalars S.k)
      rw [hElimGtIdentity, hElimGtIdentity, ← sub_eq_zero]
      refine h.trans (Finset.sum_eq_zero fun l _ => ?_)
      simp only [heE, hcomm, sub_self, mul_zero]
    rw [← heE, hτ, map_sum]
    calc ∑ b, cardInProof_2 (Sum.inr s) (Γ.lam i b • S.homogeneousRestrictScalars (cardInProof_2 (Sum.inl j)) P b)
        = ∑ b, cardInProof_2 (Sum.inl j) (Γ.lam i b • S.homogeneousRestrictScalars (cardInProof_2 (Sum.inr s)) P b) :=
          Finset.sum_congr rfl fun b _ => by rw [Derivation.map_smul, Derivation.map_smul, hc]
      _ = cardInProof_2 (Sum.inl j) (∑ b, Γ.lam i b • S.homogeneousRestrictScalars (cardInProof_2 (Sum.inr s)) P b) := (map_sum _ _ _).symm
      _ = 0 := by rw [hzeroImpl, map_zero]
  have halg : ∀ i j, IsAlgebraic (gen fun j => algebraMap C Ω (Γ.u j)) (τ i j) := by
    intro i j
    have : CharZero (gen fun j => algebraMap C Ω (Γ.u j)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (gen fun j => algebraMap C Ω (Γ.u j))).injective
    refine FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (fun D => ?_)
    obtain ⟨D₀, hFactorialIdentity⟩ := existsDerivation_18 D
    have hU : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
      rw [hFactorialIdentity]
      exact D.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    rw [← hFactorialIdentity, hexpImpl, Fintype.sum_sum_type]
    simp [hy, hU, hclosed]
  choose t ht using fun i j => RingHom.mem_range.1 ((Γ.closure (τ i j)).2 (halg i j))
  refine ⟨t, fun D i => ?_⟩
  rw [hform]
  simp only [ht]

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
