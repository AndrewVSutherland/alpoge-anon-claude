module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm EffectiveFormImpl.CoeTsubVarsCTheory

section OneVariable

private lemma polynomialEqAeval_31 {A : Type} [CommRing A] [Algebra ℤ A] (a : A)
    (Q : MvPolynomial Unit ℤ) :
    Polynomial.aeval a (uniqueAlgEquiv ℤ Unit Q) = aeval (fun _ => a) Q := by
  rw [Polynomial.aeval_def, MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv]

private lemma polynomialEqUniqueAlgEquiv (Q : MvPolynomial Unit ℤ) :
    Polynomial.derivative (uniqueAlgEquiv ℤ Unit Q) = uniqueAlgEquiv ℤ Unit (pderiv () Q) := by
  have hX : uniqueAlgEquiv ℤ Unit (X ()) = Polynomial.X := by simp
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p u hp =>
    cases u
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Polynomial.derivative_X, pderiv_mul,
      pderiv_X_self, map_add, map_mul, map_mul, hX, map_one]

end OneVariable

theorem mvPolynomialEqPolynomial_9 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {carrierInProof_17 : Type} [Fintype carrierInProof_17] {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {ω : MvPolynomialHomogeneousIsData_2 ρ}
    (hD : IntermediateFieldAdjoinCondition_2 g θ ρ ω) (F : Type) [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzo : z o = 1) :
    ∃ (ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ) (P : Polynomial ℤ),
      Arithmetic.V.EffectiveForm.AevalPderivCondition ((Finset.univ.erase o).map ⟨some, Option.some_injective _⟩) ρ₀
        (fun i => i.elim (algebraMap k F θ) z) ∧
      (∀ i, Arithmetic.V.EffectiveForm.Bounded (EffectiveFormImpl.arithmeticAbelianHeights_6 g) (ρ₀ i)) ∧ ρ₀ (some o) = X (some o) - 1 ∧
      ρ₀ none = Polynomial.aeval (X none) P ∧
      (P.map (Int.castRingHom k)).derivative.eval θ ≠ 0 := by
  obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hD.pNeNatDegree_4
  obtain ⟨H, ⟨⟩, boundedDegree_138, h0, h1⟩ :=
    arithmeticEffectiveForm_60.totalDegreeEqAeval_5 hμ0 hHbasis_15 (g' := EffectiveFormImpl.arithmeticAbelianHeights_6 g) (by unfold EffectiveFormImpl.arithmeticAbelianHeights_6; nlinarith)
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z
  set T : Finset (Option (Fin (r + 1))) := (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩
    with hT
  let ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun i => i.elim (rename (fun _ : Unit => none) H) fun l => if l = o then X (some o) - 1 else 0
  have hSubIdentity_8 : ρ₀ (some o) = X (some o) - 1 := by simp [ρ₀]
  have hLeTransIdentity_4 : ρ₀ none = rename (fun _ : Unit => none) H := rfl
  have hLogBound_39 : none ∉ T := by simp [hT]
  have hsTImpl : ∀ l, some l ∈ T ↔ l ≠ o := fun l => by simp [hT]
  have hAevalIdentity_30 : ∀ Q : MvPolynomial Unit ℤ, aeval x (rename (fun _ : Unit => none) Q) =
      algebraMap k F (aeval (fun _ : Unit => θ) Q) := fun Q => by
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  refine ⟨ρ₀, uniqueAlgEquiv ℤ Unit H, ⟨fun i hi => ?_, fun v hvImpl hkerImpl => ?_⟩, fun i => ?_, hSubIdentity_8,
    ?_, ?_⟩
  · rcases i with _ | l
    · rw [hLeTransIdentity_4, hAevalIdentity_30, h0, map_zero]
    · change aeval x (if l = o then X (some o) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change z o - 1 = 0
        rw [hzo, sub_self]
      · exact map_zero _
  · have key : ∀ i ∉ T, aevalPderiv x v (ρ₀ i) = 0 := hkerImpl
    have hvo : v (some o) = 0 := by
      have h := key (some o) fun h => (hsTImpl o).mp h rfl
      rwa [hSubIdentity_8, aevalPderivIdentity_2, aevalPderivIdentity, aevalPderivEqZero, sub_zero] at h
    have submoduleZMod_125 : v none = 0 := by
      have h := key none hLogBound_39
      rw [hLeTransIdentity_4, aevalPderivEqAeval, hAevalIdentity_30] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr h1)
    funext i
    rcases i with _ | l
    · exact submoduleZMod_125
    · by_cases hl : l = o
      · rw [hl]
        exact hvo
      · exact hvImpl _ ((hsTImpl l).mpr hl)
  · have hg2 : 2 ≤ EffectiveFormImpl.arithmeticAbelianHeights_6 g :=
      (by omega : 2 ≤ g + 2).trans (Nat.le_self_pow two_ne_zero _)
    rcases i with _ | l
    · rw [hLeTransIdentity_4]
      exact boundedDegree_138.rename _
    · change Arithmetic.V.EffectiveForm.Bounded (EffectiveFormImpl.arithmeticAbelianHeights_6 g) (if l = o then X (some o) - 1 else 0)
      split_ifs
      · exact ((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial_2 1)).mono hg2
      · exact boundedDegreeMvPolynomial_3 _
  · rw [hLeTransIdentity_4, polynomialEqAeval_31, rename_eq_aeval]
    rfl
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      polynomialEqUniqueAlgEquiv, polynomialEqAeval_31]
    exact h1

end Corollaries.GeneratedCotangent
