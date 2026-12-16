module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem algebraMapIdentity_19 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have hZImpl : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (hZImpl.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem algOfSizeIff {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH0 ?_, boundedDegree_138.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem aevalNeZero_6 {G G' : ℕ → ℕ} (hG : ValuationCondition G) (logMax_19 : CharZeroCardCondition_2 G G') (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (sizedInProof_31 : ∀ i, Sized g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.AevalCondition o x) (aevalInProof_84 : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.AevalCondition o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, AlgOfSize m (fun t : T => ξ t) (ξ l)) ∧
      MvPolynomialAevalCondition_3 S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hSizedIdentity : ∀ i, Sized g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have hrgImpl : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hD.2.1
  have hidImpl : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let matrixLog : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, instA, W, T, hgm, realInProof_59, hspec, hbasis, hsize, hAevalNeZero_3⟩ :=
    logMax_19 g₀ (Option (Fin (S.r + 1))) S.E matrixLog (by simp; omega)
  letI instk : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le hidImpl 49 (G m))
  have hvan : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded (G^[50] m) h → aeval matrixLog h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun hNeInProof => hAevalNeZero_3 h hh hNeInProof hx
  have hDerivativeIdentity_2 : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le hidImpl 50 m)
  have hAlgebraMapIdentity_22 : W none = algebraMap S.k Ω θ := by
    have hAevalEqCol : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := hvan (rename (fun _ => none) μ) ((arithmeticEffectiveForm_60.rename _).mono hDerivativeIdentity_2) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [hHbasis_15, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := algebraMapIdentity_19 (E := S.E) hμ0 hAevalEqCol
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have hWeq : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact hAlgebraMapIdentity_22.symm
    · rfl
  have hAevalIdentity_14 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, Sized g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval matrixLog q = 0 := by
      rw [GeneratedCotangent.aevalIdentity_48 θ q matrixLog rfl, hqp]
      exact hp
    have h := hvan q (hq.mono hDerivativeIdentity_2) hx0
    rwa [GeneratedCotangent.aevalIdentity_48 θ q W hAlgebraMapIdentity_22, hqp] at h
  have applyNonneg_2 : ξ o = 1 := by
    have h := hvan (X (some o) - 1) (((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial_2 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [hAlgebraMapIdentity_22, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hIsTranscendenceBasisEqBy_4 : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have hchart : S.ω.AevalCondition o ξ := ⟨hx.1, applyNonneg_2, fun i => hAevalIdentity_14 _ (hSizedIdentity i) (hx.2.2 i)⟩
  have aevalInProof_87 : ∀ i, aeval ξ (σ i) = 0 := fun i => hAevalIdentity_14 _ (sizedInProof_31 i) (aevalInProof_84 i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have heightLeFinrank : ∀ l, AlgOfSize m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact algOfSizeIff e (hsize (some l))
  have hspImpl : MvPolynomialAevalCondition_3 S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hMvPolynomialBoundedDegree_3 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval matrixLog h ≠ 0 := by
    intro h hb hNeInProof
    rw [hWeq] at hNeInProof
    exact hAevalNeZero_3 h hb hNeInProof
  exact ⟨m, Ω, instF, instC, instk, instA, instT, ξ, T₀, hgm, realInProof_59, hchart, aevalInProof_87, hIsTranscendenceBasisEqBy_4, heightLeFinrank, hspImpl, hMvPolynomialBoundedDegree_3⟩

end Corollaries.LogCotangent.GPointConditionCondition_2
