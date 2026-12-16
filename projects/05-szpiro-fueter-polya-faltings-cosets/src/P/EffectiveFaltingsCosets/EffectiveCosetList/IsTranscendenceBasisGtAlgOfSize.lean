module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

namespace MemSpanSingletonSpanSingletonEqTheory

theorem isAlgebraicIntermediateField {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : AlgOfSize g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, hH0, -, hH⟩ := hx
  have h : IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
    refine not_not.mp fun h => hH0 ?_
    have hind := (hy.option_iff_transcendental x).mpr h
    refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
    rw [aeval_map_algebraMap, map_zero, map_zero]
    exact hH
  exact h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin E _)

theorem mapNsmulSmulApplyEq (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (D : Derivation S.E Ω Ω) (P : S.G.Point Ω) (n : ℕ) : S.homogeneousRestrictScalars D (n • P) = n • S.homogeneousRestrictScalars D P := by
  funext a
  simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_nsmul, Pi.smul_apply]

theorem dEqZero (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (ho : S.ω.AevalCondition o ξ) (hP : P.SrcCompatAevalIffTgtData ξ)
    (hb : IsTranscendenceBasis S.E fun t : T => ξ t) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)}
    {finiteIndexInProof : Fin (S.r + 1) → Ω} (ho' : S.ω.AevalCondition o' finiteIndexInProof) (hP' : (R • P).SrcCompatAevalIffTgtData finiteIndexInProof) (D : Derivation S.E Ω Ω)
    (hD : ∀ l, D (finiteIndexInProof l) = 0) : D = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hvImpl : ∀ a, S.homogeneousRestrictScalars D (R • P) a = 0 := fun a => by
    rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, S.G.evalIdentity_11 S.homogeneous a _ hP' ho']
    simp [LogForms.value, hD]
  have hv' : ∀ a, S.ω.value a o ξ (D.restrictScalars S.k) = 0 := fun a => by
    have h := hvImpl a
    rw [mapNsmulSmulApplyEq, Pi.smul_apply, nsmul_eq_mul, UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, S.G.evalIdentity_11 S.homogeneous a _ hP ho] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hR)
  have hξ := S.spanning Ω o ξ ho (D.restrictScalars S.k) hv'
  ext f
  rw [Derivation.zero_apply]
  exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range fun t : T => ξ t)
    (by rintro _ ⟨t, rfl⟩; exact hξ t) (hb.isAlgebraic_field.isAlgebraic f)

end MemSpanSingletonSpanSingletonEqTheory

open MemSpanSingletonSpanSingletonEqTheory in
theorem isTranscendenceBasisGtAlgOfSize {G : ℕ → ℕ} (hT : BallEtaleSizedIteratesData G) (submoduleFrame_2 : PointCardCondition G) (hG : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero)
    {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AlgebraicIndependentAlgOfSize_2 g P o ξ T) (hb : IsTranscendenceBasis S.E fun t : T => ξ t)
    {R : ℕ} (hR : R ≠ 0) (hRLeG : R ≤ g) :
    ∃ (o' : Fin (S.r + 1)) (finiteIndexInProof : Fin (S.r + 1) → Ω) (T' : Finset (Fin (S.r + 1))),
      S.AlgebraicIndependentAlgOfSize_2 (G (G g)) (R • P) o' finiteIndexInProof T' ∧ IsTranscendenceBasis S.E (fun t : T' => finiteIndexInProof t) ∧
        ∀ l, AlgOfSize (G g) (fun t : T => ξ t) (finiteIndexInProof l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hcard : Fintype.card T ≤ g := by
    have h := Finset.card_le_univ T
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    omega
  have hFInProof : g ≤ G g := ((Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)).trans' (by omega)).trans (hG.2 g)
  obtain ⟨o', finiteIndexInProof, ho', hP', hs⟩ := submoduleFrame_2 S g θ hS Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (R : ℤ)) (by simpa using hcard) hP.2.2.1 fun _ => ⟨hP.2.1, by simpa using hRLeG, hP.2.2.2⟩
  have hP'' : (R • P).SrcCompatAevalIffTgtData finiteIndexInProof := by simpa using hP'
  obtain ⟨T', hHP_13, hHP_18⟩ := S.algebraicIndependentGtAlgOfSize hT.1.2.2.1 hG
    ((S.algebraicIndependentIff _).1 hP.2.2.1) (hcard.trans hFInProof) finiteIndexInProof (hr.trans hFInProof) hs
  have hind : AlgebraicIndependent S.E (fun t : T' => finiteIndexInProof t) := (S.algebraicIndependentIff _).2 hHP_13
  refine ⟨o', finiteIndexInProof, T', ⟨ho', hP'', hind, hHP_18⟩, ?_, hs⟩
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun c => ?_⟩
  by_contra hc
  obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (K := Ω) ((hind.option_iff_transcendental c).2 hc)
    fun j => j.elim (1 : Ω) fun _ => 0
  have hkill : ∀ l, D (finiteIndexInProof l) = 0 := fun l =>
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range fun t : T' => finiteIndexInProof t)
      (by rintro _ ⟨t, rfl⟩; simpa using hD (some t)) (isAlgebraicIntermediateField hind (hHP_18 l))
  have h1 := hD none
  rw [dEqZero S hP.1 hP.2.1 hb hR ho' hP'' D hkill] at h1
  simp at h1

end Corollaries.LogCotangent.GCondition_2
