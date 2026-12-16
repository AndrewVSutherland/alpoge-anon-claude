module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.ModelProximityRelations.Proved

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.WittVectorMethod.BlowupSubstitution (GenFrRootJacData)

namespace LiftPrimeCondition_2

theorem qEqNatDegree {σ : Type} (W : Polynomial (MvPolynomial σ ℤ)) (hW : W.Monic) (D : ℕ)
    (hD : ∀ k, (W.coeff k).totalDegree ≤ D) : ∀ (n E : ℕ) (q : Polynomial (MvPolynomial σ ℤ)), q.natDegree ≤ n →
      (∀ k, (q.coeff k).totalDegree ≤ E) → ∃ t r : Polynomial (MvPolynomial σ ℤ), q = W * t + r ∧
        r.natDegree ≤ W.natDegree ∧ ∀ k, (r.coeff k).totalDegree ≤ E + D * n := by
  intro n
  induction n with
  | zero =>
    intro E q hq hE
    exact ⟨0, q, by ring, by omega, fun k => by simpa using hE k⟩
  | succ n ih =>
    intro E q hq hE
    by_cases hm : n + 1 ≤ W.natDegree
    · exact ⟨0, q, by ring, by omega, fun k => (hE k).trans (Nat.le_add_right _ _)⟩
    set j := n + 1 - W.natDegree
    set q' := q - Polynomial.C (q.coeff (n + 1)) * (Polynomial.X ^ j * W) with hq'
    have hc : ∀ k, q'.coeff k = q.coeff k - q.coeff (n + 1) * (if j ≤ k then W.coeff (k - j) else 0) := by
      intro k
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have hdegImpl : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc N]
      simp only [show j ≤ N by omega, ↓reduceIte]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < N - j)]
        ring
      · have hN' : N = n + 1 := by omega
        subst hN'
        rw [show n + 1 - j = W.natDegree by omega, hW.coeff_natDegree]
        ring
    have hEImpl : ∀ k, (q'.coeff k).totalDegree ≤ E + D := by
      intro k
      rw [hc k]
      refine (totalDegree_sub _ _).trans (max_le ((hE k).trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hE _) ?_)
      split_ifs
      · exact hD _
      · simp
    obtain ⟨t, r, hqr, hr, hrk⟩ := ih (E + D) q' hdegImpl hEImpl
    refine ⟨t + Polynomial.C (q.coeff (n + 1)) * Polynomial.X ^ j, r, ?_, hr, fun k => ?_⟩
    · linear_combination hqr - hq'
    · calc (r.coeff k).totalDegree ≤ E + D + D * n := hrk k
        _ = E + D * (n + 1) := by ring

def degreeBoundImpl (g : ℕ) : ℕ := g + g * (2 * g) + 1

section Frame
open MvPolynomialSubfieldCarrier
variable {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)
  (𝓜 : ModelInProof γ s Φ B) {g : ℕ} (hg : CardBoundedDegreeCondition g 𝓜) {I : Ideal (MvPolynomial γ ℤ)} (infinitePlaceInProof_45 : AevalConditionIsUnitCondition 𝓜 I)
  (hc : AevalCondition_2 I c)
include hg infinitePlaceInProof_45 hc

theorem mvPolynomialEqAeval_3 (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ degreeBoundImpl g) ∧
      aeval (fun i => MvPolynomialSubfieldCarrier.gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * MvPolynomialSubfieldCarrier.gen c 𝓜 x * aevalIdentity_4 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => MvPolynomialSubfieldCarrier.gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * aevalIdentity_4 c 𝓜 ^ (b : ℕ) := by
  obtain ⟨-, -, ⟨hWEqPolynomial, hWcImpl⟩, hOneIdentity_13, -⟩ := hg
  have hq : (𝓜.el x * Polynomial.X ^ (a : ℕ)).natDegree ≤ 2 * g := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (hOneIdentity_13 x).1
    have h2 : (Polynomial.X ^ (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)).natDegree ≤ g :=
      (Polynomial.natDegree_X_pow_le _).trans (by omega)
    omega
  have hE : ∀ k, ((𝓜.el x * Polynomial.X ^ (a : ℕ)).coeff k).totalDegree ≤ g := by
    intro k
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((hOneIdentity_13 x).2 _).1
    · simp
  obtain ⟨t, r, hqr, hr, hrk⟩ := qEqNatDegree 𝓜.W 𝓜.monic.1 g (fun k => (hWcImpl k).1) (2 * g) g _ hq hE
  refine ⟨fun b => mvPolynomialInProof_607 c (r.coeff b), fun b => (mvPolynomialLeTotalDegree_12 c _).trans ?_, ?_⟩
  · exact (hrk b).trans (by unfold degreeBoundImpl; omega)
  · simp only [den, aevalIdentity_369 c 𝓜 infinitePlaceInProof_45 hc]
    have h1 : (𝓜.el x).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) * aevalIdentity_4 c 𝓜 ^ (a : ℕ) =
        (𝓜.el x * Polynomial.X ^ (a : ℕ)).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [genEqEval, h1, hqr, Polynomial.eval₂_add, Polynomial.eval₂_mul, evalEqZero_85, zero_mul, zero_add,
      Polynomial.eval₂_eq_sum_range' (subInProof_8 c 𝓜) (Nat.lt_succ_of_le hr), Finset.sum_range]

def natDegreeInProof_7 : GenFrRootJacData Λ (OverSpecOpensData c 𝓜) s (degreeBoundImpl g) 𝓜.W.natDegree Φ B :=
  { MvPolynomialSubfieldCarrier.natDegreeInProof_7 c 𝓜 infinitePlaceInProof_45 hc with
    deg := fun β => by
      have h1 := mvPolynomialLeTotalDegree_12 c (𝓜.P β)
      have h2 := hg.2.2.2.2 β
      have h3 := h2.1
      show (mvPolynomialInProof_607 c (𝓜.P β)).totalDegree < degreeBoundImpl g
      unfold degreeBoundImpl
      omega
    hIsUnitLeG := by
      refine ⟨(MvPolynomialSubfieldCarrier.natDegreeInProof_7 c 𝓜 infinitePlaceInProof_45 hc).hIsUnitLeG.1, ?_⟩
      have h1 := mvPolynomialLeTotalDegree_12 c 𝓜.dl
      have h2 := hg.2.1.1
      show (mvPolynomialInProof_607 c 𝓜.dl).totalDegree ≤ degreeBoundImpl g
      unfold degreeBoundImpl
      omega
    table := mvPolynomialEqAeval_3 c 𝓜 hg infinitePlaceInProof_45 hc }

theorem natDegreeInProof_5 : RootGenCondition 𝓜 c (natDegreeInProof_7 c 𝓜 hg infinitePlaceInProof_45 hc) :=
  MvPolynomialSubfieldCarrier.natDegreeInProof_5 c 𝓜 infinitePlaceInProof_45 hc

end Frame

theorem degreeBoundBound {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : degreeBoundImpl g + g ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold degreeBoundImpl
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; norm_num
  · have h3 : (g + 2) ^ 3 = (g + 2) * (g + 2) * (g + 2) := by ring
    calc g + g * (2 * g) + 1 + g ≤ (g + 2) ^ 3 := by rw [h3]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  have hidImpl : id ≤ G := fun x =>
    ((by omega : x ≤ x + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.1.2 x)
  rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hidImpl 98 (G b)

end LiftPrimeCondition_2

open LiftPrimeCondition_2 in
theorem hGGArithmetic : LiftPrimeCondition_2 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 g hg
  refine ⟨degreeBoundImpl g, 𝓜.W.natDegree, ?_, fun I infinitePlaceInProof_45 Λ _ c hc => ?_⟩
  · have h1 := degreeBoundBound hG.1 g
    have h2 := leAddRightLeSelfPowLe hG g
    have h3 := hg.2.2.1.1
    omega
  · exact ⟨MvPolynomialSubfieldCarrier.OverSpecOpensData c 𝓜, inferInstance, inferInstance, natDegreeInProof_7 c 𝓜 hg infinitePlaceInProof_45 hc, natDegreeInProof_5 c 𝓜 hg infinitePlaceInProof_45 hc⟩

end Arithmetic.V.EffectiveForm.ModelProximityRelations
