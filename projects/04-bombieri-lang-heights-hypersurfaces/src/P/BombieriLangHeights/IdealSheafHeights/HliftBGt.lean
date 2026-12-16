module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.IdealSheafHeights.IsIntegral
public import P.BombieriLangHeights.IdealSheafHeights.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.ExplicitHeights
open Arithmetic.CharZeroIntermediateFieldCondition_4.AlgebraicImpl

theorem hliftBGt : ArithmeticCondition_78 := by
  intro valuationWithZero_4 G G' hlift bGt hcardToFinset coeToRingHomInProof E O g γ ι _ c ξ R hO hc hR
  have hG := hlift.1
  have up : ∀ {i : ℕ} {z : E.K}, i ≤ 99 → AlgOfSize (G^[i] g) E.y z → AlgOfSize (G' g) E.y z :=
    fun hi hz => algOfSize (hlift.le le_rfl hi) hz
  have coef : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {i : ℕ} {a : E.K}, i ≤ 98 →
      a ∈ gen c → AlgOfSize (G^[i] g) E.y a → (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a) := by
    intro D hD i a hi ha heightLeFinrank
    have hinv : AlgOfSize (G^[i + 1] g) E.y a⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (bGt.1 E _ a a heightLeFinrank heightLeFinrank).2.2.2.1
    refine ⟨?_, (hR.2.2.2 D hD).2 a ha (up (by omega) heightLeFinrank)⟩
    rcases O.mem_or_inv_mem a with h | h
    · exact Or.inl (hR.2.2.1 a ha (up (by omega) heightLeFinrank) h)
    · exact Or.inr (hR.2.2.1 a⁻¹ (inv_mem ha) (up (by omega) hinv) h)
  have differentiableOnEqExp : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : E.K,
      IsAlgebraic (gen c) x → AlgOfSize g E.y x → IsIntegral R (D x / x) := by
    intro D hD x hxa heightLeFinrank
    by_cases hx : x = 0
    · rw [hx, div_zero]
      exact isIntegral_zero
    have hxi := hxa.isIntegral
    obtain ⟨hdegImpl, hPc⟩ := coeToRingHomInProof E g γ c x hc heightLeFinrank hxa
    set p := (minpoly (gen c) x).map (algebraMap (gen c) E.K) with optionEquivLeftInProof_9
    have hpx : p.eval x = 0 := by rw [optionEquivLeftInProof_9, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    have hpd : p.derivative.eval x = Polynomial.aeval x (minpoly (gen c) x).derivative := by
      rw [optionEquivLeftInProof_9, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact (minpoly.irreducible hxi).separable.aeval_derivative_ne_zero (minpoly.aeval _ x)
    have filterInProof_54 : x * p.derivative.eval x ≠ 0 := mul_ne_zero hx hd
    have hAlgOfSizeEqBy_36 : AlgOfSize (G^[3] g) E.y (x * p.derivative.eval x)⁻¹ := by
      have hle : p.natDegree ≤ G g := by rw [optionEquivLeftInProof_9, Polynomial.natDegree_map]; exact hdegImpl
      have h2 : G^[2] g = G (G g) := rfl
      have hbig : 2 * (G g + 2) ≤ G^[2] g := by
        have h4 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [h2]
        nlinarith [hG.2 (G g)]
      have hw : ∀ l, AlgOfSize (G^[2] g) E.y ((fun o : Option ℕ => o.elim x p.coeff) l) := by
        rintro (_ | n)
        · exact algOfSize (hG.bLePow 2 g) heightLeFinrank
        · refine algOfSize (hG.powLeSize (i := 1) (by norm_num) le_rfl) ?_
          show AlgOfSize (G^[1] g) E.y (((minpoly (gen c) x).map (algebraMap (gen c) E.K)).coeff n)
          rw [Polynomial.coeff_map]
          exact hPc n
      rw [Function.iterate_succ_apply']
      refine (bGt.2.1 E (G^[2] g) (Option ℕ)).1 _ _ hw
        ⟨1, mvPolynomialInProof_449 (p.natDegree + 1), ⟨by simp, ?_⟩, ?_, ?_, ?_⟩
      · rw [← C_1, C_apply, monomialEqNatAbs]
        exact Nat.one_le_two_pow
      · obtain ⟨h1, h3⟩ := mvPolynomialBound_19 (p.natDegree + 1)
        refine ⟨h1.trans (by omega), h3.trans ?_⟩
        calc (p.natDegree + 1) * (p.natDegree + 1) ≤ 2 ^ (p.natDegree + 1) * 2 ^ (p.natDegree + 1) :=
              Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le
          _ = 2 ^ (p.natDegree + 1 + (p.natDegree + 1)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ G^[2] g := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [aevalEqDerivative]
        exact filterInProof_54
      · rw [aevalEqDerivative, map_one, mul_inv_cancel₀ filterInProof_54]
    have hIsAlgebraicEqBy_15 : IsAlgebraic (gen c) (x * p.derivative.eval x)⁻¹ := by
      refine IsAlgebraic.inv ?_
      have hmem : x * p.derivative.eval x ∈ Algebra.adjoin (gen c) {x} := by
        rw [hpd]
        exact mul_mem (Algebra.subset_adjoin rfl) (Polynomial.aeval_mem_adjoin_singleton _ _)
      exact (IsIntegral.of_mem_of_fg _ hxi.fg_adjoin_singleton _ hmem).isAlgebraic
    obtain ⟨-, hQc⟩ := coeToRingHomInProof E (G^[3] g) γ c _
      ⟨hc.1.trans (hG.bLePow 3 g), hc.2.1.trans (hG.bLePow 3 g),
        fun l => algOfSize (hG.bLePow 3 g) (hc.2.2 l)⟩ hAlgOfSizeEqBy_36 hIsAlgebraicEqBy_15
    set q := (minpoly (gen c) (x * p.derivative.eval x)⁻¹).map (algebraMap (gen c) E.K) with circleMapInProof_6
    have evalDerivative_2 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by
      rw [circleMapInProof_6, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    refine isIntegralInProof_48 D valuationWithZero_4 hR.1 (hR.2.2.2 D hD).1 ((minpoly.monic hxi).map _)
      ((minpoly.monic hIsAlgebraicEqBy_15.isIntegral).map _) ?_ hx hpx hd evalDerivative_2
    rintro a (ha | ha)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 1) (by norm_num) (SetLike.coe_mem _) (hPc n)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 4) (by norm_num) (SetLike.coe_mem _) (hQc n)
  have hfin : {x | IsAlgebraic (gen c) x ∧ AlgOfSize g E.y x ∧ x ∈ O}.Finite :=
    (hcardToFinset E g hc.1).1.subset fun x hx => hx.2.1
  set T := hfin.toFinset
  have hT : ∀ x, x ∈ (T : Set E.K) ↔ IsAlgebraic (gen c) x ∧ AlgOfSize g E.y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ E.K := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set E.K) = Algebra.adjoin ℚ ((R : Set E.K) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set E.K), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs heightLeFinrank hSMemO => le_sup_right (a := R) (Algebra.subset_adjoin ((hT s).2 ⟨hs, heightLeFinrank, hSMemO⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs heightLeFinrank => isIntegralInProof_12 le_sup_left (differentiableOnEqExp D hD s hs heightLeFinrank)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun t ht => ((hT t).1 ht).2.2) :
      R ⊔ Algebra.adjoin ℚ (T : Set E.K) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact isIntegralInProof_12 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hra, hrs, -⟩ := (hT r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (isIntegralInProof_3 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (isIntegralInProof_12 le_sup_left (differentiableOnEqExp D hD r hra hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu hvImpl =>
      rw [map_add]
      exact hu.add hvImpl
    | mul u v hu' hv' hu hvImpl =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((isIntegralInProof_3 hu').mul hvImpl).add ((isIntegralInProof_3 hv').mul hu)

end Arithmetic.CharZeroIntermediateFieldCondition_4
