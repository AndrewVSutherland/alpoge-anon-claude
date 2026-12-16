module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairLiftTheory
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm MvPolynomial

variable {K : Type} [Field K] [CharZero K]

def derivationInProof_21 (L : IntermediateField ℚ K) (D : Derivation ℚ K K) (hD : ∀ l : L, D l = 0) :
    Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' l a := by
    simp only [Algebra.smul_def, RingHom.id_apply, IntermediateField.algebraMap_apply,
      D.leibniz, hD l, Algebra.algebraMap_self, mul_zero, add_zero]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem valueEqZero_105 (L : IntermediateField ℚ K) (D : Derivation ℚ K K)
    (hD : ∀ l : L, D l = 0) {a : K} (ha : IsAlgebraic L a) : D a = 0 := by
  set D' := derivationInProof_21 L D hD
  have h0 : Polynomial.aeval a (minpoly L a) = 0 := minpoly.aeval L a
  have hD' := D'.map_aeval (minpoly L a) a
  rw [h0, map_zero, smul_eq_mul] at hD'
  have hNeInProof := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h0
  exact (mul_eq_zero.mp hD'.symm).resolve_left hNeInProof

theorem valueEqZero_287 {ι : Type} (x : ι → K) (D : Derivation ℚ K K)
    (hD : ∀ i, D (x i) = 0) :
    ∀ l : IntermediateField.adjoin ℚ (Set.range x), D l = 0 := by
  let ker : IntermediateField ℚ K :=
    { carrier := {a | D a = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a * b) = 0
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero D
      algebraMap_mem' := fun r => D.map_algebraMap r
      inv_mem' := fun a (ha : D a = 0) => by
        change D a⁻¹ = 0
        rw [Derivation.leibniz_inv, ha, smul_zero] }
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ ker :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hD i)
  exact fun l => hle l.2

theorem isAlgebraicIntermediateField_17 {ι : Type} {x : ι → K} (hx : AlgebraicIndependent ℚ x) {a : K}
    {e : ℕ} (ha : Exceptional e fun o : Option ι => o.elim a x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) a := by
  obtain ⟨H, hH0, -, hH⟩ := ha
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ fun o : Option ι => o.elim a x := by
    intro hind
    have hmapImpl : map (Int.castRingHom ℚ) H ≠ 0 := by
      intro h
      exact hH0 (map_injective _ (Int.castRingHom ℚ).injective_int (h.trans (map_zero _).symm))
    refine hmapImpl (hind.eq_zero_of_aeval_eq_zero _ ?_)
    change aeval _ (map (algebraMap ℤ ℚ) H) = 0
    rw [aeval_map_algebraMap]
    exact hH
  rw [hx.option_iff_transcendental, Transcendental, not_not] at hDepPos_3
  exact hDepPos_3.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)

theorem dEqZero {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T)
    (D : Derivation ℚ P.K P.K) (hD : ∀ i, D (P.x (T i)) = 0) : D = 0 := by
  have hL := valueEqZero_287 (P.x ∘ T) D hD
  have hx : ∀ b, D (P.x b) = 0 := fun b =>
    valueEqZero_105 _ D hL (isAlgebraicIntermediateField_17 hP.2.1 (hP.2.2.1 b))
  have hK := valueEqZero_287 P.x D hx
  ext a
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by rw [P.hIntermediateFieldEqTop]; trivial
  exact hK ⟨a, ha⟩

theorem matrixDetNeZero {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : AlgebraicIndependentAlgOfSize g P T) :
    P.matrixDet (P.x ∘ T) ≠ 0 := by
  classical
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set D : Derivation ℚ P.K P.K := ∑ j, c j • P.aevalEqPolynomial j
  have hDapp : ∀ a, D a = ∑ j, c j * P.aevalEqPolynomial j a := by
    intro a
    let ev : Derivation ℚ P.K P.K →+ P.K :=
      { toFun := fun d => d a, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev D = _
    simp only [D, map_sum]
    rfl
  have hD : D = 0 := by
    refine dEqZero hP D fun i => ?_
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply] at hi
    have hx := P.x_ne (T i)
    rw [hDapp]
    have : ∑ j, c j * P.aevalEqPolynomial j (P.x (T i)) =
        P.x (T i) * ∑ j, P.aevalEqPolynomial j (P.x (T i)) / P.x (T i) * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [this, hi, mul_zero]
  exact hc0 (funext (Fintype.linearIndependent_iff.mp P.aevalEqPolynomial.linearIndependent c hD))

end Arithmetic.ExplicitHeights.PairLiftTheory
