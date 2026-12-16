import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace FilterMapMemFilterMapTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable

theorem unfoldSearchProcedureGt {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : SearchProcedure) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold SearchProcedure.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem aevalMvPolynomial {R : Type} [CommRing R] (v : ℕ → R) (c : SearchProcedure) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← unfoldSearchProcedureGt (aeval (R := ℤ) v)]; simp only [aeval_X]

def symDistinct (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, m.2.map (2 * ·))

def nz (c : SearchProcedure) : SearchProcedure := ((symDistinct c).map fun m => (m.1, 1 :: m.2)) ++ [(true, [])]

def searchProcedure (l : List SearchProcedure) : SearchProcedure := l.foldr SearchProcedure.mul [(false, [])]

theorem symDistinctEqMul {R : Type} [CommRing R] (c : SearchProcedure) (v : ℕ → R) : (symDistinct c).val v = c.val fun j => v (2 * j) := by
  simp [symDistinct, SearchProcedure.val, List.map_map, Function.comp_def]

theorem symDistinctIdentity_2 {R : Type} [CommRing R] (c : SearchProcedure) (v : ℕ → R) : (nz c).val v = v 1 * (symDistinct c).val v - 1 := by
  simp only [nz, SearchProcedure.val, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
    List.prod_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil]
  rw [← List.sum_map_mul_left]
  simp only [mul_left_comm (v 1)]
  simp [sub_eq_add_neg]

theorem mulIdentity_58 (x y : ℕ → ℂ) (j : ℕ) : normLeBoundedContinuousFunction x y (2 * j) = x j := by simp [normLeBoundedContinuousFunction]

theorem yIdentity (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y 1 = y 0 := by simp [normLeBoundedContinuousFunction]

theorem searchProcedureEqProd_2 (h : SearchProcedureMvPolynomialCondition) (l : List SearchProcedure) (x : ℕ → ℂ) :
    (searchProcedure l).val x = (l.map fun c => c.val x).prod := by
  induction l with
  | nil => simp [searchProcedure, SearchProcedure.val]
  | cons c l ih =>
    simp only [searchProcedure, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [aevalMvPolynomial, (h c _).2.2.1, map_mul, ← aevalMvPolynomial, ← aevalMvPolynomial, ih]

open scoped Classical in
def matrixDim_2 (E : List SearchProcedure) (x : ℕ → ℂ) : ℕ → List SearchProcedure
  | 0 => E
  | n + 1 => match (decode n : Option SearchProcedure) with
    | none => []
    | some c => if c.val x = 0 then [symDistinct c] else [nz c]

theorem symDistinctIff (c : SearchProcedure) (x : ℕ → ℂ) : ArithmeticSearchHeightsCondition [symDistinct c] x ↔ c.val x = 0 := by
  simp only [ArithmeticSearchHeightsCondition, List.mem_singleton, forall_eq, symDistinctEqMul, mulIdentity_58, exists_const]

theorem iffMemSingletonForallEq (c : SearchProcedure) (x : ℕ → ℂ) : ArithmeticSearchHeightsCondition [nz c] x ↔ c.val x ≠ 0 := by
  simp only [ArithmeticSearchHeightsCondition, List.mem_singleton, forall_eq, symDistinctIdentity_2, symDistinctEqMul, mulIdentity_58, yIdentity]
  constructor
  · rintro ⟨y, hy⟩ h0
    rw [h0, mul_zero, zero_sub] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  · intro h0
    exact ⟨fun _ => (c.val x)⁻¹, by simp [h0]⟩

end FilterMapMemFilterMapTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable FilterMapMemFilterMapTheory
open scoped Classical

theorem matrixDimHx : TopConditionRothConditionCondition := by
  intro hGGIndepHspanHsize tendstoGtCoeff existsValuationSubringAlgebraMap E x hx
  obtain ⟨N, hN⟩ : ∃ N, ¬∃ x', ∀ i ≤ N, ArithmeticSearchHeightsCondition (matrixDim_2 E x i) x' := by
    by_contra hc
    obtain ⟨x', hx'⟩ := existsValuationSubringAlgebraMap (matrixDim_2 E x) fun N => by
      by_contra h
      exact hc ⟨N, h⟩
    refine hx (tendstoGtCoeff.shadow E x' x (fun p => ?_) (hx' 0))
    obtain ⟨r, hr, -⟩ := (hGGIndepHspanHsize.code [] []).2.2.2.2.2.2 p
    have key := hx' (encode r + 1)
    simp only [matrixDim_2, encodek] at key
    rw [← hr, ← aevalMvPolynomial, ← aevalMvPolynomial]
    split_ifs at key with h0
    · exact ⟨fun _ => h0, fun _ => (symDistinctIff r x').mp key⟩
    · exact ⟨fun h1 => absurd h1 ((iffMemSingletonForallEq r x').mp key), fun h1 => absurd h1 h0⟩
  let L : List SearchProcedure := (List.range N).filterMap fun n => (decode n : Option SearchProcedure)
  refine ⟨L.filter fun c => c.val x = 0, searchProcedure (L.filter fun c => c.val x ≠ 0), ?_, ?_, ?_⟩
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · rw [searchProcedureEqProd_2 hGGIndepHspanHsize.code]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h0
    exact (by simpa using (List.mem_filter.mp hc).2 : c.val x ≠ 0) e
  · intro x' hA hd hE
    refine hN ⟨x', fun i hi => ?_⟩
    cases i with
    | zero => exact hE
    | succ n =>
      simp only [matrixDim_2]
      cases hdec : (decode n : Option SearchProcedure) with
      | none => exact ⟨0, by simp⟩
      | some c =>
        have hAlgebraMapLeT : c ∈ L := List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (by omega), hdec⟩
        simp only
        split_ifs with h0
        · exact (symDistinctIff c x').mpr (hA c (List.mem_filter.mpr ⟨hAlgebraMapLeT, by simpa using h0⟩))
        · refine (iffMemSingletonForallEq c x').mpr fun h1 => hd ?_
          rw [searchProcedureEqProd_2 hGGIndepHspanHsize.code]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hAlgebraMapLeT, by simpa using h0⟩, h1⟩)

end Arithmetic.EffectiveFormImpl
