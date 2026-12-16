import P.NumberFieldAbc.RelativeForm.Height
import P.NumberFieldAbc.FixedDegreeInequality.NumberFieldAffineHeightCondition

namespace Arithmetic.RelativeForm.NumberFieldLogHeightCondition_6
open NumberField Module IntermediateField
open AbcStatement (ht)

theorem arithmeticIdentity_4 {K : Type} [Field K] [NumberField K] (x : K) : ht x =
    Arithmetic.Roth.Subspace.affineHeight ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, Arithmetic.Roth.Subspace.affineHeight, Arithmetic.Roth.Subspace.relativeLogHeightEqHeight_2 h1,
      Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem finCasesArithmeticIdentityEq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (x : K) :
    ht (φ x) = ht x := by
  have hvImpl : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [arithmeticIdentity_4, arithmeticIdentity_4, ← hvImpl, Arithmetic.Roth.Subspace.toAlgebraInProof K L φ 2 ![x, 1]]

theorem isIntegralIsIntegralEq {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have hvalImpl : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (finCasesArithmeticIdentityEq (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (finCasesArithmeticIdentityEq ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [hvalImpl]

end Arithmetic.RelativeForm.NumberFieldLogHeightCondition_6
