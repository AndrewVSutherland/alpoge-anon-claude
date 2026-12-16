module
public import P.DiophantineApplications.CurveFunctionFields.BigDivisorialGt
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.V.EffectiveForm NumberField Height Module Filter MapRatAlgebraMapToIntermediateTheory

def binaryPolynomial_58 (H : MvPolynomial (Fin 2) ℤ) : BinaryPolynomialImpl := aeval ![(Polynomial.C Polynomial.X : BinaryPolynomialImpl), Polynomial.X] H

theorem polynomialEqAeval_32 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (H : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aevalAeval u v (binaryPolynomial_58 H) = aeval ![u, v] H := by
  have := comp_aeval_apply (f := ![(Polynomial.C Polynomial.X : BinaryPolynomialImpl), Polynomial.X])
    ((Polynomial.aevalAeval u v : BinaryPolynomialImpl →ₐ[ℚ] A).restrictScalars ℤ) H
  rw [AlgHom.restrictScalars_apply] at this
  rw [binaryPolynomial_58, this]
  congr 2
  funext i
  fin_cases i <;> simp

theorem coneFunctionField : ArithmeticSchemeSettingCondition_24 := by
  intro G hAlgebraMapIdentity_8 K _ _ P s m φ hK hind hreg
  classical
  set a : Fin 4 → K := ![1, P.x, P.y, s] with ha
  have h0 : a 0 = 1 := rfl
  have hb := mvPolynomialNotMemCone a h0
  let V := coneImpl a h0
  let L := V.functionFieldInProof
  let w := encodeBound V (1 : ℚ) hb
  let T : Fin 2 → Fin (V.M + 1) := ![1, 2]
  let t : Fin 2 → L := fun l => w (some (T l))
  let e : L ≃+* K := RingEquiv.ofBijective (mvPolynomialFrame a h0) (bijectiveInProof_12 a h0 hK)
  have he : ∀ o, e (w o) = o.elim 1 a := encodeBoundEqElim a h0 hb
  have het : ∀ l, e (t l) = ![P.x, P.y] l := fun l => by
    fin_cases l
    exacts [he (some 1), he (some 2)]
  have hTB := isTranscendenceBasisInProof_14 P
  have htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;> apply IntermediateField.subset_adjoin
    exacts [⟨some 1, he _⟩, ⟨some 2, he _⟩, ⟨some 3, he _⟩]
  have hfunImpl : (fun l => e (t l)) = ![P.x, P.y] := funext het
  have hq := fun i => atTopQuotOfSize e w htop (e.symm (φ i))
  have hr := fun o => atTopAlgOfSize e t (w o) (by rw [hfunImpl]; exact hTB.isAlgebraic.isAlgebraic _)
  obtain ⟨g, hGLeM, hgr, hgq⟩ :=
    ((eventually_ge_atTop (V.M + m)).and ((eventually_all.2 hr).and (eventually_all.2 hq))).exists
  have hS := mvPolynomialBoundedDegree (Fin 2) (G g)
  let HsImpl : Finset (MvPolynomial (Fin 2) ℤ) := hS.toFinset.filter (· ≠ 0)
  have hZImpl := P.independent.restrictScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨∏ H ∈ HsImpl, binaryPolynomial_58 H, fun h => ?_, fun F _ _ => ?_⟩
  · have := congrArg (Polynomial.aevalAeval P.x P.y) h
    rw [map_zero, map_prod] at this
    obtain ⟨H, hH, hz⟩ := Finset.prod_eq_zero_iff.1 this
    rw [polynomialEqAeval_32] at hz
    exact (Finset.mem_filter.1 hH).2 (hZImpl.eq_zero_of_aeval_eq_zero H hz)
  have hθ : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := eq_top_iff.2 fun q _ => by
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) q
  set H₀ : ℝ := G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {z : F | logHeight₁ z ≤ H₀}) fun _ => hfin).subset ?_
  rintro p ⟨hValueEqZero_17, hPLeSqrt⟩
  rw [Set.mem_univ_pi]
  intro j
  let x : Fin (V.M + 1) → F := Fin.cons 1 p
  have hptImpl : V.IsPointInProof x := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), fun R hR => ?_⟩
    have hR' : aeval ![P.x, P.y, s] (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = 0 :=
      (aevalCons ![P.x, P.y, s] R).trans (aevalEqZero_64 a R hR)
    exact (aevalCons p R).symm.trans (hValueEqZero_17 _ hR')
  rcases hAlgebraMapIdentity_8 g ℚ 1 V 0 hb 2 m T (fun i => e.symm (φ i)) hθ hGLeM
      (algebraicIndependent_12 e (by rw [← hfunImpl] at hTB; exact hTB.1)) hgr hgq
      (bigDivisorialGt P e t het m φ hind hreg) F x hptImpl one_ne_zero with ⟨H, hH0, boundedDegree_138, cardFinset⟩ | hineq
  · exfalso
    have hxy : (fun l => x (T l) / x 0) = ![p 0, p 1] := funext fun l => by fin_cases l <;> exact div_one _
    rw [hxy] at cardFinset
    rw [map_prod] at hPLeSqrt
    have hmem : H ∈ HsImpl := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 boundedDegree_138, hH0⟩
    exact Finset.prod_ne_zero_iff.1 hPLeSqrt H hmem (by rw [polynomialEqAeval_32]; exact cardFinset)
  · have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hd] at hineq
    exact (Arithmetic.V.LastSumUnivCastSuccTheory.logHeightCons       p j).trans hineq

end Arithmetic.Deduction.RationalValues
