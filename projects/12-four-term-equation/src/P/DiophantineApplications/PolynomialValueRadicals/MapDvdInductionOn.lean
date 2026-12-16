import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section

namespace Arithmetic.LevelSeven.Field

open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

namespace hfHg

variable {E M : Type} [Field E] [Field M] (i : E →+* M)

theorem degreeIdentity (P : MvPolynomial (Fin 2) E) : (map i P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset i P)

theorem mapMatrixIdentity_4 (f : Polynomial ℤ) : map i (up f E) = up f M := by
  unfold up
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

theorem polynomialIdentity_14 (r : Polynomial E) :
    map i (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) E) r) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) M) (r.map i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem mvPolynomialIdentity_63 (c : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    map i (natDegreeNeEval c 1 (X 0) (X 1) j : MvPolynomial (Fin 2) E) = natDegreeNeEval c 1 (X 0) (X 1) j := by
  simp [natDegreeNeEval]

theorem mulPosIffOfPosLeft (n : ℕ) (Q : E → Prop) (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q))
    {P : MvPolynomial (Fin 2) E} (h : SubringLamCondition n E Q P) : SubringLamCondition n M Q' (map i P) :=
  ⟨(degreeIdentity i P).trans h.1, fun m => by rw [coeff_map]; exact hQ _ (h.2 m)⟩

theorem arithmeticLevelSeven_29 (n : ℕ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) E) (Q : E → Prop)
    (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q)) (P : MvPolynomial (Fin 2) E)
    (h : Arithmetic.LevelSeven.Field.sumsTailGt n f Φ Q P) :
    Arithmetic.LevelSeven.Field.sumsTailGt n f (map i Φ) Q' (map i P) := by
  obtain ⟨h0, r, hr, hd⟩ := h
  refine ⟨mulPosIffOfPosLeft i n Q Q' hQ h0, fun j => (r j).map i, fun j => ?_, ?_⟩
  · rw [← polynomialIdentity_14]; exact mulPosIffOfPosLeft i n Q Q' hQ (hr j)
  · have := map_dvd (MvPolynomial.map i) hd
    simpa only [map_add, map_sum, map_mul, map_pow, polynomialIdentity_14, mapMatrixIdentity_4] using this

end hfHg

theorem hfHg : SupportMonomialCondition := by
  intro n c f E M _ _ i Φ Q Q' hQ hc
  obtain ⟨π, g, h, A, U, r, subringInProof_90, hW, hE, hA, hU, hdegImpl, hmonImpl, hr, h1, h2, h3, h4⟩ := hc
  refine ⟨map i π, map i g, map i h, map i A, map i U, r.map i,
    fun a b d => map i (subringInProof_90 a b d), ?_⟩
  have toSubmoduleInProof_3 := hfHg.arithmeticLevelSeven_29 i n f Φ Q Q' hQ
  refine ⟨?_, fun a b d => toSubmoduleInProof_3 _ (hE a b d), hfHg.mulPosIffOfPosLeft i n Q Q' hQ hA,
    hfHg.mulPosIffOfPosLeft i n Q Q' hQ hU,
    lt_of_le_of_lt (Nat.add_le_add_right (hfHg.degreeIdentity i A) _) hdegImpl, hmonImpl.map i, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact toSubmoduleInProof_3 _ (hW _ (by simp))
  · rw [← hfHg.polynomialIdentity_14]; exact hfHg.mulPosIffOfPosLeft i n Q Q' hQ hr
  · simpa only [map_sub, map_mul, hfHg.polynomialIdentity_14] using map_dvd (map i) h1
  · simpa only [map_sub, map_mul, map_pow, hfHg.mapMatrixIdentity_4] using map_dvd (map i) h2
  · simpa only [map_sub, map_mul, map_pow, map_sum, hfHg.mapMatrixIdentity_4] using map_dvd (map i) h3
  · intro j a
    obtain ⟨lamInProof_86, lamInProof_87⟩ := h4 j a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_sub, map_mul, map_pow, hfHg.mapMatrixIdentity_4, hfHg.mvPolynomialIdentity_63]
        using map_dvd (map i) (lamInProof_86 ha).1
    · simpa only [map_sub, map_mul, map_pow, map_add, hfHg.mapMatrixIdentity_4, hfHg.mvPolynomialIdentity_63]
        using map_dvd (map i) (lamInProof_86 ha).2
    · simpa only [map_sub, map_mul, map_pow, hfHg.mapMatrixIdentity_4] using map_dvd (map i) lamInProof_87

end Arithmetic.LevelSeven.Field
