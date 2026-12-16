import P.BombieriLangHeights.SearchProcedures.SigAevalBind

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition_3

open MvPolynomial V.SchemeSetting

theorem mvPolynomialIdentity_7 {σ B B' : Type} [CommRing B] [CommRing B'] [Algebra ℤ B] [Algebra ℤ B'] (φ : B →+* B')
    (v : σ → B) (P : MvPolynomial σ ℤ) : φ (aeval v P) = aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem aevalAevalIdentity_9 (p : SearchProcedure) (x : ℕ → intermediateFieldRatFunc N η) : ((p.val x : intermediateFieldRatFunc N η) : ℂ) = p.val fun k => (x k : ℂ) :=
  (unfoldSearchProcedureGt (intermediateFieldRatFunc N η).val.toRingHom x p).symm

theorem matrixGtIdentity_11 (hT : ∀ i ∈ T, i < N) {i : ℕ} (hi : i < N) :
    (fun k => ((logGtRec (intermediateFieldSubsetAdjoin N η i) (matrixGt_3 N η T) k : intermediateFieldRatFunc N η) : ℂ)) = logGtRec (η i) (comapEqValuation T η) := by
  funext k
  cases k with
  | zero => exact arithmeticSearchHeightsEq_2 N η hi
  | succ k => exact matrixGtIdentity_3 N η T hT k

theorem isAlgebraicAlg (h : SearchProcedureMvPolynomialCondition) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure} (hQ : LamCountableCondition N T Q η) {i : ℕ}
    (hi : i < N) : IsAlgebraic (AlgImpl N η T) (intermediateFieldSubsetAdjoin N η i) := by
  rcases hQ i hi with hiTImpl | ⟨h0, h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hiTImpl
    have hm : intermediateFieldSubsetAdjoin N η T[l] ∈ AlgImpl N η T := Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : AlgImpl N η T)
  obtain ⟨E, hE⟩ : ∃ E, E = (Q.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨_, rfl⟩
  have hvalImpl : ∀ x : ℕ → intermediateFieldRatFunc N η, (Q.getD i []).val x = aeval x E := fun x => by
    rw [hE]; exact (h _ []).2.2.2.2.2.1 _ x
  have hGetDEqAeval : ∀ x : ℕ → intermediateFieldRatFunc N η, ((Q.getD i []).tendstoBound 0).val x = aeval x (pderiv 0 E) := fun x => by
    rw [searchProcedureTendstoBound h, hE]
  let vA : ℕ → Polynomial (AlgImpl N η T) := logGtRec Polynomial.X fun k => Polynomial.C ⟨matrixGt_3 N η T k, matrixGtMemAlg N η T k⟩
  let vK : ℕ → Polynomial (intermediateFieldRatFunc N η) := logGtRec Polynomial.X fun k => Polynomial.C (matrixGt_3 N η T k)
  have hmapImpl : Polynomial.map (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η)) (aeval vA E) = aeval vK E := by
    have : ⇑(Polynomial.mapRingHom (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η))) ∘ vA = vK := by
      funext k
      cases k with
      | zero => simp [vA, vK]
      | succ k => simp [vA, vK]
    rw [← Polynomial.coe_mapRingHom, mvPolynomialIdentity_7, this]
  have logHeightLeFinrank : ∀ z (P : MvPolynomial ℕ ℤ), Polynomial.eval z (aeval vK P) = aeval (logGtRec z (matrixGt_3 N η T)) P := by
    intro z P
    have : ⇑(Polynomial.evalRingHom z) ∘ vK = logGtRec z (matrixGt_3 N η T) := by
      funext k
      cases k <;> simp [vK]
    rw [← Polynomial.coe_evalRingHom, mvPolynomialIdentity_7, this]
  have hderImpl : Polynomial.derivative (aeval vK E) = aeval vK (pderiv 0 E) := by
    have := mvPolynomialIdentity_9 (Polynomial.derivative' : Derivation (intermediateFieldRatFunc N η) _ _) vK {0} ?_ E
    · simpa [vK] using this
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [vK]
  have hK : aeval vK E ≠ 0 := by
    intro h0Impl
    have := congrArg (Polynomial.eval (intermediateFieldSubsetAdjoin N η i)) (congrArg Polynomial.derivative h0Impl)
    rw [hderImpl, logHeightLeFinrank, Polynomial.derivative_zero, Polynomial.eval_zero, ← hGetDEqAeval] at this
    apply h1
    rw [← matrixGtIdentity_11 hT hi, ← aevalAevalIdentity_9, this, ZeroMemClass.coe_zero]
  have hp0 : aeval vA E ≠ 0 := fun hp => hK (by rw [← hmapImpl, hp, Polynomial.map_zero])
  have oneLeExpExp : (aeval vA E).eval₂ (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η)) (intermediateFieldSubsetAdjoin N η i) = 0 := by
    rw [← Polynomial.eval_map, hmapImpl, logHeightLeFinrank, ← hvalImpl]
    have : (((Q.getD i []).val (logGtRec (intermediateFieldSubsetAdjoin N η i) (matrixGt_3 N η T)) : intermediateFieldRatFunc N η) : ℂ) = 0 := by
      rw [aevalAevalIdentity_9, matrixGtIdentity_11 hT hi]
      exact h0
    exact_mod_cast this
  exact ⟨aeval vA E, hp0, oneLeExpExp⟩

theorem isAlgebraicAlg_2 (h : SearchProcedureMvPolynomialCondition) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure} (hQ : LamCountableCondition N T Q η)
    (y : intermediateFieldRatFunc N η) : IsAlgebraic (AlgImpl N η T) y ∧ InlCondition N η T y := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range fun i : Fin N => intermediateFieldSubsetAdjoin N η i) := by
    rw [intermediateFieldEqTop_17]
    exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨isAlgebraicAlg h hT hQ i.2, ⟨1, by simp, arithmeticSearchHeights_2 _ _⟩⟩
  | algebraMap q =>
    have hm : algebraMap ℚ (intermediateFieldRatFunc N η) q ∈ AlgImpl N η T := Subalgebra.algebraMap_mem _ q
    exact ⟨isAlgebraic_algebraMap (⟨_, hm⟩ : AlgImpl N η T), inlCondition_16 hm⟩
  | add y z _ _ hy hz => exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | inv y _ hy => exact ⟨IsAlgebraic.inv_iff.mpr hy.1, hy.2.fderivIdentity hy.1⟩
  | mul y z _ _ hy hz => exact ⟨hy.1.mul hz.1, hy.2.mul hz.2⟩

theorem isTranscendenceBasisInProof_18 (h : SearchProcedureMvPolynomialCondition) (hT : ∀ i ∈ T, i < N) (hgen : FilterCondition T η) {Q : List SearchProcedure}
    (hQ : LamCountableCondition N T Q η) : IsTranscendenceBasis ℚ (arithmeticSchemeSetting N η T) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨?_, ⟨fun y => (isAlgebraicAlg_2 h hT hQ y).1⟩⟩
  refine AlgebraicIndependent.of_comp (intermediateFieldRatFunc N η).val ?_
  have : ((intermediateFieldRatFunc N η).val ∘ arithmeticSchemeSetting N η T) = fun l => η (T.get l) := by
    funext l
    exact arithmeticSearchHeightsEq_2 N η (hT _ (List.get_mem T l))
  rw [this]
  exact hgen

theorem polynomialNeNum (h : SearchProcedureMvPolynomialCondition) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure} (hQ : LamCountableCondition N T Q η) {k : ℕ}
    (y : Fin k → intermediateFieldRatFunc N η) : ∃ D : MvPolynomial ℕ ℤ, aeval (matrixGt_3 N η T) D ≠ 0 ∧ ∀ j, MvPolynomialAevalCondition_40 N η T D (y j) := by
  choose D hD hP using fun j => (isAlgebraicAlg_2 h hT hQ (y j)).2
  refine ⟨∏ j, D j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (hP j).zXCondition (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i)

end Arithmetic.SearchHeights.GetDCondition_3
