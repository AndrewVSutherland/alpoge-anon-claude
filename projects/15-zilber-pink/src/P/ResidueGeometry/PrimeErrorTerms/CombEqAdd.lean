module

public import P.ResidueGeometry.FiltrationSystems.SpanRangeIndicatorBase

public import P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition

import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GramEqDet

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0 IsDenseHjTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, IsAdmissibleWindow p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l')
  (T : ∀ l : Λ, SubReadSurjReadData D n η l)

include h hd

omit h hd in
private def matrixNeZero [NeZero p] (h : ParDisjointSpanSpanData p η Λ) (hp : 3 ≤ p) : ExpSymSubmoduleValuationSubringData W n η Λ where
  comb := gramEqDet T
  addIdentity_7 _ a b hE := addIdentity_18 T h hE a b
  spanIdentityEq E t a _ := by
    rw [gramEqDet, gramEqDet, spanIdentity_3]
    exact spanIdentity fun α _ => spanIdentityEq T t _ _
  gram _ a b hE := matrixEqMin_5 T h hE a b
  sub _ i _ hE ha := flatMemGt T h hE i ha
  zMod_5 E a g hE := by
    rw [gramEqDet, spanIdentity_2]
    exact spanIdentity fun α _ => (eqvSpanIdentity T h _).eqv g _ ((iffCardSubmoduleIndep.1 hE).1 α)
  spanEqTop _ _ _ _ _ e := spanIdentity fun α _ => spanIdentityEqOrNeEq T _ (e α)
  mvPolynomialDvdAeval _ a _ _ β χ i e hE ha := updateIdentity T h hE a β χ i e ha
  submoduleZMod_22 E Z κ a ϱ hE ind ha := by
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    exact addIdentity_10 (eqvSpanIdentity T h _).eqv (spanUnivGt T h _ ha) hE ind κ
  mass E a hE := by rw [submoduleIdentityUnivUniqueGt, matrixEqSum_4 T hE h]
  submoduleZMod_40 E Z a hE ind := by
    have x := matrixConditionSubmoduleMatrix hE h (addMemIcc T E fun q => a ((), q))
    have prod := distIdentity_2 ind x.1 (matrixCondition hE.1)
      (matrixConditionSubmoduleMatrix hE h ((coneInProof_14 T hE h).box _ (addMemIcc T E _) _ (coneInProof_10 T E))).1 x.2
      (submoduleMatrix_3 hE.1) (submoduleMatrixIsClosed Z).1.zero (submoduleMatrix_3 ind.2.1)
    rw [submoduleIdentityUnivUniqueGt, (entropyFiltration_pair_and_orthogonal_of_indep ind).1, ← matrixEqSum_4 T hE h fun q => a ((), q)]
    simpa using prod.2.1
  yMembership _ _ _ _ := GaussianGeometry.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := distIdentity_52 T h hE ind a b hy.2 hy'.2
  pos E Z a y hE hZImpl hy := by
    rw [submoduleIdentityUnivUniqueGt]
    exact matrixNonneg (eqvSpanIdentity T h _) (spanUniv_22 T h _) hE (hy.2.impMono hZImpl)
  moment _ a k hE := integrableLeDoubleFactorial T h hE hp a k
  powDivisibility_3 E E' a ϱ hE hEImpl ha := by
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    simpa using distLeAdd (eqvSpanIdentity T h _).eqv (valuationIffComap.1 (spanUnivGt T h _ ha)) hE hEImpl
  mean _ a hE := (matrixConditionGt T h hE a).1.eNNRealLeBall
  unit _ _ β hE := spanIdentity fun α _ => mulIdentity_97 T _ (β α) ((iffCardSubmoduleIndep.1 hE).1 α)

omit [W.IsDense] h hd in
private theorem yIdentity {n : ℕ} (x y : PrimePowerFiltrationRule W n) : normLeBoundedContinuousFunction x y 1 = y := by
  funext E; simp [normLeBoundedContinuousFunction]

open Classical in
theorem combEqAdd [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) :
    ∃ 𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ, 𝒥.SubmoduleZModCondition_2 ∧
    ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  have hw : ParDisjointSpanSpanData p η Λ := ⟨h, hd⟩
  have hp3 : 3 ≤ p := by omega
  refine ⟨matrixNeZero T hw hp3, fun l j E₁ E₂ N s hE hN => ?_, fun l j E hE => ?_⟩
  · have c3Impl : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    obtain ⟨h1, h2, -⟩ := (T l).zeroGe    j j.2 1 le_rfl N E₁ E₂ s hE (by
      have := (IsAdmissibleWindow.expBound_2 (h l l.2)).2.2
      push_cast; linarith [hη.2])
    have key : ∀ v,
        (matrixNeZero T hw hp3).polynomialInProof_2 l j E₁ E₂ v = lab ((T l).G (j + 1)) ((T l).G j) E₁ E₂ v := by
      intro v
      obtain ⟨u, -⟩ := zModInfty (p := p) hE v
      have ind : ∀ E, IsUniformLocal E → ∀ k ≤ n,
          spanUniv_10 T (fun q => if q.1 = l ∧ (q.2 : ℕ) + 1 = k then 1 else 0) E = (T l).G k E := by
        rintro E hEImpl (_ | k) hk
        · simpa [spanUniv_10, (T l).valueEqZero_21] using
            spanEqZero_3 (s := Finset.univ) (u := fun _ : Λ × Fin n => (0 : W.M.F)) fun _ _ => rfl
        · rw [finsuppIdentity_3 T hEImpl hw (l, ⟨k, by omega⟩) fun q e => if_neg fun h' =>
            e (Prod.ext h'.1 (Fin.ext (by simpa using h'.2)))]
          simp
      have hvImpl : IsUniformLocal fun ω α => ![onePointZMod E₁ E₂ v, onePointZMod_2 E₁ E₂ v] α ω := by
        convert u.comp (uniqueApplySymmApply (finTwoArrowEquiv (ZMod (p ^ n))).symm) using 2 with ω
        ext α; fin_cases α <;> rfl
      suffices key : gramEqDet T ![onePointZMod E₁ E₂ v, onePointZMod_2 E₁ E₂ v]
          (fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) = lab _ _ E₁ E₂ v by
        cases v <;> exact key
      rw [spanUnivIdentity_2 T hw hvImpl (show (0 : Fin 2) ≠ 1 by decide)]
      have e2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
      simp only [lab, Matrix.cons_val_zero, Matrix.cons_val_one, e2, spanEqZero, boxEqTop,
        ← ind _ (indepIff.1 u).1 (j + 1) j.2, ← ind _ (indepIff.1 u).2.1 j j.2.le]
      congr 2; funext q; simp
    simp only [key]
    obtain ⟨u, -⟩ := zModInfty (p := p) hE s
    obtain ⟨hL, hL', hlength⟩ := indepIff.1 u
    rw [yIdentity] at h1 h2
    have existsToAlgebraIsIntegral : 0 ≤ lo η l := by unfold lo; nlinarith [(h l l.2).two_le_l, (h l l.2).eta_lt]
    simp only [fibZMod] at h1 h2
    refine ⟨?_, by rw [mul_smul]; exact h2⟩
    rw [h1, valuationIdentity_3, mul_pow, lab, powEqMatrix, matrixEqZero_3 hlength
      (((T l).eqvReflSubmoduleMatrix _ j.2).isCentered _ hL) (((T l).eqvReflSubmoduleMatrix _ j.2).eqv.aevalEqU hL)
      (((T l).eqvReflSubmoduleMatrix _ j.2.le).eqv.aevalEqU hL'), ((T l).matrixEqMul_2 _ j.2 _ hL).2,
      ((T l).matrixEqMul_2 _ j.2.le _ hL').2]
    simp [Real.coe_toNNReal _ existsToAlgebraIsIntegral]; ring
  · rw [show (matrixNeZero T hw hp3).comb = gramEqDet T from rfl, submoduleIdentityUnivUniqueGt]
    exact (finsuppIdentity_3 T hE hw (l, j) fun q e => if_neg fun h' => e h').trans (by simp)

end ArithmeticProofFramework.ResidueGeometry
