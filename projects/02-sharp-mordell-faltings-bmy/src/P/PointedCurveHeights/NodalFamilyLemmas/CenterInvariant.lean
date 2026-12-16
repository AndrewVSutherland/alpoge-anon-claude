import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas




namespace matrixIdentity_53

open MvPolynomial

theorem differentialEqAevalAeval {A B M ι : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Fintype ι] [DecidableEq ι]
    (d : Derivation A B M) (x : ι → B) (p : MvPolynomial ι A) :
    d (aeval x p) = ∑ j, aeval x (pderiv j p) • d (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp [Pi.single_apply]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def algebraMapLeMul (q : MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q P.relation i)).map (aeval P.val)

theorem aevalEqDet_2 (q : MvPolynomial (Fin (n + 1)) A) :
    aeval P.val (jacobianWith P.relation q) = (algebraMapLeMul P q).det := by
  rw [jacobianWith]
  exact RingHom.map_det (aeval (R := A) P.val).toRingHom _

theorem updateMemUniv (p q : MvPolynomial (Fin (n + 1)) A) (v : Fin (n + 1) → B) :
    (algebraMapLeMul P p).updateRow 0 v = (algebraMapLeMul P q).updateRow 0 v := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Matrix.updateRow_apply, algebraMapLeMul]

theorem countableLeIntermediateField (p q : MvPolynomial (Fin (n + 1)) A) (k : Fin (n + 1)) :
    (algebraMapLeMul P p).adjugate k 0 = (algebraMapLeMul P q).adjugate k 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, updateMemUniv]

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem row (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (i : Fin (n + 1)) :
    ∑ k, algebraMapLeMul P p i k • d (P.val k) = if i = 0 then d (aeval P.val p) else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [algebraMapLeMul, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, ite_true]
    rw [differentialEqAevalAeval]
  · simp only [algebraMapLeMul, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero,
      ite_false]
    rw [← differentialEqAevalAeval, P.aeval_val_relation, map_zero]

theorem centerInvariant (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    (algebraMapLeMul P p).det • d (P.val j) = (algebraMapLeMul P p).adjugate j 0 • d (aeval P.val p) := by
  have h : ∀ k, ((algebraMapLeMul P p).adjugate * algebraMapLeMul P p) j k = ((algebraMapLeMul P p).det • (1 : Matrix _ _ B)) j k := by
    intro k
    rw [Matrix.adjugate_mul]
  calc (algebraMapLeMul P p).det • d (P.val j)
      = ∑ k, ((algebraMapLeMul P p).det • (1 : Matrix _ _ B)) j k • d (P.val k) := by
        simp [Matrix.one_apply]
    _ = ∑ k, ∑ i, ((algebraMapLeMul P p).adjugate j i * algebraMapLeMul P p i k) • d (P.val k) := by
        simp only [← h, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, (algebraMapLeMul P p).adjugate j i • ∑ k, algebraMapLeMul P p i k • d (P.val k) := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum, mul_smul]
    _ = _ := by simp [row]

end matrixIdentity_53

theorem projectiveVarieties_9 : LiftQuotCondition := by
  intro _ A B _ _ _ δ ⟨n, P, hP⟩ M _ _ _ _ d u f
  classical
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective u
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective f
  rw [hP, hP, matrixIdentity_53.aevalEqDet_2, matrixIdentity_53.aevalEqDet_2, matrixIdentity_53.differentialEqAevalAeval d P.val q, Finset.smul_sum,
    Matrix.det_eq_sum_mul_adjugate_row (matrixIdentity_53.algebraMapLeMul P q) 0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, matrixIdentity_53.centerInvariant, matrixIdentity_53.countableLeIntermediateField P q p, ← mul_smul]
  simp [matrixIdentity_53.algebraMapLeMul]

end Arithmetic.SmoothCurve.NodalFamilyLemmas
