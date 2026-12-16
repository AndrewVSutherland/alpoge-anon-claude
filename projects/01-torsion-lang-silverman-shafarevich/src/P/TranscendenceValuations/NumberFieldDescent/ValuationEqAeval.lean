import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.ToRatAlgHomDifferentIdeal
import P.TranscendenceValuations.NumberFieldDescent.NatDegreeNeEval2
import P.TranscendenceValuations.AckermannDegreeBounds.ISupNonnegForallFinTwo
set_option autoImplicit false

namespace SmallPointsDescentNumberField.CastLeTopUniqueTheory
open Matrix NumberField MvPolynomial ValuationHeightToolkit FunctionFieldHeights EffectiveElimination Height Sum Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps SmallPointsDescent.LeOfAddLeRightLeOfAddLeLeftTheory
export SmallPointsDescent.LeOfAddLeRightLeOfAddLeLeftTheory (aevalEqPolynomial natDegreeEqPolynomial logLeNatAbs natAbsIsNonarchimedean boundedDegreeRename_2 boundedDegreeMvPolynomial_6 powBoundCastInjective boundedDegreePolynomial evalIdentity)
open Fintype (card)
open Module (finrank)
open ProjectiveDynamics (varLocalHeight logHeightSmulEqLogHeightLogHeightEq finrankStrictBound_2)
noncomputable section
attribute [local irreducible] T
theorem valueNonneg_378 (F : Type) [Field F] [NumberField F] : 0 ≤ ProjectiveDynamics.logNumberField F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem logBound_2 {F : Type} [Field F] [NumberField F] {Δ : ℝ} (h : finrank ℚ F + ProjectiveDynamics.logNumberField F ≤ Δ) : 1 ≤ Δ :=
  (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos) (valueNonneg_378 F)).trans h
theorem valuationBound_5 : IntermediateFieldIsAlgClosed := fun E₀ _ _ j K g Δ d l h => by
  let A := j.toRatAlgHom.fieldRange
  let k : K.F →+* AlgebraicClosureCarrier := algebraMap K.F AlgebraicClosureCarrier
  have : FiniteDimensional ℚ A := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ k.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField k.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField ↥(k.toRatAlgHom.fieldRange ⊔ A) := {}
  have m : ∀ a, k a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_left (b := A) ⟨a, rfl⟩
  have m' : ∀ a, j a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_right (b := A) ⟨a, rfl⟩
  letI : Algebra K.F ↥(k.toRatAlgHom.fieldRange ⊔ A) := (k.codRestrict _ m).toAlgebra
  obtain ⟨a, b⟩ := MemCoeSubmoduleCoeSubmoduleTheory.finrankBound_21 (K := K.F) (j.codRestrict _ m') (top_unique ((submoduleEqTop k A fun _ => rfl).ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩))))
  have G : ∀ j, Le j (T 0 g) g := fun _ => .subInProof_2 (xBound_2 0 g)
  have c : g * g + g ≤ T 2 g := cMFieldProperties 2 0 (((G 0).mul (G 0)).add (G 1))
  exact ⟨⟨k.toRatAlgHom.fieldRange ⊔ A, inferInstance⟩, m', fun x hx => m ⟨x, hx⟩, (MemCoeSubmoduleCoeSubmoduleTheory.natDegreeNeEval a b d l (valueNonneg_378 K.F) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (zero_le_one.trans (logBound_2 h)))⟩
theorem natDegreeEqPolynomial_11 {F : Type} [Field F] [NumberField F] {g b N : ℕ} {a : F} (d : (minpoly ℚ a).natDegree ≤ g) (b0Impl : 0 < b) (i : IsIntegral ℤ (N * a))
    (h : ∀ v : InfinitePlace F, v (N * a) ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval (N * a) P = 0 ∧ Polynomial.aeval (N * a) P.derivative ≠ 0 := by
  obtain ⟨A, _, _, f, z, r, e⟩ : ∃ (A : Type) (_ : Field A) (_ : NumberField A) (f : A →+* F) (z : A), finrank ℚ A ≤ g ∧ f z = a :=
    ⟨IntermediateField.adjoin ℚ {a}, inferInstance, inferInstance, algebraMap _ F, IntermediateField.AdjoinSimple.gen ℚ a,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).trans_le d, rfl⟩
  replace e : N * a = f.toIntAlgHom (N * z) := by rw [map_mul, map_natCast, ← e]; rfl
  rw [e] at i h ⊢
  letI := f.toAlgebra
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := natDegreeEqPolynomial (z := N * z) r b0Impl ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 i) fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
    exact h w
  exact ⟨P, p1, p2, by rw [Polynomial.aeval_algHom_apply, p3Impl, map_zero], by
    rw [Polynomial.aeval_algHom_apply]; exact (map_ne_zero_iff _ f.injective).2 primrecGtPair⟩
theorem valuationEqAeval_2 : NumberFieldMvPolynomialCondition_31 := fun E Λ B _ _ _ _ n g mu y u H Δ N c dl d inlInr_2 RelativeInequalityAtValuation_2 hm bu H0 hy ne v j hvImpl hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 inlInr_2
  have nIdentity_3 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have zModMatrix : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, nIdentity_3, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 p3Impl primrecGtPair using fun l => natDegreeEqPolynomial_11 (d l) (mul_pos inlInr_2 inlInr_2) (hm l).1 (zModMatrix l)
  obtain ⟨𝓔, hE, matrixInProof_17⟩ := evalIdentity g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .subInProof_2 (cardLeMinpoly 0 h)
  obtain ⟨ρ, tendstoGtAtTop, r1, t, r2, addBound⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, Bounded (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => boundedDegreeRename_2 (boundedDegreePolynomial (powBoundCastInjective (boundedDegreeMvPolynomial_6 (g := g) (RelativeInequalityAtValuation_2.trans Nat.lt_two_pow_self.le))
      ((fromBlocksIdentity _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (cMFieldProperties 4 0 ((((G 0 RelativeInequalityAtValuation_2).mul (G 0 RelativeInequalityAtValuation_2)).add ((G 0 le_rfl).add (.ackBound (a := 4)))).mul (.mono ((G 0 le_rfl).add (.ackBound (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ p3Impl l), _, fun l => mul_ne_zero (primrecGtPair l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [aevalEqPolynomial, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at hvImpl hj
  obtain rfl : (fun b => matrixDet_3 (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((matrixInProof_17 (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact cMFieldProperties 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => boundedDegreeRename_2 (tendstoGtAtTop i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨boundedDegreeRename_2 (bu _ _) (xBound_2 4 g), boundedDegreeMvPolynomial_6 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [addBound, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, addBound]⟩
    (fun k => by simp [hvImpl]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, q1Impl, q2Impl⟩ => ne ⟨Q, q0, boundedDegreeRename_2 q1Impl (boxInProof hE), by rwa [hx] at q2Impl⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := finrankStrictBound_2 E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := SmallPointsDescent.LeOfAddLeRightLeOfAddLeLeftTheory.aevalIdentity_5 (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos inlInr_2 inlInr_2) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [nIdentity_3, inlInr_2, n1]⟩, (), by simpa using zModMatrix l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using oneBound_75 p N⟩, (), by simpa using natAbsIsNonarchimedean p (hm l).1⟩
    rw [logHeightSmulEqLogHeightLogHeightEq _ n0, varLocalHeight.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (logLeNatAbs (Nat.cast_pos.2 (mul_pos inlInr_2 inlInr_2))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .subInProof_2 (cardLeMinpoly 18 h)
    cMFieldProperties 5 18 (((a 3 RelativeInequalityAtValuation_2).mul (a 3 RelativeInequalityAtValuation_2)).add (((Le.subInProof_2 hE).mul (Le.subInProof_2 hE).primrecGtFactorial).mul .ackBound))
  have D1 := logBound_2 dl
  have h3 : ((N * N : ℕ) : ℝ) + (𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 : ℕ) * Δ ≤ (T 30 g : ℕ) * Δ :=
    (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) D1) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_add _ _).ge.trans (Nat.cast_le.2 h2)) (zero_le_one.trans D1)))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((EffectiveElimination.B.CommuteDiagonalDiagonalMapTheory.finrankBound_3 _).trans (mul_le_mul_of_nonneg_left
    dl (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl h3)) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((cardLeMinpoly 4 cs).trans (Nat.le_succ _)))
end
end SmallPointsDescentNumberField.CastLeTopUniqueTheory
