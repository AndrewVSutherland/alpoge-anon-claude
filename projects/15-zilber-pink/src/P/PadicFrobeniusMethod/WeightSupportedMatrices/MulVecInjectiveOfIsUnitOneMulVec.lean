import P.PadicFrobeniusMethod.WeightSupportedMatrices.Chart

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.hMap_17
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.L PureShimura.PowerSeriesExpansions.Q Filter Topology
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open Lie (IsUnitCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : submoduleInProof_7} {E : frameInProof s D} {q c : FlipCondition s.s.N ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ} {Z a z : MatrixMvPolynomialCondition s.s.N ℂ} {Λ : ChevalleyGroups.LtImpl s.l}
  {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ} {N M : ℕ} {θ : FlipCondition D.n ℚ} {K : IntermediateField ℚ ℂ} {g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N} {ξ : g.R →+* ℂ}

theorem mulEqDiagonal_2 {n : ℕ} {A B : FlipCondition n ℚ} (h : B ∈ Algebra.adjoin ℚ {A}) {l r : ℚ} (k : ∀ a, A *ᵥ a = l • a → B *ᵥ a = r • a)
    (o : Fin n → ∃ a ≠ 0, A *ᵥ a = l • a) {F : Type} [Field F] [CharZero F] {m : ℕ} {E : Matrix (Fin m) (Fin n) F} {A' : FlipCondition m F}
    (c : ∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) {a} (e : A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a) : E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
  obtain ⟨r', h⟩ : ∃ r : ℚ, ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (E : Matrix (Fin m) (Fin n) F) (A' : FlipCondition m F),
      (∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) → ∀ a, A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a → E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
    clear k
    induction h using Algebra.adjoin_induction with
    | mem x e => exact ⟨l, fun F _ _ m E A' c a h => by rw [show x = A from e, c, h]⟩
    | algebraMap r => exact ⟨r, fun F _ _ m E A' c a h => by
        rw [← mulVec_smul, algebraMap_eq_diagonal, diagonal_map Rat.cast_zero]
        exact congrArg _ (funext fun i => mulVec_diagonal _ _ i)⟩
    | add x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r + r', fun F _ _ m E A' c a h => by
        rw [Matrix.map_add _ Rat.cast_add, add_mulVec, mulVec_add, u F m E A' c a h, v F m E A' c a h, Rat.cast_add, add_smul]⟩
    | mul x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r * r', fun F _ _ m E A' c a h => by
        have v := v F m E A' c a h
        rw [show (x * y).map Rat.cast = x.map Rat.cast * y.map Rat.cast from Matrix.map_mul (f := Rat.castHom F), ← mulVec_mulVec,
          u F m E A' c _ (by rw [v, mulVec_smul, h, smul_comm]), v, smul_smul, Rat.cast_mul]⟩
  obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · rw [← mulVec_smul]; exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨b, b0Impl, u⟩ := o i
  have := h ℚ n 1 A (fun a => by rw [one_mulVec, one_mulVec]; rfl) b (by rwa [one_mulVec])
  rw [one_mulVec, one_mulVec] at this
  exact smul_left_injective ℚ b0Impl (this.symm.trans (k b u)) ▸ h F m E A' c a e
theorem subIff_2 (F : Type) [Field F] [CharZero F] (t : MatrixMvPolynomialCondition D.n ℤ) : (ad D.L ℚ (zeroLocusGt t)).map Rat.cast = ad D.L F fun i => t i := by
  ext; simp [ad, Matrix.sum_apply, zeroLocusGt]
theorem polynomialNeEval (G : GeneralPositionImpl D U t y) : ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := by
  rw [mulVecDotProductEq, neg_eq_zero, show isAdicCompleteIdeal (zeroLocusGt t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← subIff_2]
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ G.1.2.2
  rintro _ ⟨b, m, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec _ b i).symm.trans (by rw [G.2.2.1 b m]; simp)
theorem overEqLift (p : matrixInProof_9 s E 0 y) (h : q * E = c * E) : q = c := by
  obtain ⟨S, u⟩ := (matrixMvPolynomial_5.1 p).2.1
  exact Matrix.ext_of_mulVec_single fun i => by rw [← u.mvPolynomialSubring (Pi.single i 1), mulVec_mulVec, h, ← mulVec_mulVec]
theorem polynomialMvPolynomial (T : intermediateFieldInProof D t θ M) (p : matrixInProof_9 s E 0 y) (h : ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0) : algebraicIndependentEqZero θ y = y ∧ ∃ c, IsUnitCondition s.H.L c ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ c ∧
    E * idealEqFinrank θ = c * E ∧ ∀ z, ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ↔ (c - 1) *ᵥ z = 0 := by
  obtain ⟨k1Impl, k2Impl⟩ := T.2.2 1 one_pos
  rw [pow_one] at k1Impl k2Impl
  have o : Fin D.n → ∃ a ≠ 0, ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0 := fun i => (eq_or_ne (zeroLocusGt t) 0).elim
    (fun e => ⟨Pi.single i 1, by simp, by rw [e, valueEqZero, zero_mulVec]⟩) fun e => ⟨_, e, valueEqZero_5 _⟩
  have e1 := @mulEqDiagonal_2 _ _ _ T.2.1 0 1 (fun a => by simpa using (k2Impl a).2) (by simpa using o)
  have e2 := @mulEqDiagonal_2 _ _ _ k1Impl 1 0 (fun a => by simpa using (k2Impl a).1) (by simpa [k2Impl] using o)
  have f : algebraicIndependentEqZero θ y = y := by
    simpa [algebraicIndependentEqZero] using e1 (E := 1) (a := y) (fun a => (one_mulVec _).trans (congrArg _ (one_mulVec a).symm)) (by
      rw [mulVecDotProductEq, neg_eq_zero, show isAdicCompleteIdeal (zeroLocusGt t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← subIff_2] at h
      simpa using h)
  have f' : algebraicIndependentEqZero θ⁻¹ y = y := by rw [← f, ← mulIdentity_6, mulEqOne_2 T.1, adjoinIff, f]
  obtain ⟨c, c1, c2, c3Impl⟩ := lieEqMul p (f' ▸ matrixInProof_273 (E' := E * idealEqFinrank θ) p (addIff T.1) (by
    rw [Matrix.mul_assoc, ← PureShimura.PadicFrobenius.K.castEqMatrix, mulEqOne_3 T.1, PureShimura.PadicFrobenius.K.singleIdentity_4, Matrix.mul_one]))
  obtain ⟨S, u⟩ := (matrixMvPolynomial_5.1 p).2.1
  refine ⟨f, c, c1, c2, c3Impl, fun z => ?_⟩
  rw [← u.mvPolynomialSubring z, sub_mulVec, sub_eq_zero, one_mulVec]
  have ofNatCond : ∀ a, E *ᵥ idealEqFinrank θ *ᵥ a = c *ᵥ E *ᵥ a := fun a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) c3Impl).trans (mulVec_mulVec _ _ _).symm)
  exact ⟨fun b => (ofNatCond _).symm.trans ((e1 (fun a => subIff_2 ℂ t ▸ u.singleIdentity _ a) (b.trans (by simp))).trans (by simp)), fun b =>
    (u.singleIdentity _ _).symm.trans (subIff_2 ℂ t ▸ (e2 ofNatCond (b.trans (by simp))).trans (by simp))⟩
theorem constantCoeffIff (A : GeneralPositionMatrixCondition_2 s U t y Λ (q * E)) (u : IsUnitCondition s.H.L q) : z ∈ E.mulVec '' subInProof_11 D U t y ↔ q *ᵥ z ∈ continuousLinearMapProj_3 s Λ := by
  rw [← A.2.2]
  exact exists_congr fun b => and_congr_right fun _ => by rw [← mulVec_mulVec, (mulVec_injective_of_isUnit u.1).eq_iff]
theorem mulVecIff (gt : FrameSubmoduleCondition_2) (A : GeneralPositionMatrixCondition_2 s U t y Λ (q * E)) (u : IsUnitCondition s.H.L q) : z ∈ E.mulVec '' subInProof_11 D U t y ↔
    ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ∧ Tn s Λ (q *ᵥ z) := by
  rw [constantCoeffIff A u, gt D s U t y Λ _ A, ← mulVec_mulVec, ← MvPolynomialIsHomogeneousCondition.colIdentity u.2, (mulVec_injective_of_isUnit u.1).eq_iff' (mulVec_zero q)]
theorem matrixInProof_248 (h : g.subringInProof_3 ξ y E) : matrixInProof_9 s E 0 y := ⟨(g.fr _ _ _ h).1, by rw [neg_zero, valueNeZero_15, Matrix.one_mul]; exact (g.fr _ _ _ h).2.1⟩
theorem b3Impl (C : D.BaseBaseIsAlgebraicYData) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem modelMulZeroNe (h : g.subringInProof_3 ξ y E) : C.θ 3 y g.i ≠ 0 ∧ ∀ j, ξ (g.f j) = C.θ 3 y j / C.θ 3 y g.i :=
  have k := g.fr _ _ _ h
  have n : C.θ 3 y g.i ≠ 0 := fun e => (b3Impl C).model.ne y k.1 (funext fun j => by rw [← k.2.2.1 j, e, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n (k.2.2.1 j)⟩
theorem coeffGt (h : IsUnitCondition s.H.L q) : DerivationSubmoduleDiagonalCondition s.H ⊤ q := ⟨h, fun _ _ _ => trivial⟩

end PureShimura.PowerSeriesExpansions.hMap_17
