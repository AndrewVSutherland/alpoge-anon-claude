import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateMapMapRingHomEvalEvalTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def optionEquivLeftEqAeval_2 (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem arithmeticEq_7 (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (optionEquivLeftEqAeval_2 f x y G) = optionEquivLeftEqAeval_2 (g.comp f) (g x) (g y) G := by
  have : g.comp (optionEquivLeftEqAeval_2 f x y) = optionEquivLeftEqAeval_2 (g.comp f) (g x) (g y) := by ext <;> simp [optionEquivLeftEqAeval_2]
  exact congr($this G)

theorem mapRingHomIdentity_14 (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    optionEquivLeftEqAeval_2 g x y (G.map (mapRingHom f)) = optionEquivLeftEqAeval_2 (g.comp f) x y G := by
  have : (optionEquivLeftEqAeval_2 g x y).comp (mapRingHom (mapRingHom f)) = optionEquivLeftEqAeval_2 (g.comp f) x y := by ext <;> simp [optionEquivLeftEqAeval_2]
  exact congr($this G)

theorem aevalAevalEqAlgebraMap_4 [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = optionEquivLeftEqAeval_2 (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = optionEquivLeftEqAeval_2 (algebraMap A B) x y := by ext <;> simp [optionEquivLeftEqAeval_2]
  exact congr($this G)

theorem aevalAevalEqAlgebraMap_3 [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = optionEquivLeftEqAeval_2 ((algebraMap B B').comp f) x y G := by rw [aevalAevalEqAlgebraMap_4, mapRingHomIdentity_14]

theorem aevalAevalEqAeval_2 [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [aevalAevalEqAlgebraMap_4, eval_map]; rfl

end

theorem aMemAlgebraicClosure {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, (coeff_mul_C _ _ _).symm⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

def toInrInlCondition_2 (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem algebraMapEqAeval_10 (p : K[X]) : algebraMap K⟮x⟯ L (toInrInlCondition_2 x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem injectiveInProof_146 (h : Transcendental K x) : Function.Injective (toInrInlCondition_2 (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← algebraMapEqAeval_10, ← algebraMapEqAeval_10, e])

theorem aevalEqAevalAeval_2 (G : K[X][Y]) : aeval y (G.map (toInrInlCondition_2 x)) = aevalAeval x y G := by
  rw [aevalAevalEqAeval_2, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext algebraMapEqAeval_10

theorem adjoinIdentity_3 (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem finrankBound_9 (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (toInrInlCondition_2 x) ≠ 0 := (Polynomial.map_ne_zero_iff (injectiveInProof_146 tr)).2 h0
  have r : aeval y (p.map (toInrInlCondition_2 x)) = 0 := by rw [aevalEqAevalAeval_2, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← adjoinIdentity_3 top, adjoin.finrank i, ← natDegree_map_eq_of_injective (injectiveInProof_146 tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem gDvdP (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ finrankBound_9 top tr n r)

theorem coeffNeBinaryPolynomial [IsAlgClosed K] [submoduleInProof_4 K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := algebraMapEqAeval_3 tr
  have := finiteDimensionalInProof tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [aevalAevalEqAeval_2, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem transcendentalInProof_9 (tr : Transcendental K x) : Transcendental K x⁻¹ := fun h => tr (IsAlgebraic.inv_iff.1 h)

theorem finitePlaceEqAlgebraMap [IsAlgClosed K] [submoduleInProof_4 K L] (tr : Transcendental K x) (Q : valuationSubringInProof K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : valuationSubringInProof K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | y0Impl
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := existsHeightOneSpectrumAsIdeal (transcendentalInProof_9 tr) 0
  have ho' : 1 < o.1 x := by
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (tNeZero tr))] at ho; exact ho
  obtain ⟨N, -, hN⟩ := degreeEqWithZero (k := K) (F := L)
  set D : Dv K L := (N + (natDegreeBound K y)⁻.degree) • mvPolynomialEqAeval o - (natDegreeBound K y)⁻
  have hD : ∀ P : valuationSubringInProof K L, P.1 x ≤ 1 → D P = - (P.valuationIdentity y)⁻ := fun P hP => by
    have : o ≠ P := fun e => ho'.not_ge (e ▸ hP)
    simp [D, this, negPart_def, valuationIdentityIdentity_3]
  obtain ⟨w, hw, e⟩ := hN D (by simp [D]) Q
  refine ⟨w, by rw [e, hD Q hx, negPart_eq_zero.2 ((Q.vAddIffValuation y).2 hy)]; rfl, fun P hP => ?_⟩
  have := withZeroIff.1 hw P
  rw [hD P hP] at this
  refine ⟨this.trans ?_, ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp
  · rw [map_mul, P.subtypeIdentity y0Impl]
    refine (mul_le_mul_left this _).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, negPart_def]
    omega

end Arithmetic.FunctionFieldValuations.BivariateMapMapRingHomEvalEvalTheory
