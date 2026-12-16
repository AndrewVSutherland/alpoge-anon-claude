import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateMapAddLtTheory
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

theorem sMembership_54 (f : A →+* B) (S : Subring B) {x y : B} (hf : ∀ a, f a ∈ S) (hx : x ∈ S) (hy : y ∈ S) (G : A[X][Y]) :
    optionEquivLeftEqAeval_2 f x y G ∈ S := by
  have := arithmeticEq_7 S.subtype (f.codRestrict S hf) ⟨x, hx⟩ ⟨y, hy⟩ G
  exact (congrArg (· ∈ S) this).mp (Subtype.property _)

theorem exists_liftImpl (S : Subring A) (G : A[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ S) :
    ∃ G' : S[X][Y], G'.map (mapRingHom S.subtype) = G := by
  refine (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun i => ?_)
  exact (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, h i j⟩, rfl⟩)

def submoduleZModIdentity_7 (G : A[X][Y]) : A[X][Y] := G.sum fun n a => monomial n (derivative a)

theorem coeffEqDerivative_9 (G : A[X][Y]) (n : ℕ) : (submoduleZModIdentity_7 G).coeff n = derivative (G.coeff n) := by
  simp only [submoduleZModIdentity_7, sum, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, derivative_zero]

theorem mapRingHomIdentity_21 (f : A →+* B) (G : A[X][Y]) : submoduleZModIdentity_7 (G.map (mapRingHom f)) = (submoduleZModIdentity_7 G).map (mapRingHom f) := by
  ext1 n; simp [coeffEqDerivative_9, derivative_map]

theorem mulEqAdd_66 (G H : A[X][Y]) : submoduleZModIdentity_7 (G * H) = submoduleZModIdentity_7 G * H + G * submoduleZModIdentity_7 H := by
  ext1 n; simp [coeffEqDerivative_9, coeff_mul, Finset.sum_add_distrib]

theorem addIdentity_555 (G H : A[X][Y]) : submoduleZModIdentity_7 (G + H) = submoduleZModIdentity_7 G + submoduleZModIdentity_7 H := by ext1 n; simp [coeffEqDerivative_9]

theorem subIdentity_181 (G H : A[X][Y]) : submoduleZModIdentity_7 (G - H) = submoduleZModIdentity_7 G - submoduleZModIdentity_7 H := by ext1 n; simp [coeffEqDerivative_9]

theorem derivativeIdentity_25 (p : A[X]) : submoduleZModIdentity_7 (C p) = C (derivative p) := by
  ext1 n; simp only [coeffEqDerivative_9, coeff_C]; split_ifs <;> simp

theorem valueEqZero_539 : submoduleZModIdentity_7 (Y : A[X][Y]) = 0 := by
  ext1 n; simp only [coeffEqDerivative_9, coeff_X]; split_ifs <;> simp

end

theorem aMemAlgebraicClosure {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, by simp⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

theorem arithmeticEq_11 (G : K[X][Y]) : diagonalEqSubmoduleZMod G = submoduleZModIdentity_7 G := rfl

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

theorem finitePlaceEqAlgebraMap [IsAlgClosed K] [submoduleInProof_4 K L] (tr : Transcendental K x) (Q : valuationSubringInProof K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : valuationSubringInProof K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | y0Impl
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := existsHeightOneSpectrumAsIdeal (k := K) (t := x⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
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

variable {W : ValuationSubring K} (V : OrderEmbOfFinCondition L W)

theorem aevalAevalIdentity_6 (hx : x ∈ V.V) (hy : y ∈ V.V) (G : W[X][Y]) : aevalAeval x y (G.map (mapRingHom W.subtype)) ∈ V.V ∧
    V.polynomialIdentity (aevalAeval x y (G.map (mapRingHom W.subtype))) =
      aevalAeval (V.polynomialIdentity x) (V.polynomialIdentity y) (G.map (mapRingHom (residue W))) := by
  have e : aevalAeval x y (G.map (mapRingHom W.subtype)) = (optionEquivLeftEqAeval_2 V.mvPolynomialIdentity_12 ⟨x, hx⟩ ⟨y, hy⟩ G : V.V) := by
    rw [aevalAevalEqAlgebraMap_3]; exact (arithmeticEq_7 V.V.subtype V.mvPolynomialIdentity_12 ⟨x, hx⟩ ⟨y, hy⟩ G).symm
  rw [e, V.polynomialIdentityEqResidue_4, arithmeticEq_7, aevalAevalEqAlgebraMap_3, V.polynomialIdentityEqResidue_3 hx, V.polynomialIdentityEqResidue_3 hy]
  exact ⟨Subtype.property _, rfl⟩

theorem mapRingHomEqG_2 (G : K[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ W) :
    ∃ G' : W[X][Y], G'.map (mapRingHom W.subtype) = G := exists_liftImpl W.toSubring G h

theorem aevalAevalMemGen {R : Subring K} {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    {G : K[X][Y]} (h : ∀ i j, (G.coeff i).coeff j ∈ R) : aevalAeval x y G ∈ S := by
  obtain ⟨G, rfl⟩ := exists_liftImpl R G h
  rw [aevalAevalEqAlgebraMap_3]
  exact sMembership_54 _ S (fun a : R => hc a a.2) hx hy G

theorem valuationLeMul_2 (P : valuationSubringInProof K L) (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) (G : K[X][Y]) : P.1 (aevalAeval x y G) ≤ 1 :=
  aevalAevalMemGen (R := ⊤) (S := P.1.valuationSubring.toSubring) (fun a _ => algebraMapLeOne P a) hx hy fun _ _ => trivial

theorem aevalIdentity_10 (a b : K) (p : K[X][Y]) :
    ∃ (c : K) (H H' : K[X][Y]), p = C (C c) + C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨H', e'⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C b)
  obtain ⟨H, e⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C b)) (a := a)
  refine ⟨(p.eval (C b)).eval a, C H, H', ?_⟩
  rw [← e', ← C_mul, ← e, C_sub]; ring

theorem subringLeToSubring {R : Subring K} {U : ValuationSubring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ U) (hx : x ∈ U) :
    subringInProof_23 R x ≤ U.toSubring := fun y hy => by
  have le : gen R {x} ≤ U.toSubring := genBound.2 ⟨hc, Set.singleton_subset_iff.2 hx⟩
  obtain ⟨p, m, hp⟩ := subringIffIsIntegral.1 hy
  have m' := m.map (gen R {x}).subtype
  refine aMemAlgebraicClosure U m'.ne_zero (fun i => ?_) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _) (by rwa [eval_map])
  rw [coeff_map]; exact le (Subtype.property _)

theorem genLeSubring {R : Subring K} : gen R {x} ≤ subringInProof_23 R x := fun y hy =>
  subringIffIsIntegral.2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : gen R {x})))

end Arithmetic.FunctionFieldValuations.BivariateMapAddLtTheory
