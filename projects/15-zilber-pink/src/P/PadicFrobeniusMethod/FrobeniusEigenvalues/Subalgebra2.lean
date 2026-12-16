import Mathlib
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv subringInProof natDegreeBound)
open Top.TopAdjoinIUnionTheory
open Top (dualNumber)
open PadicFrobenius (DetTopCondition_2 DetTopCondition)


theorem aevalIdentity_635 {m : ℕ} {A : FlipCondition m ℂ} {z : MatrixMvPolynomialCondition m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (Q : ℚ[X]) :
    aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem powLtOne_10 {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) {t s : ℂ} (ht : v.ν t ≤ 1) (hs : v.ν s ≤ 1) (h : v.ν (t - s) < 1) (m : ℕ) :
    v.ν (t ^ m - s ^ m) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) = t * (t ^ m - s ^ m) + (t - s) * s ^ m := by ring
    rw [e]
    refine addStrictBound v.sumLeMul ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.ν.nonneg _) ht).trans_lt ih
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.ν.nonneg _) (pow_le_one₀ (v.ν.nonneg _) hs)).trans_lt h

theorem powIdentity_890 {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (f : ℕ) (a : ℂ) (ha : v.ν a ≤ 1) :
    v.ν ((v.σ ^ f) a - a ^ p ^ f) < 1 ∧ v.ν ((v.σ ^ f) a) = v.ν a := by
  induction f with
  | zero => exact ⟨by simp, rfl⟩
  | succ f ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (v.σ ^ (f + 1)) a = v.σ ((v.σ ^ f) a) := by rw [pow_succ']; rfl
    have t1 : v.ν ((v.σ ^ f) a) ≤ 1 := h2 ▸ ha
    have s1 : v.ν (a ^ p ^ f) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.ν.nonneg _) ha
    refine ⟨?_, by rw [e, (v.fr _).1, h2]⟩
    have e2 : (v.σ ^ (f + 1)) a - a ^ p ^ (f + 1) =
        (v.σ ((v.σ ^ f) a) - ((v.σ ^ f) a) ^ p) + (((v.σ ^ f) a) ^ p - (a ^ p ^ f) ^ p) := by
      rw [e, pow_succ, pow_mul]; ring
    rw [e2]
    exact addStrictBound v.sumLeMul ((v.fr _).2 t1) (powLtOne_10 v t1 s1 h1 p)

theorem pairIdentityPowIdentity {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) {f : ℕ} (pairIdentity : 0 < f) : IsAlgebraicCoprimeCondition v f (v.σ ^ f) :=
  ⟨pairIdentity, fun a _ ha => (powIdentity_890 v f a ha).1⟩


theorem aevalIdentity_654 {K : Type} [Field K] [Algebra K ℂ] {m : ℕ} {A : FlipCondition m ℂ} {z : MatrixMvPolynomialCondition m ℂ} {b : ℂ} (h : A *ᵥ z = b • z)
    (Q : K[X]) : aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem matrixEqAeval_12 {m : ℕ} (M : FlipCondition m ℚ) (Q : ℚ[X]) : matrixInProof_3.idealEqFinrank (aeval M Q) = aeval (matrixInProof_3.idealEqFinrank M) Q := by
  have h : ∀ N : FlipCondition m ℚ, matrixInProof_3.idealEqFinrank N = (Algebra.ofId ℚ ℂ).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ ℂ) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem zNeMatrix {m : ℕ} (δ₀ : FlipCondition m ℚ) {b : ℂ} (hb : b ∈ rtImpl δ₀) : ∃ z : MatrixMvPolynomialCondition m ℂ, z ≠ 0 ∧ matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = b • z := by
  have hm : aeval b (minpoly ℚ δ₀) = 0 := (mem_rootSet.1 hb).2
  have hc : aeval b (charpoly δ₀) = 0 := by
    obtain ⟨r, hr⟩ := Matrix.minpoly_dvd_charpoly δ₀
    rw [hr, map_mul, hm, zero_mul]
  have e1 : δ₀.map (algebraMap ℚ ℂ) = matrixInProof_3.idealEqFinrank δ₀ := Matrix.ext fun i j => eq_ratCast (algebraMap ℚ ℂ) (δ₀ i j)
  have : (scalar (Fin m) b - matrixInProof_3.idealEqFinrank δ₀).det = 0 := by
    rw [← eval_charpoly, ← e1, Matrix.charpoly_map, ← hc, aeval_def, eval_map]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  refine ⟨z, hz, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem smulApplySmulEqMulEq_14 {n : ℕ} (L : LieLattice n) {R : Type} [CommRing R] (r : R) (v : MatrixMvPolynomialCondition n R) :
    ad L R (r • v) = r • ad L R v := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem comapIdentityEqOfReal_3 (D : Dt) (x : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℂ (comapIdentity x) = (ad D.L ℝ x).map Complex.ofReal := by
  ext i j
  simp [ad, comapIdentity, Matrix.sum_apply, Matrix.map_apply]

theorem matrixEqX_4 (D : Dt) {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ submoduleInProof_2 𝔱) {δ : FlipCondition D.n ℚ} (h : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    matrixInProof_4 δ *ᵥ x = x := by
  have e : ∀ a, matrixInProof_4 δ *ᵥ isAdicCompleteIdeal a = isAdicCompleteIdeal (δ *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm
  have : Submodule.span ℝ (isAdicCompleteIdeal '' (𝔱 : Set (MatrixMvPolynomialCondition D.n ℚ))) ≤ LinearMap.eqLocus (matrixInProof_4 δ).mulVecLin LinearMap.id :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg isAdicCompleteIdeal (h a ha))))
  exact LinearMap.mem_eqLocus.1 (this hx)

theorem subDepSInfLe_2 (D : Dt) {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (h : PadicFrobenius.DetTopCondition_2 D 𝔱 x) : D.FiniteDimensionalStarCondition x := by
  have le : D.subDep x ≤ 𝔱 := sInf_le ⟨h.1.2.1, h.1.2.2⟩
  refine ⟨h.1.1, Submodule.span_eq_bot.2 ?_⟩
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact (h.2 b).1 (le hb) a (le ha)

def intermediateFieldInProof_94 (τ : valuationSubringArithmeticAction) : IntermediateField ℚ ℂ where
  carrier := {a | τ a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := (subringMonomial τ).commutes r
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem submoduleMatrixIffIntermediate {k : dualNumber} {τ : valuationSubringArithmeticAction} : submoduleMatrix_2 k τ ↔ k ≤ intermediateFieldInProof_94 τ := ⟨fun h _ m => h _ m, fun h a m => h m⟩

theorem minpolyLeM {m : ℕ} (δ₀ : FlipCondition m ℚ) : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by
    rw [natDegree_map]
    exact (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly δ₀) (Matrix.charpoly_monic δ₀).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim δ₀).trans (Fintype.card_fin m)).le))

theorem submoduleMatrixIntermediateField_2 {m : ℕ} (δ₀ : FlipCondition m ℚ) (σ : valuationSubringArithmeticAction) : submoduleMatrix_2 (IntermediateField.adjoin ℚ (rtImpl δ₀)) (σ ^ m.factorial) := by
  refine submoduleMatrixIffIntermediate.2 (IntermediateField.adjoin_le_iff.2 fun b hb => ?_)
  have hS : ∀ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset, σ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset := fun a ha => by
    have h1 : a ∈ (minpoly ℚ δ₀).rootSet ℂ := by rw [rootSet_def]; exact_mod_cast ha
    have := onePointSubfield_5 σ h1
    rw [rootSet_def] at this; exact_mod_cast this
  have hb' : b ∈ (minpoly ℚ δ₀).rootSet ℂ := hb
  rw [rootSet_def] at hb'
  exact mapsToIdentity (minpolyLeM δ₀) hS (by exact_mod_cast hb')


abbrev minpolyAroots {m : ℕ} (δ₀ : FlipCondition m ℚ) : Finset ℂ := ((minpoly ℚ δ₀).aroots ℂ).toFinset

theorem minpolyArootsIff {m : ℕ} {δ₀ : FlipCondition m ℚ} {b : ℂ} : b ∈ minpolyAroots δ₀ ↔ b ∈ rtImpl δ₀ := by
  show _ ↔ b ∈ (minpoly ℚ δ₀).rootSet ℂ
  rw [rootSet_def]; exact_mod_cast Iff.rfl

def minpolyArootsPolynomial {m : ℕ} (δ₀ : FlipCondition m ℚ) (Q : ℚ[X]) : ℂ[X] := ∏ b ∈ minpolyAroots δ₀, (Polynomial.X - C (aeval b Q))

theorem aevalEqZero_188 {m : ℕ} (δ₀ : FlipCondition m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X]) :
    aeval (matrixInProof_3.idealEqFinrank (aeval δ₀ Q)) (minpolyArootsPolynomial δ₀ Q) = 0 := by
  set A := matrixInProof_3.idealEqFinrank δ₀
  set matrixInProof_8 := (minpoly ℚ δ₀).map (algebraMap ℚ ℂ)
  have hA : aeval A matrixInProof_8 = 0 := by
    rw [aeval_map_algebraMap, ← matrixEqAeval_12, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero
  have mon : matrixInProof_8.Monic := (minpoly.monic (Matrix.isIntegral δ₀)).map _
  have nd : matrixInProof_8.roots.Nodup := nodup_roots (hs.map)
  have e : matrixInProof_8 = ∏ b ∈ minpolyAroots δ₀, (Polynomial.X - C b) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd]
    exact (IsAlgClosed.splits matrixInProof_8).eq_prod_roots_of_monic mon
  have natDegreeBound : matrixInProof_8 ∣ (minpolyArootsPolynomial δ₀ Q).comp (Q.map (algebraMap ℚ ℂ)) := by
    rw [e]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _)
      fun b hb => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_comp, minpolyArootsPolynomial, eval_prod]
    refine Finset.prod_eq_zero hb ?_
    rw [eval_sub, eval_X, eval_C, eval_map_algebraMap, sub_self]
  obtain ⟨r, hr⟩ := natDegreeBound
  rw [matrixEqAeval_12, ← aeval_map_algebraMap ℂ (matrixInProof_3.idealEqFinrank δ₀) Q, ← aeval_comp, hr, map_mul, hA, zero_mul]

theorem aevalNeZero_26 {m : ℕ} (δ₀ : FlipCondition m ℚ) (hs : (minpoly ℚ δ₀).Separable) (P : ℚ[X])
    (h : ∀ b ∈ rtImpl δ₀, aeval b P ≠ 0) : (aeval δ₀ P).det ≠ 0 := by
  intro hd
  have : (matrixInProof_3.idealEqFinrank (aeval δ₀ P)).det = 0 := by
    rw [show matrixInProof_3.idealEqFinrank (aeval δ₀ P) = (Rat.castHom ℂ).mapMatrix (aeval δ₀ P) from rfl, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  have e2 := aevalIdentity_654 (K := ℂ) (show matrixInProof_3.idealEqFinrank (aeval δ₀ P) *ᵥ z = (0 : ℂ) • z by rw [e, zero_smul]) (minpolyArootsPolynomial δ₀ P)
  rw [aevalEqZero_188 δ₀ hs P, zero_mulVec] at e2
  have e3Impl : aeval (0 : ℂ) (minpolyArootsPolynomial δ₀ P) = 0 := by
    by_contra ne
    exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))
  rw [coe_aeval_eq_eval, minpolyArootsPolynomial, eval_prod, Finset.prod_eq_zero_iff] at e3Impl
  obtain ⟨b, hb, e4⟩ := e3Impl
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at e4
  exact h b (minpolyArootsIff.1 hb) e4


theorem polynomialMapProdEq {m : ℕ} (δ₀ : FlipCondition m ℚ) (Q : ℚ[X]) (σ : valuationSubringArithmeticAction) : (minpolyArootsPolynomial δ₀ Q).map (σ : ℂ →+* ℂ) = minpolyArootsPolynomial δ₀ Q := by
  rw [minpolyArootsPolynomial, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_bij' (fun b _ => σ b) (fun b _ => σ.symm b) (fun b hb => ?_) (fun b hb => ?_)
    (fun b _ => σ.symm_apply_apply b) (fun b _ => σ.apply_symm_apply b) (fun b _ => ?_)
  · exact minpolyArootsIff.2 (onePointSubfield_5 σ (minpolyArootsIff.1 hb))
  · exact minpolyArootsIff.2 (onePointSubfield_5 σ.symm (minpolyArootsIff.1 hb))
  · show Polynomial.X - C (σ (aeval b Q)) = Polynomial.X - C (aeval (σ b) Q)
    rw [polynomialIdentity_3]

theorem cIdentity_67 {c : ℂ} (h1 : ∃ r : ℚ, (r : ℂ) = c) (h2 : IsIntegral ℤ c) : ∃ y : ℤ, (y : ℂ) = c := by
  obtain ⟨r, rfl⟩ := h1
  have : IsIntegral ℤ r := (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.cast_injective)).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, by rw [← hy]; simp⟩

theorem isIntegralAeval_2 {m : ℕ} (δ₀ : FlipCondition m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X])
    (h : ∀ b ∈ rtImpl δ₀, IsIntegral ℤ (aeval b Q)) : IsIntegral ℤ (aeval δ₀ Q) := by
  set G := minpolyArootsPolynomial δ₀ Q
  have mon : G.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
  have mulMemToSubring : ∀ n, IsIntegral ℤ (G.coeff n) := by
    have : G ∈ Polynomial.liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
      refine Subring.prod_mem _ fun b hb => Subring.sub_mem _ ?_ ?_
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (C_mem_lifts (integralClosure ℤ ℂ).toSubring.subtype (⟨aeval b Q, h b (minpolyArootsIff.1 hb)⟩ : (integralClosure ℤ ℂ).toSubring))
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((Polynomial.lifts_iff_liftsRing _ _).2 this) n
    rw [← hy]; exact y.2
  have impInProof_6 : ∀ n, ∃ r : ℚ, (r : ℂ) = G.coeff n := fun n => by
    have := sumCongrDotProductSmulEq ⊥ (a := G.coeff n) fun σ _ => by
      have e := congrArg (coeff · n) (polynomialMapProdEq δ₀ Q σ)
      simp only [coeff_map] at e
      exact e
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 this
    exact ⟨r, (eq_ratCast (algebraMap ℚ ℂ) r).symm.trans hr⟩
  have natDegreeEqQ : G ∈ Polynomial.lifts (Int.castRingHom ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨y, hy⟩ := cIdentity_67 (impInProof_6 n) (mulMemToSubring n)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨H, hH, -, MvPolynomialIsHomogeneousCondition⟩ := lifts_and_natDegree_eq_and_monic natDegreeEqQ mon
  refine ⟨H, MvPolynomialIsHomogeneousCondition, ?_⟩
  rw [← aeval_def]
  have inj : Function.Injective (matrixInProof_3.idealEqFinrank : FlipCondition m ℚ → FlipCondition m ℂ) := Matrix.map_injective Rat.cast_injective
  refine inj ?_
  calc matrixInProof_3.idealEqFinrank (aeval (aeval δ₀ Q) H) = matrixInProof_3.idealEqFinrank (aeval (aeval δ₀ Q) (H.map (algebraMap ℤ ℚ))) :=
        congrArg matrixInProof_3.idealEqFinrank (aeval_map_algebraMap ℚ (aeval δ₀ Q) H).symm
    _ = aeval (matrixInProof_3.idealEqFinrank (aeval δ₀ Q)) ((H.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) :=
        (matrixEqAeval_12 _ _).trans (aeval_map_algebraMap ℂ _ _).symm
    _ = aeval (matrixInProof_3.idealEqFinrank (aeval δ₀ Q)) G := by
        rw [Polynomial.map_map, ← hH, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    _ = matrixInProof_3.idealEqFinrank 0 := by rw [aevalEqZero_188 δ₀ hs Q]; exact (Matrix.map_zero _ Rat.cast_zero).symm


theorem rEqZero_12 {p : ℕ} (hp : p.Prime) {r : ℚ}
    (h : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ j : ℕ, ∃ a : ℤ, (p : ℚ) ^ j * r = (M : ℚ) * a) : r = 0 := by
  obtain ⟨j, a0, h0⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨M, hM1, hM⟩ := Nat.exists_infinite_primes (a0.natAbs + p + 1)
  have isRelPrimeBind : M.Coprime p := (Nat.coprime_primes hM hp).2 (by omega)
  obtain ⟨i, a, h1⟩ := h M hM.pos isRelPrimeBind
  have h0Impl : (a0 : ℚ) = (p : ℚ) ^ j * r := by rw [h0]; push_cast; ring
  have e : (p : ℤ) ^ i * a0 = M * ((p : ℤ) ^ j * a) := by
    have : ((p : ℚ) ^ i * a0 : ℚ) = M * ((p : ℚ) ^ j * a) := by
      calc (p : ℚ) ^ i * a0 = (p : ℚ) ^ j * ((p : ℚ) ^ i * r) := by rw [h0Impl]; ring
        _ = M * ((p : ℚ) ^ j * a) := by rw [h1]; ring
    exact_mod_cast this
  have natDegreeBound : (M : ℤ) ∣ a0 := by
    have c : IsCoprime (M : ℤ) ((p : ℤ) ^ i) := by
      have := Nat.isCoprime_iff_coprime.2 (isRelPrimeBind.pow_right i); push_cast at this; exact this
    exact c.dvd_of_dvd_mul_left ⟨_, e⟩
  have hGcdDvdLeftIdentity : a0 = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero natDegreeBound ne
    simp at this; omega
  rw [hGcdDvdLeftIdentity, Int.cast_zero] at h0Impl
  exact (mul_eq_zero.1 h0Impl.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem xEqZero_56 {n p : ℕ} (hp : p.Prime) {X : FlipCondition n ℚ} (h : ∀ M, 0 < M → M.Coprime p → Eqv p M X 0) : X = 0 := by
  ext i k
  refine rEqZero_12 hp fun M M0 countableMvPolynomial => ?_
  obtain ⟨j, A, e⟩ := h M M0 countableMvPolynomial
  refine ⟨j, A i k, ?_⟩
  have := congrFun (congrFun e i) k
  simpa [isAlgebraicIff] using this

theorem eqvInProof_40 {n p M : ℕ} {X Y : FlipCondition n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X + Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, B, eB⟩ := hY
  refine ⟨i + j, (p : ℤ) ^ j • A + (p : ℤ) ^ i • B, ?_⟩
  rw [sub_zero] at eA eB ⊢
  simp only [isAlgebraicIff] at *
  ext a b
  have e1 := congrFun (congrFun eA a) b
  have e2 := congrFun (congrFun eB a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at e1 e2 ⊢
  push_cast
  rw [pow_add]
  linear_combination (p : ℚ) ^ j * e1 + (p : ℚ) ^ i * e2

def FlipConditionCondition_5 {n : ℕ} (p : ℕ) (Y : FlipCondition n ℚ) : Prop := ∃ j : ℕ, ∃ Z : FlipCondition n ℤ, (p : ℚ) ^ j • Y = isAlgebraicIff Z

theorem eqvInProof_46 {n p M : ℕ} {X Y : FlipCondition n ℚ} (hX : Eqv p M X 0) (hY : FlipConditionCondition_5 p Y) :
    Eqv p M (Y * X) 0 ∧ Eqv p M (X * Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, Z, eZ⟩ := hY
  rw [sub_zero] at eA
  have hz : ∀ B C : FlipCondition n ℤ, isAlgebraicIff (B * C) = isAlgebraicIff B * isAlgebraicIff C := fun B C => (Int.castRingHom ℚ).mapMatrix.map_mul B C
  refine ⟨⟨j + i, Z * A, ?_⟩, ⟨i + j, A * Z, ?_⟩⟩
  · calc (p : ℚ) ^ (j + i) • (Y * X - 0) = ((p : ℚ) ^ j • Y) * ((p : ℚ) ^ i • X) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = isAlgebraicIff Z * ((M : ℚ) • isAlgebraicIff A) := by rw [eZ, eA]
      _ = (M : ℚ) • isAlgebraicIff (Z * A) := by rw [hz, mul_smul_comm]
  · calc (p : ℚ) ^ (i + j) • (X * Y - 0) = ((p : ℚ) ^ i • X) * ((p : ℚ) ^ j • Y) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = ((M : ℚ) • isAlgebraicIff A) * isAlgebraicIff Z := by rw [eA, eZ]
      _ = (M : ℚ) • isAlgebraicIff (A * Z) := by rw [hz, smul_mul_assoc]


theorem addIdentity_712 {n : ℕ} (L : LieLattice n) {R : Type} [CommRing R] (v w : MatrixMvPolynomialCondition n R) :
    ad L R (v + w) = ad L R v + ad L R w := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem matrixMapApplyEq_8 {n : ℕ} (L : LieLattice n) (b : MatrixMvPolynomialCondition n ℤ) : ad L ℚ (zeroLocusGt b) = isAlgebraicIff (ad L ℤ b) := by
  ext i j
  simp only [ad, zeroLocusGt, isAlgebraicIff, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem ringHomMapMulVecEq_3 {n : ℕ} (U : FlipCondition n ℤ) (b : MatrixMvPolynomialCondition n ℤ) : isAlgebraicIff U *ᵥ zeroLocusGt b = zeroLocusGt (U *ᵥ b) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) U b i).symm

theorem mulIdentity_1555 {n : ℕ} (B C : FlipCondition n ℤ) : isAlgebraicIff (B * C) = isAlgebraicIff B * isAlgebraicIff C := (Int.castRingHom ℚ).mapMatrix.map_mul B C

theorem existsDenProdPos {n : ℕ} (a : MatrixMvPolynomialCondition n ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a' : MatrixMvPolynomialCondition n ℤ, zeroLocusGt a' = (N : ℚ) • a := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
    fun i => (((∏ i, (a i).den) / (a i).den : ℕ) : ℤ) * (a i).num, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  simp only [zeroLocusGt, Pi.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (a i).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (a i)]
  ring

theorem eqvInProof_35 {n p M : ℕ} {A B : FlipCondition n ℤ} (h : expSym M A B) : Eqv p M (isAlgebraicIff A - isAlgebraicIff B) 0 := by
  choose c hc using fun i j => h i j
  refine ⟨0, Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  simp only [Matrix.sub_apply] at this
  simp [isAlgebraicIff, Matrix.sub_apply]
  exact_mod_cast this

theorem eqvInProof_39 {n p M : ℕ} {X : FlipCondition n ℚ} (h : Eqv p M X 0) : Eqv p M (-X) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, -A, ?_⟩
  rw [sub_zero] at e ⊢
  rw [smul_neg, e]
  ext i k
  simp [isAlgebraicIff]

theorem eqvInProof_44 {n p M : ℕ} {X Y : FlipCondition n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X - Y) 0 := by
  rw [sub_eq_add_neg]; exact eqvInProof_40 hX (eqvInProof_39 hY)

theorem powZeroOneSmul_2 {n p : ℕ} (U : FlipCondition n ℤ) : FlipConditionCondition_5 p (isAlgebraicIff U) := ⟨0, U, by rw [pow_zero, one_smul]⟩

theorem matrixCastOne {n p : ℕ} {δ : FlipCondition n ℚ} {U : FlipCondition n ℤ} (h : Eqv p 1 δ (isAlgebraicIff U)) : FlipConditionCondition_5 p δ := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, A + Matrix.of fun i k => (p : ℤ) ^ j * U i k, ?_⟩
  rw [Nat.cast_one, one_smul, smul_sub, sub_eq_iff_eq_add] at e
  rw [e]
  ext i k
  simp [isAlgebraicIff]

theorem eqvInProof_37 {n : ℕ} (L : LieLattice n) {p M : ℕ} {E : FlipCondition n ℚ} (h : Eqv p M E 0) (b : MatrixMvPolynomialCondition n ℤ) :
    Eqv p M (ad L ℚ (E *ᵥ zeroLocusGt b)) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, ad L ℤ (A *ᵥ b), ?_⟩
  rw [sub_zero] at e ⊢
  rw [← smulApplySmulEqMulEq_14, ← Matrix.smul_mulVec, e, Matrix.smul_mulVec, smulApplySmulEqMulEq_14, ringHomMapMulVecEq_3, matrixMapApplyEq_8]

theorem mulIdentity_516 {n p : ℕ} (hp : p.Prime) (L : LieLattice n) {δ : FlipCondition n ℚ} {u : ℕ → FlipCondition n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (isAlgebraicIff (u M)))
    (hu : ∀ M, 0 < M → ∀ a : MatrixMvPolynomialCondition n ℤ, expSym M (u M * ad L ℤ a) (ad L ℤ (u M *ᵥ a) * u M)) :
    ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ := by
  have cardIdentityEqZero : FlipConditionCondition_5 p δ := matrixCastOne (he 1 one_pos (Nat.coprime_one_left p))
  have hb : ∀ b : MatrixMvPolynomialCondition n ℤ, δ * ad L ℚ (zeroLocusGt b) - ad L ℚ (δ *ᵥ zeroLocusGt b) * δ = 0 := fun b => xEqZero_56 hp fun M M0 countableMvPolynomial => by
    have hE : Eqv p M (δ - isAlgebraicIff (u M)) 0 := by
      obtain ⟨j, A, e⟩ := he M M0 countableMvPolynomial; exact ⟨j, A, by rw [sub_zero]; exact e⟩
    have split : ad L ℚ (δ *ᵥ zeroLocusGt b) = ad L ℚ ((δ - isAlgebraicIff (u M)) *ᵥ zeroLocusGt b) + ad L ℚ (isAlgebraicIff (u M) *ᵥ zeroLocusGt b) := by
      rw [← addIdentity_712, sub_mulVec, sub_add_cancel]
    have key : δ * ad L ℚ (zeroLocusGt b) - ad L ℚ (δ *ᵥ zeroLocusGt b) * δ =
        (isAlgebraicIff (u M) * ad L ℚ (zeroLocusGt b) - ad L ℚ (isAlgebraicIff (u M) *ᵥ zeroLocusGt b) * isAlgebraicIff (u M)) + (δ - isAlgebraicIff (u M)) * ad L ℚ (zeroLocusGt b)
          - ad L ℚ (isAlgebraicIff (u M) *ᵥ zeroLocusGt b) * (δ - isAlgebraicIff (u M)) - ad L ℚ ((δ - isAlgebraicIff (u M)) *ᵥ zeroLocusGt b) * δ := by
      rw [split]; noncomm_ring
    rw [key]
    have t1 : Eqv p M (isAlgebraicIff (u M) * ad L ℚ (zeroLocusGt b) - ad L ℚ (isAlgebraicIff (u M) *ᵥ zeroLocusGt b) * isAlgebraicIff (u M)) 0 := by
      rw [matrixMapApplyEq_8, ringHomMapMulVecEq_3, matrixMapApplyEq_8, ← mulIdentity_1555, ← mulIdentity_1555]
      exact eqvInProof_35 (hu M M0 b)
    refine eqvInProof_44 (eqvInProof_44 (eqvInProof_40 t1 (eqvInProof_46 hE ?_).2) (eqvInProof_46 hE ?_).1)
      (eqvInProof_46 (eqvInProof_37 L hE b) cardIdentityEqZero).2
    · rw [matrixMapApplyEq_8]; exact powZeroOneSmul_2 _
    · rw [ringHomMapMulVecEq_3, matrixMapApplyEq_8]; exact powZeroOneSmul_2 _
  intro a
  obtain ⟨N, inlInr_2, a', ha'⟩ := existsDenProdPos a
  have := hb a'
  rw [ha', smulApplySmulEqMulEq_14, mulVec_smul, smulApplySmulEqMulEq_14, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Nat.cast_ne_zero.2 inlInr_2.ne'))

theorem subEqZeroMatrixEq {n p : ℕ} (hp : p.Prime) {δ : FlipCondition n ℚ} {u : ℕ → FlipCondition n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (isAlgebraicIff (u M))) (b : MatrixMvPolynomialCondition n ℤ)
    (hu : ∀ (M : ℕ) i, 0 < M → (M : ℤ) ∣ (u M *ᵥ b - b) i) : δ *ᵥ zeroLocusGt b = zeroLocusGt b := by
  funext i
  refine sub_eq_zero.1 (rEqZero_12 hp fun M M0 countableMvPolynomial => ?_)
  obtain ⟨j, A, e⟩ := he M M0 countableMvPolynomial
  obtain ⟨w, hw⟩ := hu M i M0
  refine ⟨j, (A *ᵥ b) i + (p : ℤ) ^ j * w, ?_⟩
  have e2 := congrFun (congrArg (· *ᵥ zeroLocusGt b) e) i
  simp only [Matrix.smul_mulVec, sub_mulVec, ringHomMapMulVecEq_3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e2
  have hw' : ((u M *ᵥ b) i : ℚ) - b i = M * w := by exact_mod_cast hw
  simp only [zeroLocusGt] at e2 hw' ⊢
  push_cast
  linear_combination e2 + (p : ℚ) ^ j * hw'


theorem valueEqZero_771 (D : Dt) {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (h : DetTopCondition_2 D 𝔱 x) {t : MatrixMvPolynomialCondition D.n ℚ} (ht : t ∈ 𝔱) :
    ad D.L ℝ x *ᵥ isAdicCompleteIdeal t = 0 := by
  let f : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ :=
    { toFun := fun y => ad D.L ℝ y *ᵥ isAdicCompleteIdeal t
      map_add' := fun y y' => by simp only [addIdentity_712, add_mulVec]
      map_smul' := fun r y => by simp only [smulApplySmulEqMulEq_14, Matrix.smul_mulVec, RingHom.id_apply] }
  have hq : ∀ s : MatrixMvPolynomialCondition D.n ℚ, ad D.L ℝ (isAdicCompleteIdeal s) = (ad D.L ℚ s).map (Rat.cast : ℚ → ℝ) := fun s => by
    ext i j; simp [ad, isAdicCompleteIdeal, Matrix.sum_apply]
  have : Submodule.span ℝ (isAdicCompleteIdeal '' (𝔱 : Set (MatrixMvPolynomialCondition D.n ℚ))) ≤ LinearMap.ker f := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    show ad D.L ℝ (isAdicCompleteIdeal s) *ᵥ isAdicCompleteIdeal t = 0
    rw [hq]
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ s) t i).symm.trans (by rw [(h.2 t).1 ht s hs]; simp))
  exact this h.1.2.2

theorem comapIdentityIdentity_60 (D : Dt) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) : ad D.L ℂ (comapIdentity x) ^ 3 = -ad D.L ℂ (comapIdentity x) := by
  have h := (connectedComponentIn_subset _ _ hx).1
  rw [comapIdentityEqOfReal_3, show (ad D.L ℝ x).map Complex.ofReal = Complex.ofRealHom.mapMatrix (ad D.L ℝ x) from rfl, ← map_pow, h,
    map_neg]

def subalgebraInProof_136 (s : ℂ) : ℤ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem absLeEq (k : ℤ) (hk : |k| ≤ 1) : subalgebraInProof_136 (k : ℂ) = k ∧ subalgebraInProof_136 (-(k : ℂ)) = -k := by
  have := abs_le.1 hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [subalgebraInProof_136]

theorem oneBound_140 (s : ℂ) : |subalgebraInProof_136 s| ≤ 1 := by
  unfold subalgebraInProof_136; split_ifs <;> norm_num

theorem starRingEndIdentity_22 {t : ℂ} (h : t ^ 3 = -t) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ℂ) = Complex.I * t ∧ starRingEnd ℂ t = -t := by
  have : t * (t - Complex.I) * (t + Complex.I) = 0 := by linear_combination h - t * Complex.I_sq
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨0, by norm_num, by simp [h2], by simp [h2]⟩
    · rw [sub_eq_zero.1 h2]; exact ⟨-1, by norm_num, by simp, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left h1]; exact ⟨1, by norm_num, by simp, by simp⟩

theorem starRingEndIdentity_24 {m : ℕ} {A : FlipCondition m ℂ} (hA : A.map (starRingEnd ℂ) = A) {z : MatrixMvPolynomialCondition m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) :
    A *ᵥ (fun i => starRingEnd ℂ (z i)) = starRingEnd ℂ b • (fun i => starRingEnd ℂ (z i)) := by
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) A z i
  rw [hA, h] at this
  exact this.symm.trans (by simp)

theorem matrixIdentity_1054 {m : ℕ} (δ : FlipCondition m ℚ) : (matrixInProof_3.idealEqFinrank δ).map (starRingEnd ℂ) = matrixInProof_3.idealEqFinrank δ := by
  ext i j; simp [matrixInProof_3.idealEqFinrank]

theorem comapIdentityIdentity_58 (D : Dt) (x : MatrixMvPolynomialCondition D.n ℝ) : (ad D.L ℂ (comapIdentity x)).map (starRingEnd ℂ) = ad D.L ℂ (comapIdentity x) := by
  rw [comapIdentityEqOfReal_3]; ext i j; simp

theorem starRingEndIdentity_13 {b : ℂ} (h : ‖b‖ = 1) : b⁻¹ = starRingEnd ℂ b := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem comapIdentityEqEval (D : Dt) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) {δ₀ : FlipCondition D.n ℚ} {idealInProof_3 : ℂ[X]}
    (hP : D.ofRealIdentity_2 x = aeval (matrixInProof_3.idealEqFinrank δ₀) idealInProof_3) {z : MatrixMvPolynomialCondition D.n ℂ} {b : ℂ} (hz : z ≠ 0) (h : matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = b • z) :
    ad D.L ℂ (Complex.I • comapIdentity x) *ᵥ z = (subalgebraInProof_136 (Complex.I * eval b idealInProof_3) : ℂ) • z ∧
      subalgebraInProof_136 (Complex.I * eval (starRingEnd ℂ b) idealInProof_3) = -subalgebraInProof_136 (Complex.I * eval b idealInProof_3) := by
  have ev : ∀ {w : MatrixMvPolynomialCondition D.n ℂ} {c : ℂ}, matrixInProof_3.idealEqFinrank δ₀ *ᵥ w = c • w → ad D.L ℂ (comapIdentity x) *ᵥ w = eval c idealInProof_3 • w := fun {w c} hw => by
    have := aevalIdentity_654 (K := ℂ) hw idealInProof_3
    rw [← hP, coe_aeval_eq_eval] at this
    exact this
  have e1 := ev h
  have e3Impl : (eval b idealInProof_3) ^ 3 = -eval b idealInProof_3 := by
    have := aevalIdentity_654 (K := ℂ) e1 (Polynomial.X ^ 3)
    simp only [map_pow, aeval_X, comapIdentityIdentity_60 D hx, neg_mulVec, e1] at this
    exact smul_left_injective ℂ hz (this.symm.trans (neg_smul _ _).symm)
  obtain ⟨k, hk, zeroLeCardDistinct, hc⟩ := starRingEndIdentity_22 e3Impl
  have subringInProof_19 : (fun i => starRingEnd ℂ (z i)) ≠ 0 := fun e => hz (funext fun i => by simpa using congrFun e i)
  have e4 := ev (starRingEndIdentity_24 (matrixIdentity_1054 δ₀) h)
  have e5 := starRingEndIdentity_24 (comapIdentityIdentity_58 D x) e1
  have e6 : eval (starRingEnd ℂ b) idealInProof_3 = -eval b idealInProof_3 := by
    rw [← hc]; exact smul_left_injective ℂ subringInProof_19 (e4.symm.trans e5)
  refine ⟨?_, ?_⟩
  · rw [smulApplySmulEqMulEq_14, Matrix.smul_mulVec, e1, smul_smul, ← zeroLeCardDistinct, (absLeEq k hk).1]
  · rw [e6, mul_neg, ← zeroLeCardDistinct, (absLeEq k hk).1, (absLeEq k hk).2]


theorem matrixEqAeval_8 {m : ℕ} {δ₀ ψ : FlipCondition m ℚ} {P : ℚ[X]} (hψ : ψ = aeval δ₀ P) {z : MatrixMvPolynomialCondition m ℂ} {b : ℂ} (hz : z ≠ 0)
    (h : matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = b • z) : matrixInProof_3.idealEqFinrank ψ *ᵥ z = aeval b P • z ∧ aeval b P ∈ rtImpl ψ := by
  have e1 : matrixInProof_3.idealEqFinrank ψ *ᵥ z = aeval b P • z := by rw [hψ, matrixEqAeval_12]; exact aevalIdentity_654 h P
  refine ⟨e1, mem_rootSet.2 ⟨minpoly.ne_zero (Matrix.isIntegral ψ), ?_⟩⟩
  have e2 := aevalIdentity_654 e1 (minpoly ℚ ψ)
  rw [← matrixEqAeval_12, minpoly.aeval, show matrixInProof_3.idealEqFinrank (0 : FlipCondition m ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at e2
  by_contra ne
  exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))

theorem sepFin : MatrixSubgroupZModCondition := by
  classical
  intro _ univPiFinset mulIdentityOneIdentity sep subalgebraInProof_271 fin good sepFin_3 S ord D selImpl
  obtain ⟨k, hStarMul, hordImpl⟩ := ord D selImpl
  haveI := hStarMul
  obtain ⟨submoduleInProof_18, hSubmodule_21, integerInProof_15⟩ := submoduleMatrixPos k
  refine ⟨submoduleInProof_18 * D.n.factorial, (S.C D).ζ 3, mul_pos hSubmodule_21 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf valuationBound hmkImpl => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨cardBound_4, hIn, hkx⟩ := (good D (S.C D)).2 x (subDepSInfLe_2 D valuationBound)
  haveI : FiniteDimensional ℚ cardBound_4 := hIn.2.1
  have hOrd_2 := (S.C D).wf _ x x u hmkImpl
  rcases Nat.eq_zero_or_pos f with rfl | pairIdentity
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x valuationBound.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [arithmeticAction], fun N _ i j => by simp⟩
    have hmk' : (S.C D).SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at hmkImpl; exact hmkImpl
    obtain ⟨hf1, -⟩ := fin D (S.C D) cardBound_4 x hIn M hM.1
    have cg := hf1 _ _ _ m1 hmk'
    obtain ⟨j, A, e⟩ := eqvInProof_35 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show isAlgebraicIff (1 : FlipCondition D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, aevalEqEvalEval, idealInProof_3, hPc⟩ := sep D 𝔱 x valuationBound
  obtain ⟨N, inlInr_2, hN⟩ := hordImpl 𝔱 x δ₀ valuationBound hsep
  obtain ⟨-, -, hIdealIdentity_5, -⟩ := subalgebraInProof_271 D x valuationBound.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (matrixEqX_4 D valuationBound.1.2.2 hsep.1.2.2)
  haveI : Finite (rtImpl δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (rtImpl δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : dualNumber := k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀) ⊔ cardBound_4
  have tmInProof_2 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer valuationSubringArithmeticAction ((S.C D).ζ 3)) hζ f
  have hSubmoduleMatrixEqBy_5 : submoduleMatrix_2 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : submoduleInProof_18 ∣ submoduleInProof_18 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ submoduleInProof_18 * D.n.factorial).trans cf
    have h1 : submoduleMatrix_2 k τ := by
      show submoduleMatrix_2 k (v.σ ^ f); rw [hs, pow_mul]; exact (rangeIdentity_2 k).pow_mem (integerInProof_15 v.σ) s
    have h2 : submoduleMatrix_2 (IntermediateField.adjoin ℚ (rtImpl δ₀)) τ := by
      show submoduleMatrix_2 _ (v.σ ^ f); rw [hs', pow_mul]; exact (rangeIdentity_2 _).pow_mem (submoduleMatrixIntermediateField_2 δ₀ v.σ) s'
    exact submoduleMatrixIffIntermediate.2 (sup_le (sup_le (submoduleMatrixIffIntermediate.1 h1) (submoduleMatrixIffIntermediate.1 h2)) (submoduleMatrixIffIntermediate.1 (hkx τ u tmInProof_2 hmkImpl)))
  let mk : valuationSubringArithmeticAction → ℕ → FlipCondition D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).SrcTgtCoreConditionToRData σ x x w then h.choose else 1
  have hmk1 : ∀ σ, submoduleMatrix_2 k' σ → (S.C D).SrcTgtCoreConditionToRData σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact hmkImpl
    · have ex := (univPiFinset D (S.C D) cardBound_4 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have hmk2 : ∀ σ, (S.C D).SrcTgtCoreConditionToRData σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact hmkImpl
    · by_cases ex : ∃ w, (S.C D).SrcTgtCoreConditionToRData σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have hIfPosIdentity_2 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => subalgebraInProof_136 (Complex.I * eval b idealInProof_3)
  obtain ⟨P, hPb, hPe⟩ := sepFin_3 D.n N δ₀ wt k' mk inlInr_2 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (rtImpl δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀))
        (IntermediateField.subset_adjoin ℚ (rtImpl δ₀) hb)), hIdealIdentity_5 b hb, oneBound_140 _, by
      obtain ⟨z, hz, hzb⟩ := zNeMatrix δ₀ hb
      show subalgebraInProof_136 (Complex.I * eval b⁻¹ idealInProof_3) = -subalgebraInProof_136 (Complex.I * eval b idealInProof_3)
      rw [starRingEndIdentity_13 (hIdealIdentity_5 b hb)]; exact (comapIdentityEqEval D valuationBound.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, hFinCardBound, hE⟩ := fin D (S.C D) cardBound_4 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (hmk1 _ ((rangeIdentity_2 k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (hmk1 σ' hσ') (hmk1 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (hmk1 σ hσ)).2.2.2.1 M' M hM hd, E, hFinCardBound, fun σ hσ => ?_⟩
      rcases hmk2 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : submoduleMatrix_2 k' w.σ := hw.aevalEqU
      obtain ⟨ψ, hψ, hLamMembership_2, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (hmk1 _ hfw)
      obtain ⟨P', hP'⟩ := aevalEqEvalEval ψ hψ
      obtain ⟨-, -, hValuationBound_10, -⟩ := subalgebraInProof_271 D x valuationBound.1.1 ψ hψ.1.1 hψ.2.1 (matrixEqX_4 D valuationBound.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ hLamMembership_2 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := zNeMatrix δ₀ hb
      obtain ⟨e1, e2⟩ := matrixEqAeval_8 hP' hz hzb
      exact ⟨hValuationBound_10 _ e2, hψs z _ _ hz (comapIdentityEqEval D valuationBound.1.1 hPc hz hzb).1 e1⟩)
    p f v τ hSubmoduleMatrixEqBy_5 (pairIdentityPowIdentity v pairIdentity)
  rw [hIfPosIdentity_2] at hPe
  have hom := mulIdentity_516 hp D.L hPe fun M M0 a => (hOrd_2.2.2.2.2 M M0 a).1
  have det := aevalNeZero_26 δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', hRBound_3, a', ha'⟩ := existsDenProdPos a
    have mt : zeroLocusGt a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := subEqZeroMatrixEq hp hPe a' fun M i M0 => mulIdentityOneIdentity D (S.C D) τ x u hmkImpl a' (valueEqZero_771 D valuationBound mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hRBound_3.ne') this
  obtain ⟨iso, -⟩ := subalgebraInProof_271 D x valuationBound.1.1 _ hom det (matrixEqX_4 D valuationBound.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine isIntegralAeval_2 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp

end PureShimura.SpecialPointFrobenius
