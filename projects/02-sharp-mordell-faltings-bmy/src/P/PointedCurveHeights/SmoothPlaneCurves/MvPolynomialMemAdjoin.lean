import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.PointedCurveNormalForms.HahnSeriesBaseChange

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsIntegrallyClosedCondition_2.Mk'EqIffEqMulExistsDerivativeMulEqTheory

open GenusImpl GenusImpl.NormalForms FinsuppWeightTheory

variable {R : Type} [CommRing R]

private theorem coeffCondition_6 {a : ℕ} {y : R⸨X⸩} (hy : CoeffCondition_2 a y) (p : ℕ) : CoeffCondition_2 (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact FinsumInductionImageSubsetRangeTheory.coeffCondition_2 ih hy

private theorem addEqN_5 {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {n : ℕ} (hn : a * b ≤ n) :
    ∃ i k, k < a ∧ i * a + k * b = n := by
  have : NeZero a := ⟨by omega⟩
  set k := ((n : ZMod a) * ((ZMod.unitOfCoprime b hab.symm)⁻¹ : (ZMod a)ˣ)).val with hk
  have hka : k < a := ZMod.val_lt _
  have hmodImpl : ((k * b : ℕ) : ZMod a) = (n : ZMod a) := by
    rw [Nat.cast_mul, hk, ZMod.natCast_zmod_val, mul_assoc]
    have : (((ZMod.unitOfCoprime b hab.symm)⁻¹ : (ZMod a)ˣ) : ZMod a) * (b : ZMod a) = 1 := by
      rw [show (b : ZMod a) = ((ZMod.unitOfCoprime b hab.symm : (ZMod a)ˣ) : ZMod a) from rfl]
      exact Units.inv_mul _
    rw [this, mul_one]
  have hkbImpl : k * b ≤ n := by
    have : k * b ≤ (a - 1) * b := Nat.mul_le_mul_right _ (by omega)
    have : (a - 1) * b ≤ a * b := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdvd : a ∣ n - k * b := (Nat.modEq_iff_dvd' hkbImpl).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 hmodImpl)
  obtain ⟨i, hi⟩ := hdvd
  exact ⟨i, k, hka, by rw [mul_comm i a, ← hi]; omega⟩

private theorem existsPolynomialCoeffCondition {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) (x : R⸨X⸩) :
    ∃ q : Fin a → Polynomial R, CoeffCondition_18 (a * b) (x - ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ)) := by
  obtain ⟨p, hp⟩ := existsCoeffCondition_2 x
  induction p generalizing x with
  | zero => exact ⟨0, by simpa using hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ a * b
    · exact ⟨0, by simpa using hp.mono hle⟩
    obtain ⟨i, k, hk, hik⟩ := addEqN_5 ha hab (n := p + 1) (by omega)
    have hm : CoeffCondition_2 (p + 1) (y ^ i * z ^ k) := by
      rw [← hik]; exact FinsumInductionImageSubsetRangeTheory.coeffCondition_2 (coeffCondition_6 hy i) (coeffCondition_6 hz k)
    set c := x.coeff (-((p + 1 : ℕ) : ℤ))
    have valuationWithZero_4 : CoeffCondition_18 p (x - c • (y ^ i * z ^ k)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, hm.2 n hlt, mul_zero, sub_zero]
      · rw [heq, hm.1, mul_one, sub_self]
    obtain ⟨q, hq⟩ := ih _ valuationWithZero_4
    refine ⟨q + Pi.single (⟨k, hk⟩ : Fin a) (Polynomial.C c * Polynomial.X ^ i), ?_⟩
    have hs : ∑ j : Fin a, Polynomial.aeval y ((q + Pi.single (⟨k, hk⟩ : Fin a)
        (Polynomial.C c * Polynomial.X ^ i) : Fin a → Polynomial R) j) * z ^ (j : ℕ) =
        ∑ j : Fin a, Polynomial.aeval y (q j) * z ^ (j : ℕ) +
          Polynomial.aeval y (Polynomial.C c * Polynomial.X ^ i) * z ^ k := by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin a)
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]) (by simp), Pi.single_eq_same]
    rw [hs, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    convert hq using 1
    rw [algebraMapIdentity_7]
    ring

variable {g : ℕ} {D : MvPolynomialPolynomialConstBallData R g}

private theorem aevalMemAdjoin (S : Subalgebra R R⸨X⸩) {y : R⸨X⸩} (hy : y ∈ S) (p : Polynomial R) :
    Polynomial.aeval y p ∈ S := by
  have h := Polynomial.aeval_algHom_apply S.val (⟨y, hy⟩ : S) p
  rw [show S.val ⟨y, hy⟩ = y from rfl] at h
  rw [h]
  exact Subtype.prop _

private theorem polynomialIdentity_28 (hD : D.IsAdmissibleImpl) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : y ∈ D.ring) (hz : z ∈ D.ring) (hymImpl : CoeffCondition_2 a y) (hzmImpl : CoeffCondition_2 b z) {x : R⸨X⸩}
    (hx : x ∈ D.ring) : ∃ (q : Fin a → Polynomial R) (c : Fin (a * b + 1) → R),
      x = ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ) + ∑ m : Fin (a * b + 1), c m • D.f m := by
  obtain ⟨q, hq⟩ := existsPolynomialCoeffCondition ha hab hymImpl hzmImpl x
  have hw : ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ) ∈ D.ring :=
    D.ring.sum_mem fun k _ => D.ring.mul_mem (aevalMemAdjoin D.ring hy _) (D.ring.pow_mem hz _)
  have h := xEqRange_2 hD (D.ring.sub_mem hx hw) hq
  rw [Finset.sum_range (fun m => (x - ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ)).coeff
    (-(m : ℤ)) • D.f m)] at h
  exact ⟨q, fun m => (x - ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ)).coeff (-(m : ℕ) : ℤ),
    by rw [← h]; ring⟩

private theorem monicMemPolynomial (hD : D.IsAdmissibleImpl) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : y ∈ D.ring) (hz : z ∈ D.ring) (hymImpl : CoeffCondition_2 a y) (hzmImpl : CoeffCondition_2 b z) :
    ∃ h : Polynomial R, h.Monic ∧ ∀ x ∈ D.ring, Polynomial.aeval y h * x ∈ Algebra.adjoin R {y, z} := by
  classical
  set A := Algebra.adjoin R ({y, z} : Set R⸨X⸩)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have hzAImpl : z ∈ A := Algebra.subset_adjoin (by simp)
  have hwA : ∀ q : Fin a → Polynomial R, ∑ k : Fin a, Polynomial.aeval y (q k) * z ^ (k : ℕ) ∈ A :=
    fun q => A.sum_mem fun k _ => A.mul_mem (aevalMemAdjoin A hyA _) (A.pow_mem hzAImpl _)
  choose q c hqc using fun m : Fin (a * b + 1) => polynomialIdentity_28 hD ha hab hy hz hymImpl hzmImpl
    (D.ring.mul_mem hy (Algebra.subset_adjoin ⟨(m : ℕ), rfl⟩))
  set M : Matrix (Fin (a * b + 1)) (Fin (a * b + 1)) R := Matrix.of fun m m' => c m m'
  set ψ : Polynomial R →+* R⸨X⸩ := (Polynomial.aeval y).toRingHom
  set K := (Matrix.charmatrix M).map ψ
  set v : Fin (a * b + 1) → R⸨X⸩ := fun m => D.f m
  have hzeroZMOD : ∀ m m', K m m' = (if m = m' then y else 0) - algebraMap R R⸨X⸩ (c m m') := by
    intro m m'
    simp [K, ψ, M, Matrix.charmatrix_apply, Matrix.diagonal_apply, apply_ite]
  have hKEqPeriodPair : ∀ m, (K.mulVec v) m = ∑ k : Fin a, Polynomial.aeval y (q m k) * z ^ (k : ℕ) := by
    intro m
    simp only [Matrix.mulVec, dotProduct, hzeroZMOD, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, v]
    rw [hqc m]
    simp only [algebraMapIdentity_7]
    ring
  have hdetImpl : ψ (Matrix.charpoly M) = K.det := by
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  have hadj : ∀ m m', K.adjugate m m' ∈ A := by
    intro m m'
    rw [show K.adjugate = ψ.mapMatrix (Matrix.charmatrix M).adjugate from
      (RingHom.map_adjugate ψ _).symm]
    exact aevalMemAdjoin A hyA _
  have hfm : ∀ m : Fin (a * b + 1), ψ (Matrix.charpoly M) * D.f (m : ℕ) ∈ A := by
    intro m
    have h1 : K.det • v = K.adjugate.mulVec (K.mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congr_fun h1 m
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [hdetImpl, show D.f (m : ℕ) = v m from rfl, h2]
    simp only [Matrix.mulVec, dotProduct]
    exact A.sum_mem fun m' _ => A.mul_mem (hadj m m') (by
      have := hKEqPeriodPair m'
      simp only [Matrix.mulVec, dotProduct] at this
      rw [this]; exact hwA _)
  refine ⟨Matrix.charpoly M, Matrix.charpoly_monic M, fun x hx => ?_⟩
  obtain ⟨q', c', hx'⟩ := polynomialIdentity_28 hD ha hab hy hz hymImpl hzmImpl hx
  change ψ (Matrix.charpoly M) * x ∈ A
  rw [hx', mul_add]
  refine A.add_mem (A.mul_mem (aevalMemAdjoin A hyA _) (hwA _)) ?_
  rw [Finset.mul_sum]
  refine A.sum_mem fun m _ => ?_
  rw [algebraMapIdentity_7, mul_left_comm]
  exact A.mul_mem (A.algebraMap_mem _) (hfm m)

private def aevalIdentity_20 : MvPolynomial (Fin 2) R →ₐ[R] Polynomial (Polynomial R) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private def aevalEqProd_2 : Polynomial (Polynomial R) →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem aevalIdentityEqG (G : Polynomial (Polynomial R)) : aevalIdentity_20 (aevalEqProd_2 G) = G := by
  have h : (aevalIdentity_20 : MvPolynomial (Fin 2) R →ₐ[R] _).toRingHom.comp aevalEqProd_2 = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r; simp [aevalEqProd_2, aevalIdentity_20]
    · simp [aevalEqProd_2, aevalIdentity_20]
    · simp [aevalEqProd_2, aevalIdentity_20]
  exact congrArg (fun φ => φ G) h

private theorem derivativeEqAevalIdentity (G : MvPolynomial (Fin 2) R) :
    Polynomial.derivative (aevalIdentity_20 G) = aevalIdentity_20 (MvPolynomial.pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [aevalIdentity_20]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul]
    fin_cases i <;> simp [aevalIdentity_20, MvPolynomial.pderiv_X] <;> ring

private theorem aevalIdentityMonic {a b : ℕ} (ha : 0 < a) {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (hF : MvPolynomialAevalCondition_4 a b y z F) : (aevalIdentity_20 F).Monic := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b
  have hFG : aevalIdentity_20 F = Polynomial.X ^ a + (aevalIdentity_20 G - Polynomial.C (Polynomial.X ^ b)) := by
    have : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by simp only [G]; ring
    rw [this]
    simp [aevalIdentity_20]
    ring
  rw [hFG]
  refine Polynomial.monic_X_pow_add ?_
  have hG : (aevalIdentity_20 G).degree < a := by
    rw [G.as_sum, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe a)).2 ?_)
    intro m hm
    have hm1 : m 1 < a := by
      have := hF.2 m hm
      have h2 : m 1 * b < a * b := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right h2
    rw [aevalIdentity_20, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine lt_of_le_of_lt ?_ (WithBot.coe_lt_coe.2 hm1)
    rw [Polynomial.algebraMap_apply, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    exact Polynomial.degree_C_mul_X_pow_le _ _
  refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hG ?_)
  exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast ha)

private theorem mvPolynomialNeZero [IsDomain R] {a : ℕ} (ha : 0 < a) {y : R⸨X⸩} (hy : CoeffCondition_2 a y) {p : Polynomial R}
    (hp : p ≠ 0) : Polynomial.aeval y p ≠ 0 := by
  intro h0
  set n : ℤ := -((p.natDegree * a : ℕ) : ℤ)
  have h2 : (Polynomial.aeval y p).coeff n =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (y ^ i).coeff n := by
    rw [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def]
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [h0, HahnSeries.coeff_zero, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    (coeffCondition_6 hy _).1, mul_one] at h2
  · exact (Polynomial.leadingCoeff_ne_zero.2 hp) h2.symm
  · intro i hi
    have hlt : i * a < p.natDegree * a := Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hi) ha
    rw [(coeffCondition_6 hy i).2 _ (Int.neg_lt_neg (show ((i * a : ℕ) : ℤ) < ((p.natDegree * a : ℕ) : ℤ) by
      exact_mod_cast hlt)), mul_zero]

private theorem rangeIdentity_280 (y z : R⸨X⸩) : ({y, z} : Set R⸨X⸩) = Set.range ![y, z] := by
  ext w
  simp [eq_comm, or_comm]

set_option maxHeartbeats 800000 in
theorem mvPolynomialMemAdjoin_2 (hS : NormedAddCommGroupInnerProduct_4) [IsDomain R] [IsIntegrallyClosed R] (hD : D.IsAdmissibleImpl) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : y ∈ D.ring) (hz : z ∈ D.ring)
    (hymImpl : CoeffCondition_2 a y) (hzmImpl : CoeffCondition_2 b z) {F : MvPolynomial (Fin 2) R} (hF : MvPolynomialAevalCondition_4 a b y z F) {x : R⸨X⸩}
    (hx : x ∈ D.ring) :
    MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) * x ∈ Algebra.adjoin R {y, z} := by
  classical
  obtain ⟨h, hmonImpl, hh⟩ := monicMemPolynomial hD ha hab hy hz hymImpl hzmImpl
  have hdvd := fun G hG => (hS.relation R a b y z ha hb hab hymImpl hzmImpl).2.2.1 F G hF hG
  have hrange : ∀ w ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩), ∃ G : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval ![y, z] G = w := by
    intro w hw
    rw [rangeIdentity_280, ← MvPolynomial.aeval_range] at hw
    exact hw
  have hAevalEqBy : ∀ G : MvPolynomial (Fin 2) R, MvPolynomial.aeval ![y, z] G ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩) := by
    intro G
    rw [rangeIdentity_280, ← MvPolynomial.aeval_range]
    exact ⟨G, rfl⟩
  let B := D.ring
  let _ : Algebra (Polynomial R) B := (Polynomial.aeval (⟨y, hy⟩ : B)).toRingHom.toAlgebra
  have hcoe : ∀ p : Polynomial R, ((algebraMap (Polynomial R) B p : B) : R⸨X⸩) = Polynomial.aeval y p :=
    fun p => Polynomial.aeval_subalgebra_coe p B ⟨y, hy⟩
  have : IsScalarTower R (Polynomial R) B := IsScalarTower.of_algebraMap_eq fun r => by
    apply Subtype.ext
    rw [hcoe, Polynomial.algebraMap_eq, Polynomial.aeval_C]
    rfl
  have logHeightLeFinrank : ∀ G : MvPolynomial (Fin 2) R,
      ((Polynomial.aeval (⟨z, hz⟩ : B) (aevalIdentity_20 G) : B) : R⸨X⸩) = MvPolynomial.aeval ![y, z] G := by
    intro G
    have : (B.val.comp ((Polynomial.aeval (⟨z, hz⟩ : B)).restrictScalars R)).comp aevalIdentity_20 =
        MvPolynomial.aeval ![y, z] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [aevalIdentity_20, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, Polynomial.aeval_C, Subalgebra.coe_val, hcoe,
          Polynomial.aeval_X]
      · simp only [aevalIdentity_20, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply]
        simp
    exact DFunLike.congr_fun this G
  have hAevalIdentityEqBy : ∀ G₀ : Polynomial (Polynomial R), Polynomial.aeval (⟨z, hz⟩ : B) G₀ = 0 → aevalIdentity_20 F ∣ G₀ := by
    intro G₀ h0
    have h1 : MvPolynomial.aeval ![y, z] (aevalEqProd_2 G₀) = 0 := by
      rw [← logHeightLeFinrank, aevalIdentityEqG, h0]
      rfl
    have h2 := map_dvd aevalIdentity_20 (hdvd _ h1)
    rwa [aevalIdentityEqG] at h2
  have hNeInProof : ∀ p : Polynomial R, p ≠ 0 → algebraMap (Polynomial R) B p ≠ 0 := fun p hp h0 =>
    mvPolynomialNeZero ha hymImpl hp (by rw [← hcoe, h0]; rfl)
  have hfin : Module.Finite (Polynomial R) B := by
    refine ⟨⟨(Finset.univ.image fun k : Fin a => (⟨z ^ (k : ℕ), D.ring.pow_mem hz _⟩ : B)) ∪
      (Finset.univ.image fun m : Fin (a * b + 1) => (⟨D.f m, Algebra.subset_adjoin ⟨_, rfl⟩⟩ : B)), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ -
    obtain ⟨q, c, hwe⟩ := polynomialIdentity_28 hD ha hab hy hz hymImpl hzmImpl hw
    have hsmImpl : ∀ (p : Polynomial R) (u : B), ((p • u : B) : R⸨X⸩) = Polynomial.aeval y p * u := by
      intro p u
      rw [Algebra.smul_def, Subalgebra.coe_mul, hcoe]
    have heq : (⟨w, hw⟩ : B) = ∑ k : Fin a, q k • (⟨z ^ (k : ℕ), D.ring.pow_mem hz _⟩ : B) +
        ∑ m : Fin (a * b + 1), Polynomial.C (c m) • (⟨D.f m, Algebra.subset_adjoin ⟨_, rfl⟩⟩ : B) := by
      apply Subtype.ext
      show w = _
      rw [hwe]
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_add, hsmImpl, Polynomial.aeval_C,
        algebraMapIdentity_7]
    rw [heq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ?_)) (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · simp
    · simp
  let K := FractionRing (Polynomial R)
  let M : Submonoid B := Algebra.algebraMapSubmonoid B (nonZeroDivisors (Polynomial R))
  let CharZeroGeneralTypeCondition := Localization M
  have hMle : M ≤ nonZeroDivisors B := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (hNeInProof p (nonZeroDivisors.ne_zero hp))
  have hinj : Function.Injective (algebraMap B CharZeroGeneralTypeCondition) := IsLocalization.injective CharZeroGeneralTypeCondition hMle
  have hIsUnitEqBy_27 : ∀ p : nonZeroDivisors (Polynomial R), IsUnit (algebraMap (Polynomial R) CharZeroGeneralTypeCondition p) := by
    rintro ⟨p, hp⟩
    rw [IsScalarTower.algebraMap_apply (Polynomial R) B CharZeroGeneralTypeCondition]
    exact IsLocalization.map_units CharZeroGeneralTypeCondition (⟨algebraMap (Polynomial R) B p, ⟨p, hp, rfl⟩⟩ : M)
  let σ : K →+* CharZeroGeneralTypeCondition := IsLocalization.lift hIsUnitEqBy_27
  let _ : Algebra K CharZeroGeneralTypeCondition := σ.toAlgebra
  have : IsScalarTower (Polynomial R) K CharZeroGeneralTypeCondition :=
    IsScalarTower.of_algebraMap_eq fun p => (IsLocalization.lift_eq hIsUnitEqBy_27 p).symm
  let φ : Polynomial K →ₐ[Polynomial R] CharZeroGeneralTypeCondition :=
    (Polynomial.aeval (algebraMap B CharZeroGeneralTypeCondition ⟨z, hz⟩)).restrictScalars (Polynomial R)
  have hAlgebraMapIdentity_102 : ∀ G₀ : Polynomial (Polynomial R), φ (G₀.map (algebraMap (Polynomial R) K)) =
      algebraMap B CharZeroGeneralTypeCondition (Polynomial.aeval (⟨z, hz⟩ : B) G₀) := by
    intro G₀
    simp only [φ, AlgHom.restrictScalars_apply]
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom (Polynomial R) B CharZeroGeneralTypeCondition) _ G₀
  have hPolynomialEqEval : ∀ k : K, φ (Polynomial.C k) = σ k := fun k => by
    simp only [φ, AlgHom.restrictScalars_apply, Polynomial.aeval_C]
    rfl
  have hσ : ∀ p : Polynomial R, σ (algebraMap (Polynomial R) K p) =
      algebraMap B CharZeroGeneralTypeCondition (algebraMap (Polynomial R) B p) := fun p => by
    rw [IsLocalization.lift_eq, IsScalarTower.algebraMap_apply (Polynomial R) B CharZeroGeneralTypeCondition]
  have hsurj : Function.Surjective φ := by
    intro w
    obtain ⟨⟨u, ⟨_, p, hp, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M w
    obtain ⟨G, hG⟩ := hrange _ (hh u u.2)
    have hEvalDistinct : h * p ∈ nonZeroDivisors (Polynomial R) :=
      mul_mem (mem_nonZeroDivisors_of_ne_zero hmonImpl.ne_zero) hp
    have hk0Impl : algebraMap (Polynomial R) K (h * p) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hEvalDistinct
    refine ⟨(aevalIdentity_20 G).map (algebraMap (Polynomial R) K) *
      Polynomial.C (algebraMap (Polynomial R) K (h * p))⁻¹, ?_⟩
    have hIdealIdentityNotMem : Polynomial.aeval (⟨z, hz⟩ : B) (aevalIdentity_20 G) = algebraMap (Polynomial R) B h * u := by
      apply Subtype.ext
      rw [logHeightLeFinrank, hG, Subalgebra.coe_mul, hcoe]
    have hinv : σ (algebraMap (Polynomial R) K (h * p))⁻¹ * (algebraMap B CharZeroGeneralTypeCondition (algebraMap (Polynomial R) B h) *
        algebraMap B CharZeroGeneralTypeCondition (algebraMap (Polynomial R) B p)) = 1 := by
      rw [← map_mul, ← map_mul, ← hσ, ← map_mul, inv_mul_cancel₀ hk0Impl, map_one]
    rw [map_mul, hAlgebraMapIdentity_102, hPolynomialEqEval, hIdealIdentityNotMem, eq_comm, IsLocalization.mk'_eq_iff_eq_mul, map_mul]
    linear_combination (-(algebraMap B CharZeroGeneralTypeCondition u)) * hinv
  set f := (aevalIdentity_20 F).map (algebraMap (Polynomial R) K)
  have hF0 : Polynomial.aeval (⟨z, hz⟩ : B) (aevalIdentity_20 F) = 0 := by
    apply Subtype.ext
    rw [logHeightLeFinrank, hF.1]
    rfl
  have hkerImpl : RingHom.ker φ.toRingHom = Ideal.span {f} := by
    apply le_antisymm
    · intro G hG
      rw [RingHom.mem_ker] at hG
      obtain ⟨c, hc, rangeConst⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial R)) G
      set G₀ := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial R)) G
      have h0 : Polynomial.aeval (⟨z, hz⟩ : B) G₀ = 0 := by
        apply hinj
        rw [← hAlgebraMapIdentity_102, rangeConst, map_smul]
        rw [show φ G = 0 from hG, smul_zero, map_zero]
      obtain ⟨Q, hQ⟩ := hAevalIdentityEqBy G₀ h0
      have hcu : IsUnit (Polynomial.C (algebraMap (Polynomial R) K c)) :=
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc).isUnit.map Polynomial.C
      rw [Ideal.mem_span_singleton, ← hcu.dvd_mul_left]
      refine ⟨Q.map (algebraMap (Polynomial R) K), ?_⟩
      rw [← Polynomial.algebraMap_apply, ← Algebra.smul_def, ← rangeConst, hQ, Polynomial.map_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      change φ f = 0
      rw [hAlgebraMapIdentity_102, hF0, map_zero]
  have hMonicIdentity_16 : f.Monic := (aevalIdentityMonic ha hF).map _
  have hf' : ∀ i, IsIntegral (Polynomial R) (f.coeff i) := fun i => by
    rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap
  have hxi : IsIntegral (Polynomial R) (algebraMap B CharZeroGeneralTypeCondition ⟨x, hx⟩) :=
    (Algebra.IsIntegral.isIntegral (R := Polynomial R) (⟨x, hx⟩ : B)).map
      (IsScalarTower.toAlgHom (Polynomial R) B CharZeroGeneralTypeCondition)
  obtain ⟨g', hg', hgi⟩ := exists_derivative_mul_eq_and_isIntegral_coeff hsurj hMonicIdentity_16 hf' hkerImpl hxi
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : Polynomial (Polynomial R), G₁.map (algebraMap (Polynomial R) K) = g' :=
    (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
      IsIntegrallyClosed.isIntegral_iff.1 (hgi n))
  rw [← hG₁, hAlgebraMapIdentity_102, Polynomial.derivative_map, hAlgebraMapIdentity_102, derivativeEqAevalIdentity, ← map_mul] at hg'
  have h3 := congrArg Subtype.val (hinj hg')
  rw [Subalgebra.coe_mul, logHeightLeFinrank] at h3
  rw [show x = ((⟨x, hx⟩ : B) : R⸨X⸩) from rfl, h3, ← aevalIdentityEqG G₁, logHeightLeFinrank]
  exact hAevalEqBy _

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsIntegrallyClosedCondition_2.Mk'EqIffEqMulExistsDerivativeMulEqTheory
