import P.TranscendenceValuations.CurveOrbitPoints.BindXRight
import P.TranscendenceValuations.CurveOrbitPoints.MatroidERkInsertEqAddOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CharZeroSubmoduleCondition
open MvPolynomial IntermediateField FunctionFieldHeights Matrix ProjectiveDynamics.CurveOrbitUltraproduct ProjectiveDynamics.W
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition CharZeroValuationSubringCondition_3 Lift MvPolynomialAevalCondition IsAlgClosedCharZeroCondition_4 PolynomialDifferentiableCondition)
noncomputable section
variable {κ Ω W : Type} [Field κ] [Field Ω] [Field W] {N : ℕ}

theorem evalIffAeval {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, _root_.funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem aevalIdentity_11 {σ : Type} (e : Ω →+* W) (y : σ → Ω) (A : MvPolynomial σ Ω) : eval (e ∘ y) (map e A) = e (eval y A) :=
  (map_eval e y A).symm

def natDegreeNeEval (M : Matrix (Fin 2) (Fin 2) Ω) (h : M.det ≠ 0) : EncPrimrecCondition Ω 1 where
  F i := ∑ j, C (M i j) * X j
  d := 1
  d_pos := one_pos
  hom _ := .sum _ _ _ fun j _ => (isHomogeneous_X _ j).C_mul _
  hYEqZero y e := eq_zero_of_mulVec_eq_zero h (_root_.funext fun i => by simpa [mulVec, dotProduct] using e i)
theorem algebraMapIdentity_125 [Algebra Ω W] {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → W) :
    (natDegreeNeEval M h).eNNRealIdentity t = M.map (algebraMap Ω W) *ᵥ t := _root_.funext fun i => by simp [natDegreeNeEval, EncPrimrecCondition.eNNRealIdentity, mulVec, dotProduct]
theorem evalIdentityAddSubmonoidEq {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : (natDegreeNeEval M h).eNNRealIdentity t = M *ᵥ t := algebraMapIdentity_125 h t
theorem evalIdentity_57 (f : EncPrimrecCondition Ω N) (y : Fin (N + 1) → Ω) (A : addSubmonoidInProof Ω N) : eval y (f.pull A) = eval (f.eNNRealIdentity y) A := f.aevalIdentity_22 y A

def dNotMemAdjoin {R : Type} [CommRing R] (a b c : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![b 1 * (a 0 * c 1 - a 1 * c 0), -b 0 * (a 0 * c 1 - a 1 * c 0);
    -a 1 * (c 0 * b 1 - c 1 * b 0), a 0 * (c 0 * b 1 - c 1 * b 0)]
theorem mapMatrixIdentity_20 (e : Ω →+* W) (a b c : Fin 2 → Ω) : (dNotMemAdjoin a b c).map e = dNotMemAdjoin (e ∘ a) (e ∘ b) (e ∘ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dNotMemAdjoin]
theorem mulEqOne_100 {M : Matrix (Fin 2) (Fin 2) W} (hM : M.det ≠ 0) {a b c : Fin 2 → W} {α β γ : W}
    (h1 : M *ᵥ ![1, 0] = α • a) (h2 : M *ᵥ ![0, 1] = β • b) (h3 : M *ᵥ ![1, 1] = γ • c) : ∃ ν : W, ν • (dNotMemAdjoin a b c * M) = 1 := by
  have a0 : M 0 0 = α * a 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
  have a1 : M 1 0 = α * a 1 := by simpa [mulVec, dotProduct] using congrFun h1 1
  have b0Impl : M 0 1 = β * b 0 := by simpa [mulVec, dotProduct] using congrFun h2 0
  have b1Impl : M 1 1 = β * b 1 := by simpa [mulVec, dotProduct] using congrFun h2 1
  have c0 : M 0 0 + M 0 1 = γ * c 0 := by simpa [mulVec, dotProduct] using congrFun h3 0
  have c1 : M 1 0 + M 1 1 = γ * c 1 := by simpa [mulVec, dotProduct] using congrFun h3 1
  have D : M.det = α * β * (a 0 * b 1 - a 1 * b 0) := by rw [det_fin_two, a0, a1, b0Impl, b1Impl]; ring
  have k : γ • (dNotMemAdjoin a b c * M) = (M.det * (a 0 * b 1 - a 1 * b 0)) • (1 : Matrix (Fin 2) (Fin 2) W) := by
    rw [a0, b0Impl] at c0
    rw [a1, b1Impl] at c1
    rw [D, eta_fin_two M, a0, a1, b0Impl, b1Impl, dNotMemAdjoin, mul_fin_two, one_fin_two]
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    · linear_combination α * (a 0 * b 1 - a 1 * b 0) * (a 1 * c0 - a 0 * c1)
    · ring
    · ring
    · linear_combination β * (a 0 * b 1 - a 1 * b 0) * (b 0 * c1 - b 1 * c0)
  exact ⟨_, by rw [mul_smul, k, inv_smul_smul₀ (mul_ne_zero hM (right_ne_zero_of_mul (D ▸ hM)))]⟩

variable [IsAlgClosed Ω]

def ofRealIdentity_4 (e : Ω →+* W) (f : EncPrimrecCondition Ω N) : EncPrimrecCondition W N := letI := e.toAlgebra; toAffinePoint W f
theorem algebraMapRootEq (e : Ω →+* W) (f : EncPrimrecCondition Ω N) (i) : (ofRealIdentity_4 e f).F i = map e (f.F i) := rfl
theorem algebraMapIdentity_210 [Algebra Ω W] (f : EncPrimrecCondition Ω N) (y : Fin (N + 1) → W) : (ofRealIdentity_4 (algebraMap Ω W) f).eNNRealIdentity y = f.eNNRealIdentity y :=
  _root_.funext fun i => aeval_map_algebraMap W y (f.F i)
theorem ringHomMapDetEq_2 (e : Ω →+* W) (f : EncPrimrecCondition Ω N) : (ofRealIdentity_4 e f).arithmeticEqMvPolynomial = map e f.arithmeticEqMvPolynomial := by
  rw [EncPrimrecCondition.arithmeticEqMvPolynomial, EncPrimrecCondition.arithmeticEqMvPolynomial, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem pullDPosIdentity_3 (e : Ω →+* W) (f g : EncPrimrecCondition Ω N) : ofRealIdentity_4 e (f.pullDPos g) = (ofRealIdentity_4 e f).pullDPos (ofRealIdentity_4 e g) :=
  EncPrimrecCondition.fEqG_18 (_root_.funext fun _ => map_bind₁ _ _ _) rfl
theorem rootMapXGt (e : Ω →+* W) (φ : ℕ → EncPrimrecCondition Ω 1) : ∀ n, comp (fun j => ofRealIdentity_4 e (φ j)) n = ofRealIdentity_4 e (comp φ n)
  | 0 => EncPrimrecCondition.fEqG_18 (_root_.funext fun _ => (map_X _ _).symm) rfl
  | n + 1 => (congrArg (EncPrimrecCondition.pullDPos · _) (rootMapXGt e φ n)).trans (pullDPosIdentity_3 e _ _).symm
theorem algebraicIndependent_8 [Algebra Ω W] (f : EncPrimrecCondition Ω N) {w : Fin (N + 1) → W} (h : AlgebraicIndependent Ω w) :
    AlgebraicIndependent Ω (f.eNNRealIdentity w) := algebraicIndependent_iff.2 fun A e =>
  (map_eq_zero_iff _ f.injectivePull).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aevalIdentity_22 w A).trans e))
theorem valueNeZero_59 (f : EncPrimrecCondition Ω N) (i) : f.F i ≠ 0 := f.pullIdentity_10 i ▸ (map_ne_zero_iff _ f.injectivePull).2 (X_ne_zero i)

theorem diagonalEqZero (Θ : EncPrimrecCondition Ω 1) {G : Fin 2 → addSubmonoidInProof Ω 1} (hG : (G 0).IsHomogeneous Θ.d) (h : G 0 * Θ.F 1 = G 1 * Θ.F 0) :
    ∃ c, ∀ i, G i = C c * Θ.F i := by
  have isRelPrimeBind := isRelPrimeInProof Θ.pull.toRingHom Θ.injectivePull Θ.pullToRingHom
    ((X_prime (i := (0 : Fin 2)) (R := Ω)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 zero_ne_one))
  obtain ⟨g, e⟩ : Θ.F 0 ∣ G 0 := (show IsRelPrime (Θ.F 0) (Θ.F 1) from Θ.pullIdentity_10 0 ▸ Θ.pullIdentity_10 1 ▸ isRelPrimeBind
    ).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
    by_cases z : g = 0
    · rw [z, totalDegree_zero]
    have := hG.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain (valueNeZero_59 Θ 0) z, (Θ.hom 0).totalDegree (valueNeZero_59 Θ 0)] at this
    omega)⟩
  refine ⟨c, Fin.forall_fin_two.2 ⟨e.trans (mul_comm _ _), mul_right_cancel₀ (valueNeZero_59 Θ 0) ?_⟩⟩
  rw [← h, e]; ring

theorem aevalIdentity_13 (g : Ω →+* W) {J : addSubmonoidInProof Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) : ∃ Z : Set (Fin 2 → Ω), Z.Finite ∧
    ∀ s : Fin 2 → W, eval s (map g J) = 0 → ∃ z ∈ Z, ∃ a : W, s = a • g ∘ z := by
  letI := g.toAlgebra
  have p : ValuationHeightToolkit.ArithmeticBoundConditionCondition.mvPolynomialPolynomial (![0, 1] : Fin 2 → Ω) ![1, 0] J ≠ 0 := fun e => h0 (hEqZero h (by simp) e)
  refine ⟨_, ((Polynomial.finite_setOf_isRoot p).image fun r => ![r, 1]).insert ![1, 0], fun s hs => ?_⟩
  replace hs : aeval s J = 0 := (eval_map g s J).symm.trans hs
  by_cases z : s 1 = 0
  · exact ⟨_, .inl rfl, s 0, _root_.funext (Fin.forall_fin_two.2 ⟨by simp, by simp [z]⟩)⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (not_not.1 fun n => aevalNeZero_9 h h0 n hs : IsAlgebraic Ω (s 0 / s 1)).isIntegral))
  have e : s = s 1 • g ∘ ![r, 1] := _root_.funext (Fin.forall_fin_two.2
    ⟨(mul_div_cancel₀ _ z).symm.trans (congrArg (s 1 * ·) hr.symm), by simp⟩)
  refine ⟨_, .inr ⟨r, ?_, rfl⟩, _, e⟩
  rw [e, mvPolynomialIdentity_14 h] at hs
  refine (ValuationHeightToolkit.ArithmeticBoundConditionCondition.polynomialEqAeval_2 _ _ r J).trans (Eq.trans (congrArg (eval · J) (_root_.funext ?_)) ((map_eq_zero g).1
    (((aevalIdentity_11 g ![r, 1] J).symm.trans (eval_map _ _ _)).trans ((mul_eq_zero.1 hs).resolve_left (pow_ne_zero _ z)))))
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

theorem norm (g : Ω →+* W) {J : addSubmonoidInProof Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) :
    ∃ 𝓝 : Set (Matrix (Fin 2) (Fin 2) Ω), 𝓝.Finite ∧ ∀ M : Matrix (Fin 2) (Fin 2) W, M.det ≠ 0 →
      (∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → W)), eval (M *ᵥ v) (map g J) = 0) →
      ∃ L ∈ 𝓝, L.det ≠ 0 ∧ ∃ ν : W, ν • (L.map g * M) = 1 := by
  obtain ⟨Z, f, hZImpl⟩ := aevalIdentity_13 g h h0
  refine ⟨_, (f.prod (f.prod f)).image fun p => dNotMemAdjoin p.1 p.2.1 p.2.2, fun M hM r => ?_⟩
  obtain ⟨a, a1, α, a2⟩ := hZImpl _ (r _ (.inl rfl))
  obtain ⟨b, b1Impl, β, b2Impl⟩ := hZImpl _ (r _ (.inr (.inl rfl)))
  obtain ⟨c, c1, γ, c2⟩ := hZImpl _ (r _ (.inr (.inr rfl)))
  obtain ⟨ν, hν⟩ := mulEqOne_100 hM a2 b2Impl c2
  rw [← mapMatrixIdentity_20] at hν
  refine ⟨dNotMemAdjoin a b c, ⟨(a, b, c), ⟨a1, b1Impl, c1⟩, rfl⟩, fun z => ?_, ν, hν⟩
  have := congrArg det hν
  rw [det_smul, det_mul, ← g.mapMatrix_apply, ← g.map_det, z, map_zero, zero_mul, mul_zero, det_one] at this
  exact zero_ne_one this

variable {m m' : ℕ} {ι ι' : Fin 3 → addSubmonoidInProof Ω 1} {q q' r : addSubmonoidInProof Ω 2}

omit [IsAlgClosed Ω] in
theorem aevalIdentity_82 [Algebra Ω W] (t : Fin 2 → W) (r : addSubmonoidInProof Ω 2) : aeval t (bind₁ ι r) = aeval (mvPolynomialEqAeval ι t) r := aeval_bind₁ _ _ _
omit [IsAlgClosed Ω] in
theorem depIdentityEq [Algebra Ω W] (h : PrImpl m ι q) (c : W) (t : Fin 2 → W) : mvPolynomialEqAeval ι (c • t) = c ^ m • mvPolynomialEqAeval ι t :=
  _root_.funext fun i => mvPolynomialIdentity_14 (h.hom.1 i) c t
omit [IsAlgClosed Ω] in
theorem natDegreeIdentity (h : PrImpl m ι q) : SubfieldWittVectorCondition q ∧ q.totalDegree = m := SubfieldWittVectorCondition.totalDegreeEqM h.hom.2 h.prime.ne_zero
omit [IsAlgClosed Ω] in
theorem on (h : PrImpl m ι q) (d : q ∣ r) (t : Fin 2 → Ω) : eval (mvPolynomialEqAeval ι t) r = 0 :=
  d.elim fun c e => (aevalIdentity_82 t r).symm.trans (by rw [e, map_mul, h.on, zero_mul, map_zero])

theorem polynomialDvdP (h : PrImpl m ι q) (e : bind₁ ι r = 0) : q ∣ r := by
  rw [← sum_homogeneousComponent r]
  refine Finset.dvd_sum fun k hk => (h.mulIdentity_10 (homogeneousComponent_isHomogeneous k r)).1 ?_
  have g : ∀ k, bind₁ ι (homogeneousComponent k r) ∈ homogeneousSubmodule _ Ω (m * k) := fun k =>
    (homogeneousComponent_isHomogeneous k r).aeval ι h.hom.1
  have := congrArg (homogeneousComponent (m * k)) ((congrArg (bind₁ ι) (sum_homogeneousComponent r)).trans e)
  rwa [map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem k hk fun j _ n => (homogeneousComponent_of_mem (g j)).trans
    (if_neg fun c => n (Nat.eq_of_mul_eq_mul_left h.aIdentity c).symm), homogeneousComponent_of_mem (g k), if_pos rfl] at this

theorem inj (h : PrImpl m ι q) : ∃ D : addSubmonoidInProof Ω 1, D ≠ 0 ∧ ∀ (W : Type) [Field W] [Algebra Ω W] (s s' : Fin 2 → W) (a : W),
    a ≠ 0 → mvPolynomialEqAeval ι s' = a • mvPolynomialEqAeval ι s → aeval s D * (s' 0 * s 1 - s' 1 * s 0) = 0 := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.fderivIdentity
  refine ⟨_, mt (h.mulIdentity_10 hA).1 h1, fun W _ _ s s' a a0 e => mul_left_cancel₀ (pow_ne_zero n a0) ?_⟩
  have k := congrArg (aeval s) h2
  have k' := congrArg (aeval s') h2
  simp only [map_mul, aeval_X, aevalIdentity_82] at k k' ⊢
  rw [e, mvPolynomialIdentity_14 hA, mvPolynomialIdentity_14 hB] at k'
  linear_combination s 1 * k' - a ^ n * s' 1 * k

variable [CharZero Ω]

theorem evalNeZero_35 {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : eval t (natDegreeNeEval M h).arithmeticEqMvPolynomial ≠ 0 := by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((natDegreeNeEval M h).isHomogeneousInProof_2.totalDegree (natDegreeNeEval M h).valueNeZero_18)
  rw [e, eval_C]
  exact fun z => (natDegreeNeEval M h).valueNeZero_18 (e.trans (by rw [z, map_zero]))

theorem statement_eq_proof_type (aevalDistinct_2 : SpanAdjoinCondition) (h : PrImpl m ι q) (h' : PrImpl m' ι' q') (d : q ∣ q') :
    m = m' ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ ∀ t : Fin 2 → Ω, mvPolynomialEqAeval ι' t = mvPolynomialEqAeval ι (M *ᵥ t) := by
  have d' := (h.prime.associated_of_dvd h'.prime d).symm.dvd
  obtain rfl : m = m' := by
    rw [← (natDegreeIdentity h).2, ← (natDegreeIdentity h').2]
    exact (totalDegree_le_of_dvd_of_isDomain d h'.prime.ne_zero).antisymm (totalDegree_le_of_dvd_of_isDomain d' h.prime.ne_zero)
  exact ⟨rfl, (aevalDistinct_2 Ω m ι q h).2.2.1 ι' ⟨⟨h'.hom.1, h.hom.2⟩, h'.nz, h.prime, (h'.mulIdentity_10 h.hom.2).2 d'⟩⟩

theorem letIToAlgebraGt (aevalDistinct_2 : SpanAdjoinCondition) [IsAlgClosed W] (e : Ω →+* W) (h : PrImpl m ι q) : PrImpl m (fun i => map e (ι i)) (map e q) :=
  letI := e.toAlgebra; (aevalDistinct_2 Ω m ι q h).2.2.2.1 W

end
end ProjectiveDynamics.CharZeroSubmoduleCondition
