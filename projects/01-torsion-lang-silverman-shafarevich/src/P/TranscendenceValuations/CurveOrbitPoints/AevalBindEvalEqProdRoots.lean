import P.TranscendenceValuations.CurveOrbitPoints.BindXRight
import P.TranscendenceValuations.CurveOrbitPoints.ExistsLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial IntermediateField FunctionFieldHeights Matrix
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan Over OverValuationCondition)
noncomputable section
open ValuationHeightToolkit.ArithmeticBoundConditionCondition (mvPolynomialPolynomial polynomialEqAeval_2 natDegreeEqAlgebraMap_2)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {O : ValuationSubring Ω} {a a' : Ω} {c c' : κ}

def subringInProof_13 (O : ValuationSubring Ω) (a : Ω) (c : κ) : Prop := O.valuation (a - algebraMap κ Ω c) < 1

theorem subringAlgebraMap (O : ValuationSubring Ω) (c : κ) : subringInProof_13 O (algebraMap κ Ω c) c := by simp [subringInProof_13]
theorem subringIffValuation_2 : subringInProof_13 O a (0 : κ) ↔ O.valuation a < 1 := by simp [subringInProof_13]
theorem subringInProof_13.add (h : subringInProof_13 O a c) (h' : subringInProof_13 O a' c') : subringInProof_13 O (a + a') (c + c') := by
  rw [subringInProof_13, map_add (algebraMap κ Ω), add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem subringInProof_13.intermediateFieldGt (h : subringInProof_13 O a c) (h' : subringInProof_13 O a' c') : subringInProof_13 O (a - a') (c - c') := by
  rw [subringInProof_13, map_sub (algebraMap κ Ω), sub_sub_sub_comm]; exact O.valuation.map_sub_lt h h'
theorem subringInProof_13.mul (hO : Over κ O) (h : subringInProof_13 O a c) (h' : subringInProof_13 O a' c') : subringInProof_13 O (a * a') (c * c') := by
  have h1 := fun c => (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation a ≤ 1 := by simpa using O.valuation.map_add_le h.le (h1 c)
  rw [subringInProof_13, map_mul (algebraMap κ Ω), show a * a' - algebraMap κ Ω c * algebraMap κ Ω c' =
    a * (a' - algebraMap κ Ω c') + algebraMap κ Ω c' * (a - algebraMap κ Ω c) by ring]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' h2).trans_lt h', (mul_le_of_le_one_left' (h1 c')).trans_lt h]
theorem subringInProof_13.mvPolynomialIdentity (hO : Over κ O) (h : subringInProof_13 O a c) (hc : c ≠ 0) : O.valuation a = 1 := by
  have h1 : O.valuation (algebraMap κ Ω c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (hO c)) (by
    have := (O.valuation_le_one_iff _).2 (hO c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this)
  exact (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h h1.symm)).trans h1
theorem subringAeval_3 {σ : Type} (hO : Over κ O) {Y : σ → Ω} {y : σ → κ} (h : ∀ i, subringInProof_13 O (Y i) (y i)) (P : MvPolynomial σ κ) :
    subringInProof_13 O (aeval Y P) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact subringAlgebraMap O c
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact hP.mul hO (h i)
theorem aevalEqSubring_2 {σ : Type} [Fintype σ] (hO : Over κ O) {Y Y' : σ → Ω} {y : σ → κ} (h : ∀ i, subringInProof_13 O (Y i) (y i))
    (h' : ∀ i, subringInProof_13 O (Y' i) (y i)) (P : MvPolynomial σ κ) : ∃ g : σ → Ω, aeval Y' P - aeval Y P = ∑ j, g j * (Y' j - Y j) ∧
      ∀ j, subringInProof_13 O (g j) (aeval y (pderiv j P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, fun j => by simp [subringInProof_13]⟩
  | add P Q hP hQ =>
    obtain ⟨g, e, n⟩ := hP
    obtain ⟨g', e', n'⟩ := hQ
    refine ⟨g + g', ?_, fun j => by rw [map_add, map_add]; exact (n j).add (n' j)⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← e, ← e']
    ring
  | mul_X P i hP =>
    obtain ⟨g, e, n⟩ := hP
    refine ⟨fun j => aeval Y P * aeval Y (pderiv j (X i : MvPolynomial σ κ)) + Y' i * g j, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul]) (by simp),
        pderiv_X_self, map_one]
      ring
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      exact ((subringAeval_3 hO h P).mul hO (subringAeval_3 hO h _)).add ((h' i).mul hO (n j))

theorem submoduleEqAeval_3 [IsAlgClosed Ω] (h : Polynomial Ω) {ζ : Ω} (hζ : O.valuation ζ ≤ 1)
    (h0 : O.valuation (h.eval 0) < O.valuation (h.eval ζ)) : ∃ z, O.valuation z < 1 ∧ h.eval z = 0 := by
  by_contra hn
  refine h0.not_ge ?_
  rw [(IsAlgClosed.splits h).eval_eq_prod_roots, (IsAlgClosed.splits h).eval_eq_prod_roots, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun z hz => ?_) _
  have : 1 ≤ O.valuation z := not_lt.1 fun h' => hn ⟨z, h', Polynomial.isRoot_of_mem_roots hz⟩
  simpa using O.valuation.map_sub_le (hζ.trans this) le_rfl

theorem vIdentity_55 {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem overLtTranscendental (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra κ Ω) (_ : IsAlgClosed Ω)
    (O : ValuationSubring Ω) (ε : Ω), Over κ O ∧ O.valuation ε < 1 ∧ Transcendental κ ε := by
  have hi := (algebraicIndependent_X Unit κ).map' (f := (IsScalarTower.toAlgHom κ (FractionRing (MvPolynomial Unit κ))
    (AlgebraicClosure (FractionRing (MvPolynomial Unit κ)))).comp (IsScalarTower.toAlgHom κ (MvPolynomial Unit κ) _))
    ((RingHom.injective (algebraMap (FractionRing (MvPolynomial Unit κ)) _)).comp (IsFractionRing.injective _ _))
  obtain ⟨y, hi⟩ : ∃ y : Unit → AlgebraicClosure (FractionRing (MvPolynomial Unit κ)), AlgebraicIndependent κ y :=
    ⟨_, hi⟩
  obtain ⟨O, hO⟩ := ValuationHeightToolkit.D.isMaximalIffAlgebraMap y (RingHom.ker_isPrime (eval (0 : Unit → κ)))
    fun P hP => hi.eq_zero_of_aeval_eq_zero P hP ▸ zero_mem _
  exact ⟨_, _, _, inferInstance, O, y (), hO.1, by simpa using (hO.2.2 (X ())).1 (by simp), hi.transcendental ()⟩

variable [IsAlgClosed κ] {m : ℕ} {ι : Fin 3 → addSubmonoidInProof κ 1} {q : addSubmonoidInProof κ 2}

theorem existsNeIffSubringAeval [IsAlgClosed Ω] (hO : Over κ O) (f : EncPrimrecCondition κ 2) {Y Y' : Fin 3 → Ω} {y : Fin 3 → κ} (h : ∀ i, subringInProof_13 O (Y i) (y i))
    (h' : ∀ i, subringInProof_13 O (Y' i) (y i)) (y0Impl : y ≠ 0) (hj : eval y f.arithmeticEqMvPolynomial ≠ 0) {l : Ω} (hl : f.eNNRealIdentity Y' = l • f.eNNRealIdentity Y) :
    ∃ μ : Ω, μ ≠ 0 ∧ Y' = μ • Y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (f.valueNeZero_29 y0Impl)
  have h1 := (subringAeval_3 hO h' (f.F i)).intermediateFieldGt (subringAeval_3 hO h (f.F i))
  rw [sub_self, subringIffValuation_2, show aeval Y' (f.F i) = l * aeval Y (f.F i) from congrFun hl i, ← sub_one_mul, map_mul,
    (subringAeval_3 hO h (f.F i)).mvPolynomialIdentity hO hi, mul_one] at h1
  have h2 : O.valuation l = 1 := subringInProof_13.mvPolynomialIdentity (c := 1) hO (by rwa [subringInProof_13, map_one]) one_ne_zero
  obtain ⟨z, z1Impl, z2Impl⟩ := submoduleEqAeval_3 (O := O) ((1 + Polynomial.X) ^ f.d - Polynomial.C l) (ζ := -1) (by simp) (by
    simpa [zero_pow f.d_pos.ne', h2, O.valuation.map_sub_swap 1 l] using h1)
  have h3 : subringInProof_13 O (1 + z) (1 : κ) := by simpa [subringInProof_13] using z1Impl
  have h4 : f.eNNRealIdentity ((1 + z) • Y) = f.eNNRealIdentity Y' := by
    rw [f.powIdentity_11, hl, show (1 + z) ^ f.d = l by simpa [sub_eq_zero] using z2Impl]
  choose g e n using fun i => aevalEqSubring_2 hO (Y := (1 + z) • Y) (fun i => by simpa using h3.mul hO (h i)) h' (f.F i)
  have h5 : subringInProof_13 O (Matrix.of g).det (eval y f.arithmeticEqMvPolynomial) := by
    rw [EncPrimrecCondition.arithmeticEqMvPolynomial, RingHom.map_det, Matrix.det_fin_three, Matrix.det_fin_three]
    have maxLeMaxRightMap := fun i j k => ((n 0 i).mul hO (n 1 j)).mul hO (n 2 k)
    exact (((((maxLeMaxRightMap 0 1 2).intermediateFieldGt (maxLeMaxRightMap 0 2 1)).intermediateFieldGt (maxLeMaxRightMap 1 0 2)).add (maxLeMaxRightMap 1 2 0)).add (maxLeMaxRightMap 2 0 1)).intermediateFieldGt (maxLeMaxRightMap 2 1 0)
  exact ⟨1 + z, fun e => by simpa [e] using h3.mvPolynomialIdentity hO one_ne_zero, sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero
    (show (Matrix.of g).det ≠ 0 from fun e => by simpa [e] using h5.mvPolynomialIdentity hO hj) (funext fun i => (e i).symm.trans (sub_eq_zero.2 (congrFun h4 i).symm)))⟩

theorem PrImpl.existsDifferentiableOnEval (h : PrImpl m ι q) (f : EncPrimrecCondition κ 2) (φ : EncPrimrecCondition κ 1) (ι' : Fin 3 → addSubmonoidInProof κ 1) (m' : ℕ) (c : κ)
    (hι : ∀ i, (ι' i).IsHomogeneous m') (hc : c ≠ 0) (hs : ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) (t t' : Fin 2 → κ)
    (a a' : κ) (h1 : φ.eNNRealIdentity t' = a • φ.eNNRealIdentity t) (h2 : mvPolynomialEqAeval ι t' = a' • mvPolynomialEqAeval ι t) (hj : eval (mvPolynomialEqAeval ι t) f.arithmeticEqMvPolynomial ≠ 0) :
    ∃ a'' : κ, t' = a'' • t := by
  by_contra hn
  have p0 : mvPolynomialEqAeval ι t' ≠ 0 := fun e => hn ⟨0, (h.nz t' (congrFun e)).trans (zero_smul _ _).symm⟩
  obtain ⟨a0, y0Impl⟩ := smul_ne_zero_iff.1 (h2.symm.trans_ne p0)
  have t0 : t ≠ 0 := fun e => y0Impl (funext fun j => by
    have := mvPolynomialIdentity_14 (h.hom.1 j) (0 : κ) t
    rwa [zero_smul, zero_pow h.aIdentity.ne', zero_mul, ← e] at this)
  have hD : t' 0 * t 1 - t' 1 * t 0 ≠ 0 := fun e => hn (vIdentity_55 t0 e)
  obtain ⟨Ω, _, _, _, O, ε, hO, e1, e2⟩ := overLtTranscendental κ
  have finrankEqProd : ∀ (u v : Fin 2 → κ) (z : Ω) (ζ : κ), subringInProof_13 O z ζ → ∀ i, subringInProof_13 O (algebraMap κ Ω (u i) + algebraMap κ Ω (v i) * z)
      (u i + v i * ζ) := fun u v z ζ hz i => (subringAlgebraMap O _).add ((subringAlgebraMap O _).mul hO hz)
  obtain ⟨T, tNotMem, hT⟩ : ∃ T : Fin 2 → Ω, (∀ i, subringInProof_13 O (T i) (t i)) ∧ ∀ (H : addSubmonoidInProof κ 1) e, H.IsHomogeneous e → aeval T H = 0 →
      H = 0 := ⟨_, fun i => by simpa using finrankEqProd t t' ε 0 (subringIffValuation_2.2 e1) i, fun H e hH h0 => by_contra fun hH0 =>
    e2 ⟨mvPolynomialPolynomial t t' H, fun e => hH0 (hEqZero hH (fun e => hD (by linear_combination -e)) e), (polynomialEqAeval_2 t t' ε H).trans h0⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω, ∀ z, p.eval z =
      φ.eNNRealIdentity (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 0 * φ.eNNRealIdentity T 1 -
        φ.eNNRealIdentity (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 1 * φ.eNNRealIdentity T 0 :=
    ⟨(mvPolynomialPolynomial t' t (φ.F 0)).map (algebraMap κ Ω) * Polynomial.C (φ.eNNRealIdentity T 1) -
      (mvPolynomialPolynomial t' t (φ.F 1)).map (algebraMap κ Ω) * Polynomial.C (φ.eNNRealIdentity T 0), fun z => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, polynomialEqAeval_2]
        rfl⟩
  have valuationIdentity_7 : ∀ ζ : κ, subringInProof_13 O (p.eval (algebraMap κ Ω ζ)) (φ.eNNRealIdentity (fun i => t' i + t i * ζ) 0 * φ.eNNRealIdentity t 1 -
      φ.eNNRealIdentity (fun i => t' i + t i * ζ) 1 * φ.eNNRealIdentity t 0) := fun ζ => by
    have := fun i j => (subringAeval_3 hO (finrankEqProd t' t _ ζ (subringAlgebraMap O ζ)) (φ.F i)).mul hO (subringAeval_3 hO tNotMem (φ.F j))
    rw [hp]
    exact (this 0 1).intermediateFieldGt (this 1 0)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : κ, φ.eNNRealIdentity (fun i => t' i + t i * ζ) 0 * φ.eNNRealIdentity t 1 -
      φ.eNNRealIdentity (fun i => t' i + t i * ζ) 1 * φ.eNNRealIdentity t 0 ≠ 0 := by
    by_contra hc
    have h3 := hEqZero (φ.pullIsHomogeneous (((isHomogeneous_X κ 0).C_mul (φ.eNNRealIdentity t 1)).sub
      ((isHomogeneous_X κ 1).C_mul (φ.eNNRealIdentity t 0)))) hD (Polynomial.funext fun ζ => by
        refine (polynomialEqAeval_2 t' t ζ _).trans ((φ.aevalIdentity_22 _ _).trans ?_)
        simpa [mul_comm] using not_not.1 fun h => hc ⟨ζ, h⟩)
    rw [map_eq_zero_iff _ φ.injectivePull] at h3
    exact φ.valueNeZero_29 t0 (funext (Fin.forall_fin_two.2 ⟨by simpa using congrArg (eval ![0, 1]) h3,
      by simpa using congrArg (eval ![1, 0]) h3⟩))
  obtain ⟨z, z1Impl, z2Impl⟩ := submoduleEqAeval_3 (O := O) p ((O.valuation_le_one_iff _).2 (hO ζ)) (by
    have := valuationIdentity_7 0
    simp only [mul_zero, add_zero, map_zero, h1, Pi.smul_apply, smul_eq_mul] at this
    rw [(valuationIdentity_7 ζ).mvPolynomialIdentity hO hζ, ← subringIffValuation_2 (κ := κ)]
    convert this using 1
    ring)
  have hSubringIdentity_8 : ∀ i, subringInProof_13 O (algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) (t' i) := fun i => by
    simpa using finrankEqProd t' t z 0 (subringIffValuation_2.2 z1Impl) i
  rw [hp] at z2Impl
  replace hSubringIdentity_8 : ∀ i, subringInProof_13 O ((fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) i) (t' i) := hSubringIdentity_8
  generalize (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) = T' at z2Impl hSubringIdentity_8
  obtain ⟨ν, hν⟩ := vIdentity_55 (φ.valueNeZero_29 fun e : T = 0 => X_ne_zero _ (hT (X 0) 1 (isHomogeneous_X κ 0) (by simp [e]))) z2Impl
  have h4 : ∀ (U : Fin 2 → Ω) i, aeval (φ.eNNRealIdentity U) (ι' i) = algebraMap κ Ω c * f.eNNRealIdentity (mvPolynomialEqAeval ι U) i := fun U i => by
    rw [← φ.aevalIdentity_22, hs, map_mul, aeval_C, aeval_bind₁]
    rfl
  obtain ⟨μ, valueNeZero_2, hμ⟩ := existsNeIffSubringAeval hO f (Y := mvPolynomialEqAeval ι T) (Y' := algebraMap κ Ω a'⁻¹ • mvPolynomialEqAeval ι T') (fun i => subringAeval_3 hO tNotMem (ι i))
    (fun i => by
      have := (subringAlgebraMap O a'⁻¹).mul hO (subringAeval_3 hO hSubringIdentity_8 (ι i))
      rwa [show aeval t' (ι i) = a' * mvPolynomialEqAeval ι t i from congrFun h2 i, inv_mul_cancel_left₀ a0] at this) y0Impl hj
    (l := algebraMap κ Ω a'⁻¹ ^ f.d * ν ^ m') (by
      rw [f.powIdentity_11, mul_smul]
      refine congrArg _ (funext fun i => mul_left_cancel₀ ((map_ne_zero (algebraMap κ Ω)).2 hc) ?_)
      rw [← h4, hν, mvPolynomialIdentity_14 (hι i), h4]
      exact mul_left_comm _ _ _)
  rw [map_inv₀, inv_smul_eq_iff₀ ((map_ne_zero _).2 a0), smul_smul] at hμ
  obtain ⟨A, B, n, hA, hB, h5, h6Impl⟩ := h.fderivIdentity
  have h7 : ∀ U : Fin 2 → Ω, U 0 * aeval (mvPolynomialEqAeval ι U) A = U 1 * aeval (mvPolynomialEqAeval ι U) B := fun U => by
    have := congrArg (aeval U) h6Impl
    rwa [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
  have h8Impl := h7 T'
  rw [hμ, mvPolynomialIdentity_14 hA, mvPolynomialIdentity_14 hB] at h8Impl
  have h9Impl : aeval (mvPolynomialEqAeval ι T) A ≠ 0 := fun e => h5 ((h.mulIdentity_10 hA).1 (hT _ _ (hA.aeval ι h.hom.1) ((aeval_bind₁ T ι A).trans e)))
  have := (((hSubringIdentity_8 0).mul hO (tNotMem 1)).intermediateFieldGt ((hSubringIdentity_8 1).mul hO (tNotMem 0))).mvPolynomialIdentity hO hD
  rw [show T' 0 * T 1 - T' 1 * T 0 = 0 from mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (mul_ne_zero
    ((map_ne_zero (algebraMap κ Ω)).2 a0) valueNeZero_2)) h9Impl) (by
      linear_combination T 1 * h8Impl - T' 1 * (algebraMap κ Ω a' * μ) ^ n * h7 T), map_zero] at this
  exact zero_ne_one this

theorem PrImpl.map (h : PrImpl m ι q) (Ω : Type) [Field Ω] [Algebra κ Ω] :
    PrImpl m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q) := by
  refine ⟨⟨fun i => (h.hom.1 i).map _, h.hom.2.map _⟩, fun t ht => funext fun s => ?_,
    (ValuationHeightToolkit.ChowForms.irreducibleAlgebraMap h.prime.irreducible).prime, by rw [← map_bind₁, h.on, map_zero]⟩
  obtain ⟨N, r, -, hr⟩ := natDegreeEqZMod ι m h.hom.1 h.nz
  have := congrArg (fun P => eval t (MvPolynomial.map (algebraMap κ Ω) P)) (hr s)
  simp only [map_sum, map_mul, ht, mul_zero, Finset.sum_const_zero, map_pow, map_X, eval_X] at this
  exact (pow_eq_zero_iff'.1 this.symm).1

theorem aevalDistinct_2 : SpanAdjoinCondition := fun _ _ _ _ _ _ _ h => ⟨fun _ hG => h.mulIdentity_10 hG.2, fun _ _ _ _ ht => h.aevalDistinct_2 ht, fun _ h' => h.toPIdentity h',
  fun Ω _ _ _ => h.map Ω, h.existsDifferentiableOnEval⟩

end
end ProjectiveDynamics.CurveOrbitUltraproduct
