import Mathlib

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.Q
open Filter Topology Polynomial

variable {d : Type}

def subringMvPolynomial_3 (K : Subfield ℂ) (P : MvPolynomial d ℂ) : Prop := ∀ m, P.coeff m ∈ K
def CoeffPolynomialCondition (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, subringMvPolynomial_3 K (P.coeff n)
def ev (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ := (P.map (MvPolynomial.eval w)).eval y
def AnalyticAtCondition_3 [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ CoeffPolynomialCondition K P ∧ ∀ᶠ w in 𝓝 a, ev P w (ψ w) = 0

variable {K : Subfield ℂ}
def up (d : Type) (K : Subfield ℂ) : MvPolynomial d K →+* MvPolynomial d ℂ := MvPolynomial.map K.subtype

theorem injectiveInProof_26 : Function.Injective (up d K) := MvPolynomial.map_injective _ K.subtype.injective

theorem coeffIff_3 {P : MvPolynomial d ℂ} : subringMvPolynomial_3 K P ↔ P ∈ Set.range (up d K) := by
  refine ⟨fun h => ⟨∑ m ∈ P.support, MvPolynomial.monomial m ⟨_, h m⟩, ?_⟩, ?_⟩
  · simp [up, MvPolynomial.map_monomial]
  · rintro ⟨P, rfl⟩ m
    rw [up, MvPolynomial.coeff_map]
    exact (P.coeff m).2

theorem polynomialIff_11 {P : Polynomial (MvPolynomial d ℂ)} : CoeffPolynomialCondition K P ↔ ∃ P₀ : Polynomial (MvPolynomial d K), P₀.map (up d K) = P := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact forall_congr' fun n => coeffIff_3

theorem mvPolynomialIdentity_176 (w : d → ℂ) (p : MvPolynomial d K) : MvPolynomial.eval w (up d K p) = MvPolynomial.aeval w p := by
  rw [up, MvPolynomial.eval_map]
  rfl

theorem hNeDerivative {R : Type} [CommRing R] [IsDomain R] [CharZero R] (P : R[X]) (hP : P ≠ 0) :
    ∃ (Q u v : R[X]) (h : R) (n : ℕ), h ≠ 0 ∧ Q ≠ 0 ∧ 0 < n ∧ P ∣ Q ^ n ∧ u * Q + v * derivative Q = C h := by
  let F := FractionRing R
  have inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  haveI : CharZero F := charZero_of_injective_algebraMap inj
  have aEqB_10 := Polynomial.map_injective _ inj
  have cl : ∀ p : F[X], ∃ (b : R) (q : R[X]), b ≠ 0 ∧ q.map (algebraMap R F) = C (algebraMap R F b) * p := fun p => by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    exact ⟨b, _, nonZeroDivisors.ne_zero hb, by rw [e, Algebra.smul_def]; rfl⟩
  obtain ⟨q, n, sq, -, s, hs⟩ := exists_squarefree_dvd_pow_of_ne_zero ((Polynomial.map_ne_zero_iff inj).2 hP)
  obtain ⟨x, y, hxy⟩ := (separable_def' q).1 (PerfectField.separable_iff_squarefree.2 sq)
  obtain ⟨b, Q, b0Impl, hQ⟩ := cl q
  obtain ⟨c, S, c0, hS⟩ := cl s
  obtain ⟨e, X', e0, hX⟩ := cl x
  obtain ⟨f, Y', pairIdentity, hY⟩ := cl y
  refine ⟨C c * Q, C f * X', C e * Y', e * f * c * b, n + 1, by simp [*], mul_ne_zero (C_ne_zero.2 c0) fun k => ?_,
    n.succ_pos, ⟨S * Q * C (c ^ n * b ^ n), aEqB_10 ?_⟩, aEqB_10 ?_⟩
  · rw [k, Polynomial.map_zero] at hQ
    exact mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff _ inj).2 b0Impl)) sq.ne_zero hQ.symm
  · simp only [Polynomial.map_pow, Polynomial.map_mul, map_C, hQ, hS, map_mul, map_pow]
    linear_combination (C (algebraMap R F c) ^ (n + 1) * C (algebraMap R F b) ^ (n + 1) * q) * hs
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hQ, hX, hY, map_mul, derivative_C_mul]
    linear_combination (C (algebraMap R F e) * C (algebraMap R F f) * C (algebraMap R F c) *
      C (algebraMap R F b)) * hxy

theorem polynomialNeLeadingCoeff {ι : Type} [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)) (hP : ∀ j, P j ≠ 0 ∧ CoeffPolynomialCondition K (P j)) :
    ∃ (Q : ι → Polynomial (MvPolynomial d ℂ)) (h : MvPolynomial d ℂ), h ≠ 0 ∧ subringMvPolynomial_3 K h ∧ ∀ j, (Q j).leadingCoeff ∣ h ∧
      CoeffPolynomialCondition K (Q j) ∧ (∃ n, 0 < n ∧ P j ∣ Q j ^ n) ∧
      ∃ u v, CoeffPolynomialCondition K u ∧ CoeffPolynomialCondition K v ∧ u * Q j + v * derivative (Q j) = C h := by
  choose P₀ e using fun j => polynomialIff_11.1 (hP j).2
  choose Q u v h n h0 LatticeSubmoduleCondition n0 natDegreeBound sp using fun j => hNeDerivative (P₀ j) fun k => (hP j).1 (by rw [← e, k, Polynomial.map_zero])
  refine ⟨fun j => (Q j).map (up d K), up d K (∏ j, h j * (Q j).leadingCoeff), (map_ne_zero_iff _ injectiveInProof_26).2
    (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (h0 j) (leadingCoeff_ne_zero.2 (LatticeSubmoduleCondition j))),
    coeffIff_3.2 ⟨_, rfl⟩, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => h j * (Q j).leadingCoeff) (Finset.mem_univ j)
  refine ⟨?_, polynomialIff_11.2 ⟨_, rfl⟩, ⟨n j, n0 j, ?_⟩, _, _, polynomialIff_11.2 ⟨C ((Q j).leadingCoeff * c) * u j, rfl⟩,
    polynomialIff_11.2 ⟨C ((Q j).leadingCoeff * c) * v j, rfl⟩, ?_⟩
  · rw [leadingCoeff_map_of_injective injectiveInProof_26, hc]
    exact map_dvd _ ((dvd_mul_left _ _).mul_right _)
  · rw [← e, ← Polynomial.map_pow]
    exact Polynomial.map_dvd _ (natDegreeBound j)
  · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, ← map_C, hc, mul_assoc (h j),
      C_mul (a := h j), ← sp j]
    congr 1
    ring

def algebraMapIdentity_6 (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ℂ :=
  P.eval₂ (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) y

theorem aevalIdentity_51 (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ev (P.map (up d K)) w y = algebraMapIdentity_6 P w y := by
  rw [ev, algebraMapIdentity_6, Polynomial.map_map, eval_map]
  congr 1
  exact RingHom.ext (mvPolynomialIdentity_176 w)

variable [Fintype d] {a : d → ℂ}

def idealIdentity (K : Subfield ℂ) (a : d → ℂ) : MvPolynomial d K →+* Germ (𝓝 a) ℂ :=
  (Germ.coeRingHom _).comp (RingHom.pi fun w => (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ))

theorem analyticAtIff_4 {ψ : (d → ℂ) → ℂ} : AnalyticAtCondition_3 K a ψ ↔ AnalyticAt ℂ ψ a ∧ ∃ P : Polynomial (MvPolynomial d K), P ≠ 0 ∧
    ∀ᶠ w in 𝓝 a, algebraMapIdentity_6 P w (ψ w) = 0 := by
  refine and_congr_right fun _ => ⟨fun ⟨P, h0, h1, h2⟩ => ?_, fun ⟨P, h0, h2⟩ =>
    ⟨_, (Polynomial.map_ne_zero_iff injectiveInProof_26).2 h0, polynomialIff_11.2 ⟨P, rfl⟩, by simpa only [aevalIdentity_51] using h2⟩⟩
  obtain ⟨P, rfl⟩ := polynomialIff_11.1 h1
  exact ⟨P, fun k => h0 (by rw [k, Polynomial.map_zero]), by simpa only [aevalIdentity_51] using h2⟩

theorem analyticAtIff_3 {ψ : (d → ℂ) → ℂ} : AnalyticAtCondition_3 K a ψ ↔ AnalyticAt ℂ ψ a ∧
    @IsAlgebraic (MvPolynomial d K) _ _ _ (idealIdentity K a).toAlgebra (ψ : Germ (𝓝 a) ℂ) := by
  rw [analyticAtIff_4]
  refine and_congr_right fun _ => exists_congr fun P => and_congr_right fun _ => ?_
  show _ ↔ P.eval₂ (idealIdentity K a) (Germ.coeRingHom _ ψ) = Germ.coeRingHom (𝓝 a) 0
  rw [idealIdentity, ← hom_eval₂]
  refine Iff.trans ?_ Germ.coe_eq.symm
  refine eventually_congr (Eventually.of_forall fun w => Eq.congr_left ?_)
  exact (hom_eval₂ P (RingHom.pi fun w => ((MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) : MvPolynomial d K →+* ℂ))
    (Pi.evalRingHom (fun _ => ℂ) w) ψ).symm

theorem analyticOnNhdGtMvPolynomial (p : MvPolynomial d K) (w : d → ℂ) : AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) w := by
  simp only [← mvPolynomialIdentity_176]
  exact AnalyticOnNhd.eval_mvPolynomial _ w trivial

def subringInProof_45 (K : Subfield ℂ) (a : d → ℂ) : Subring ((d → ℂ) → ℂ) where
  carrier := {ψ | AnalyticAtCondition_3 K a ψ}
  mul_mem' h k := by
    letI := (idealIdentity K a).toAlgebra
    exact analyticAtIff_3.2 ⟨h.1.mul k.1, (analyticAtIff_3.1 h).2.mul (analyticAtIff_3.1 k).2⟩
  add_mem' h k := by
    letI := (idealIdentity K a).toAlgebra
    exact analyticAtIff_3.2 ⟨h.1.add k.1, (analyticAtIff_3.1 h).2.add (analyticAtIff_3.1 k).2⟩
  neg_mem' h := by
    letI := (idealIdentity K a).toAlgebra
    exact analyticAtIff_3.2 ⟨h.1.neg, (analyticAtIff_3.1 h).2.neg⟩
  one_mem' := by
    letI := (idealIdentity K a).toAlgebra
    exact analyticAtIff_3.2 ⟨analyticAt_const, isAlgebraic_one⟩
  zero_mem' := by
    letI := (idealIdentity K a).toAlgebra
    exact analyticAtIff_3.2 ⟨analyticAt_const, isAlgebraic_zero⟩

theorem mvPolynomialMemSubring (p : MvPolynomial d K) : (fun w => MvPolynomial.aeval w p) ∈ subringInProof_45 K a := by
  letI := (idealIdentity K a).toAlgebra
  exact analyticAtIff_3.2 ⟨analyticOnNhdGtMvPolynomial p a, isAlgebraic_algebraMap p⟩

theorem subringMembership_46 {φ ψ : (d → ℂ) → ℂ} (h : φ ∈ subringInProof_45 K a) (e : φ =ᶠ[𝓝 a] ψ) : ψ ∈ subringInProof_45 K a :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ k => k.2 ▸ k.1⟩

theorem subringMembership_11 {ψ : (d → ℂ) → ℂ} (h : ψ ∈ subringInProof_45 K a) (h0 : ψ a ≠ 0) : (fun w => (ψ w)⁻¹) ∈ subringInProof_45 K a := by
  obtain ⟨h1, P, h2, h3⟩ := analyticAtIff_4.1 h
  refine analyticAtIff_4.2 ⟨h1.inv h0, P.reverse, by simpa using h2, ?_⟩
  filter_upwards [h3, h1.continuousAt.eventually_ne h0] with w k1Impl k2Impl
  letI := invertibleOfNonzero k2Impl
  exact (eval₂_reverse_eq_zero_iff _ (ψ w) P).2 k1Impl

theorem subringMembership_72 {ψ : (d → ℂ) → ℂ} (h : ψ ∈ subringInProof_45 K a) (P : Polynomial (MvPolynomial d K)) :
    (fun w => algebraMapIdentity_6 P w (ψ w)) ∈ subringInProof_45 K a := by
  have := sum_mem (S := subringInProof_45 K a) (t := P.support) fun n _ => mul_mem (mvPolynomialMemSubring (P.coeff n)) (pow_mem h n)
  convert this using 1
  funext w
  simp [algebraMapIdentity_6, eval₂_eq_sum, Polynomial.sum]

theorem subringIffValuation_2 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ subringInProof_45 K a) (h0 : ψ a = 0) :
    ∀ᶠ w in 𝓝 a, ψ w = 0 := by
  obtain ⟨-, P, h2, h3⟩ := analyticAtIff_4.1 h
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h2 0
  rw [C_0, sub_zero] at e hR
  have : algebraMapIdentity_6 R a (ψ a) ≠ 0 := by
    rw [h0, algebraMapIdentity_6, eval₂_at_zero]
    exact fun k => hR (X_dvd_iff.2 (ha.eq_zero_of_aeval_eq_zero _ k))
  filter_upwards [h3, (subringMembership_72 h R).1.continuousAt.eventually_ne this] with w k1Impl k2Impl
  rw [e, algebraMapIdentity_6, eval₂_mul, eval₂_X_pow] at k1Impl
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 k1Impl).resolve_right k2Impl)

theorem mvPolynomialGt_38 (p : MvPolynomial d K) (z : d → ℂ) (D : Derivation ℚ ℂ ℂ) (hD : ∀ t ∈ K, D t = 0) :
    D (MvPolynomial.aeval z p) = fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z fun i => D (z i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : D (algebraMap K ℂ c) = 0 := hD c c.2
    simp [this]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rw [fderiv_fun_add (analyticOnNhdGtMvPolynomial p z).differentiableAt (analyticOnNhdGtMvPolynomial q z).differentiableAt]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    rw [fderiv_fun_mul (analyticOnNhdGtMvPolynomial p z).differentiableAt (differentiableAt_apply i z), (hasFDerivAt_apply i z).fderiv]
    rfl

theorem mvPolynomialGt_50 [DecidableEq d] (p : MvPolynomial d K) (i : d) :
    (fun z => fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z (Pi.single i 1)) ∈ subringInProof_45 K a := by
  induction p using MvPolynomial.induction_on with
  | C c => exact subringMembership_46 (zero_mem (subringInProof_45 K a)) (Eventually.of_forall fun z => by simp)
  | add p q hp hq =>
    refine subringMembership_46 (add_mem hp hq) (Eventually.of_forall fun z => ?_)
    simp only [map_add]
    rw [fderiv_fun_add (analyticOnNhdGtMvPolynomial p z).differentiableAt (analyticOnNhdGtMvPolynomial q z).differentiableAt]
    rfl
  | mul_X p j hp =>
    refine subringMembership_46 (add_mem (mvPolynomialMemSubring (if j = i then p else 0)) (mul_mem (mvPolynomialMemSubring (.X j)) hp))
      (Eventually.of_forall fun z => ?_)
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [fderiv_fun_mul (analyticOnNhdGtMvPolynomial p z).differentiableAt (differentiableAt_apply j z), (hasFDerivAt_apply j z).fderiv]
    by_cases h : j = i <;> simp [h]

theorem differentialEqAevalAeval (P : Polynomial (MvPolynomial d K)) {ψ : (d → ℂ) → ℂ} {z : d → ℂ} (h : DifferentiableAt ℂ ψ z)
    (t : d → ℂ) : fderiv ℂ (fun w => algebraMapIdentity_6 P w (ψ w)) z t = algebraMapIdentity_6 (derivative P) z (ψ z) * fderiv ℂ ψ z t +
      ∑ n ∈ P.support, ψ z ^ n * fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w (P.coeff n)) z t := by
  have e : (fun w => algebraMapIdentity_6 P w (ψ w)) = fun w => ∑ n ∈ P.support, MvPolynomial.aeval w (P.coeff n) * ψ w ^ n := by
    funext w
    simp [algebraMapIdentity_6, eval₂_eq_sum, Polynomial.sum]
  rw [e, (HasFDerivAt.fun_sum fun n _ => (analyticOnNhdGtMvPolynomial (P.coeff n) z).differentiableAt.hasFDerivAt.fun_mul
    (h.hasFDerivAt.pow n)).fderiv]
  simp [algebraMapIdentity_6, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem derivativeIdentity_11 (P : Polynomial (MvPolynomial d K)) (z : d → ℂ) (y : ℂ) (D : Derivation ℚ ℂ ℂ) :
    D (algebraMapIdentity_6 P z y) = algebraMapIdentity_6 (derivative P) z y * D y + ∑ n ∈ P.support, y ^ n * D (MvPolynomial.aeval z (P.coeff n)) := by
  have e : algebraMapIdentity_6 P z y = ∑ n ∈ P.support, MvPolynomial.aeval z (P.coeff n) * y ^ n := by
    simp [algebraMapIdentity_6, eval₂_eq_sum, Polynomial.sum]
  rw [e]
  simp [algebraMapIdentity_6, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem derivativeDistinct_4 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ subringInProof_45 K a) :
    ∃ Q : Polynomial (MvPolynomial d K), algebraMapIdentity_6 (derivative Q) a (ψ a) ≠ 0 ∧ ∀ᶠ w in 𝓝 a, algebraMapIdentity_6 Q w (ψ w) = 0 := by
  obtain ⟨-, P, h2, h3⟩ := analyticAtIff_4.1 h
  obtain ⟨Q, u, v, c, n, c0, -, -, ⟨s, hs⟩, e⟩ := hNeDerivative P h2
  have k : ∀ᶠ w in 𝓝 a, algebraMapIdentity_6 Q w (ψ w) = 0 := h3.mono fun w k => by
    have := congrArg (fun R => algebraMapIdentity_6 R w (ψ w)) hs
    simp only [algebraMapIdentity_6, eval₂_mul, eval₂_pow] at this k ⊢
    rw [k, zero_mul] at this
    exact eq_zero_of_pow_eq_zero this
  refine ⟨Q, fun mvPolynomialInProof => c0 (ha.eq_zero_of_aeval_eq_zero _ ?_), k⟩
  have k1Impl := k.self_of_nhds
  have := congrArg (fun R => algebraMapIdentity_6 R a (ψ a)) e
  simp only [algebraMapIdentity_6, eval₂_mul, eval₂_add, eval₂_C] at this mvPolynomialInProof k1Impl
  rw [mvPolynomialInProof, k1Impl, mul_zero, mul_zero, add_zero] at this
  exact this.symm

theorem fderivMemSubring [DecidableEq d] (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ subringInProof_45 K a) (i : d) :
    (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ subringInProof_45 K a := by
  obtain ⟨Q, q0, q1Impl⟩ := derivativeDistinct_4 ha h
  refine subringMembership_46 (mul_mem (neg_mem (subringMembership_11 (subringMembership_72 h (derivative Q)) q0)) (sum_mem (t := Q.support) fun n _ =>
    mul_mem (pow_mem h n) (mvPolynomialGt_50 (Q.coeff n) i))) ?_
  filter_upwards [q1Impl.eventually_nhds, h.1.eventually_analyticAt, (subringMembership_72 h _).1.continuousAt.eventually_ne q0]
    with w k1Impl k2Impl k3
  have := differentialEqAevalAeval Q k2Impl.differentiableAt (Pi.single i 1)
  rw [(show (fun w => algebraMapIdentity_6 Q w (ψ w)) =ᶠ[𝓝 w] fun _ => 0 from k1Impl).fderiv_eq] at this
  simp only [Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.pow_apply]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at this
  field_simp
  linear_combination this

theorem fderivIdentity_24 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ subringInProof_45 K a) (D : Derivation ℚ ℂ ℂ)
    (hD : ∀ t ∈ K, D t = 0) : D (ψ a) = fderiv ℂ ψ a fun i => D (a i) := by
  obtain ⟨Q, q0, q1Impl⟩ := derivativeDistinct_4 ha h
  have e1 := differentialEqAevalAeval Q h.1.differentiableAt fun i => D (a i)
  have e2 := derivativeIdentity_11 Q a (ψ a) D
  rw [(show (fun w => algebraMapIdentity_6 Q w (ψ w)) =ᶠ[𝓝 a] fun _ => 0 from q1Impl).fderiv_eq] at e1
  rw [q1Impl.self_of_nhds, map_zero] at e2
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, ← mvPolynomialGt_38 _ a D hD] at e1
  exact mul_left_cancel₀ q0 (by linear_combination e1 - e2)

theorem subringAlgebraMap {t : ℂ} (h : t ∈ K) : (fun _ => t) ∈ subringInProof_45 K a := by
  exact subringMembership_46 (mvPolynomialMemSubring (MvPolynomial.C (⟨t, h⟩ : K))) (Eventually.of_forall fun z => MvPolynomial.aeval_C _ _)

theorem subringMembership_41 (i : d) : (fun w => w i) ∈ subringInProof_45 K a := by simpa using mvPolynomialMemSubring (K := K) (a := a) (MvPolynomial.X i)

end OptimalSubvarieties.UniformizingMaps.Q
