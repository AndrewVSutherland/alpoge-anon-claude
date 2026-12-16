import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.WittAuxiliaryPolynomials.EvalIdentityAevalCoeff
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ

noncomputable section

namespace Arithmetic.FixedDegree
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Fintype (card)

private lemma renameIdentity_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    mvPolynomialWittVector p K x (rename f P) = mvPolynomialWittVector p K (x ∘ f) P := by
  simp only [mvPolynomialWittVector, coe_eval₂Hom, eval₂_rename]

private lemma aevalEqCoeff_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolynomialWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolynomialWittVector, coe_eval₂Hom, eval₂_X]

private lemma matrixEqRename {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).det = rename e (matrixDependent ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [mvPolynomialWittVector_7, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, matrixDependent, AlgHom.map_det]
  rfl

private lemma aevalIdentityEqElimInr_3 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K a).coeff 0 = X (elimInr_2 m a) := by
  simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma aevalIdentityIdentity_29 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aevalIdentity p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (elimInr_6 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma evalEqAeval_6 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n M) (q : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WittVectorDegrees.PolynomialCondition (analyticAtMatrix p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvPolynomialInProof_86 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvPolynomialInProof_86
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have existsCongr : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, existsCongr]
  have hprodImpl : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have hpowImpl : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [hprodImpl, ← hpowImpl]
  ring

section Degrees
variable {σ τ K : Type} [Field K]

private lemma coeffLeAdd {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))

private lemma coeffLeMul {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffLeAdd ih hP c

private lemma coeffLeSum {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeffLeAdd (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c

end Degrees

private lemma pderivEqZero {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma totalDegreeBound_6 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma detLeCard_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodImpl : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma succPowSucc_3 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : PolynomialCondition w N P) (k : ℕ) : PolynomialCondition w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using PolynomialCondition.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private lemma finsuppEqSupport {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b = ∑ v ∈ b.support, b v * analyticAtMatrix p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def mvPolynomialInProof_179 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma coeffIdentity_25 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvPolynomialInProof_86 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvPolynomialInProof_179 p K D w Δ η b := by
  unfold mvPolynomialInProof_86
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvPolynomialInProof_179, smul_eq_C_mul, map_mul, mul_assoc]

private lemma coeffLePow (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * analyticAtMatrix p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((mvPolynomialInProof_86 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [coeffIdentity_25 p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [mvPolynomialInProof_179, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (coeffLeSum _ _ (fun v => b v * (B * analyticAtMatrix p v))
      (fun v _ c' => coeffLeMul (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * analyticAtMatrix p v) = B * Finsupp.weight (analyticAtMatrix p) b := by
          rw [finsuppEqSupport, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma unfoldMono (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolynomialCondition (analyticAtMatrix p) (analyticAtMatrix p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ N) :
    PolynomialCondition (analyticAtMatrix p) N (mvPolynomialInProof_86 p K D w Δ η q) := by
  unfold mvPolynomialInProof_86
  refine PolynomialCondition.mprInProof fun b hb => ?_
  refine ((PolynomialCondition.C 0 _).mul (PolynomialCondition.inlMemInr fun v _ => succPowSucc_3 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsuppEqSupport]
  exact hwt b hb

private lemma finsuppEqSum_6 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [mvPolynomialWittVector_3, hi']]
  simp [mvPolynomialWittVector_3]

private lemma finsuppBound_16 {p n M : ℕ} (b : Fin n × Fin M →₀ ℕ) :
    ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ Finsupp.weight (analyticAtMatrix p) b := by
  classical
  simp only [finsuppEqSum_6]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [analyticAtMatrix, smul_eq_mul]
  calc b (i, j) * p ^ ((j : ℕ) + 1) = b (i, j) * (1 * p ^ ((j : ℕ) + 1)) := by ring
    _ ≤ b (i, j) * (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

section weightInProof_6

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma qMemDep_2 {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private lemma qMemDep_4 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_3 p dep K ω γ) :
    Q ∈ submoduleDep_3 p dep K ω γ' :=
  depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha)

private lemma aEqZero_6 {r : K} {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (C r : idealMvPowerSeries K dep).support) :
    a = 0 := by
  classical
  rw [support_C] at ha
  split_ifs at ha <;> simp_all

private lemma depMembership_5 (r : K) : (C r : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 :=
  depIffSupport.2 fun _ ha => by rw [aEqZero_6 ha, asIdealEqP, map_zero]

private lemma prodMemDep_2 {α : Type} (s : Finset α) (f : α → idealMvPowerSeries K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDep p dep K ω (γ i) ∧ f i ∈ submoduleDep_3 p dep K ω (γ i)) :
    ∏ i ∈ s, f i ∈ submoduleDep p dep K ω (∑ i ∈ s, γ i) ∧ ∏ i ∈ s, f i ∈ submoduleDep_3 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact ⟨depMembership_5 1, depIffSupport_3.2 fun _ ha => by rw [aEqZero_6 ha, asIdealEqP, map_zero]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨mulMemDep (h i (by simp)).1 h1, mulMemDep_4 (h i (by simp)).2 h2⟩

private lemma depMembership_13 (v : elimInr dep) (c : ℕ) :
    (X v ^ c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω (c * (ω v.1.1 * natDegreeBound p v)) ∧
      (X v ^ c : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω (c * (ω v.1.1 * natDegreeBound p v)) := by
  classical
  have h : ∀ a ∈ (X v ^ c : idealMvPowerSeries K dep).support, asIdealEqP p ω a = c * (ω v.1.1 * natDegreeBound p v) := by
    intro a ha
    rw [X_pow_eq_monomial, support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
    subst ha
    simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
  exact ⟨depIffSupport.2 fun a ha => (h a ha).le, depIffSupport_3.2 fun a ha => (h a ha).ge⟩

end weightInProof_6

private lemma powIdentity_376 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) (j : Fin M) :
    natDegreeBound p (elimInr_6 M (a, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / (p : ℝ) ^ M := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']

private lemma elimInrEqPow_2 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) :
    natDegreeBound p (elimInr_2 M a) = 1 / (p : ℝ) ^ M := by
  change (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [zero_add, pow_one, pow_succ, div_mul_cancel_right₀ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero), one_div]

private lemma prodMemSum_13 {p : ℕ} [Fact p.Prime] {K τ α : Type} [Field K] [Fintype α]
    (M : ℕ) (t : α → τ) (c : α → Fin M → ℕ) :
    (∏ a, ∏ j : Fin M, X (elimInr_6 M (t a, j)) ^ c a j : idealMvPowerSeries K (fun _ : τ => M + 1)) ∈
        submoduleDep p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) ∧
      (∏ a, ∏ j : Fin M, X (elimInr_6 M (t a, j)) ^ c a j : idealMvPowerSeries K (fun _ : τ => M + 1)) ∈
        submoduleDep_3 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) := by
  have hγ : (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) =
      ∑ a, ∑ j : Fin M, (c a j : ℝ) * ((1 : τ → ℝ) (elimInr_6 M (t a, j)).1.1 *
      natDegreeBound p (elimInr_6 M (t a, j))) := by
    simp only [Pi.one_apply, one_mul, powIdentity_376]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hγ]
  exact prodMemDep_2 _ _ _ fun a _ => prodMemDep_2 _ _ _ fun j _ => depMembership_13 _ _

private lemma renameMemTotalDegree {p : ℕ} [Fact p.Prime] {K τ : Type} [Field K] {n : ℕ}
    (M : ℕ) (φ : Fin n → τ) (c : MvPolynomial (Fin n) K) :
    rename (fun i => elimInr_2 M (φ i)) c ∈
      submoduleDep p (fun _ : τ => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  rw [show rename (fun i => elimInr_2 M (φ i)) c = ∑ a ∈ c.support,
      rename (fun i => elimInr_2 M (φ i)) (monomial a (c.coeff a)) by
    rw [← map_sum, ← c.as_sum]]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [rename_monomial, monomial_eq]
  refine qMemDep_2 ?_ (mulMemDep (depMembership_5 _) (prodMemDep_2
    (a.mapDomain fun i => elimInr_2 M (φ i)).support _ _ fun v _ => depMembership_13 v _).1)
  rw [zero_add]
  change ∑ v ∈ (a.mapDomain fun i => elimInr_2 M (φ i)).support,
      ((a.mapDomain fun i => elimInr_2 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * natDegreeBound p v) ≤ _
  have hsum : ∑ v ∈ (a.mapDomain fun i => elimInr_2 M (φ i)).support,
      ((a.mapDomain fun i => elimInr_2 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * natDegreeBound p v) =
      (a.mapDomain fun i => elimInr_2 M (φ i)).sum
        (fun v e => (e : ℝ) * ((1 : τ → ℝ) v.1.1 * natDegreeBound p v)) := rfl
  rw [hsum, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp only [Pi.one_apply, one_mul, elimInrEqPow_2]
  rw [Finsupp.sum, ← Finset.sum_mul, ← div_eq_mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have h2 := le_totalDegree ha
  rw [Finsupp.sum] at h2
  exact_mod_cast h2

private lemma powBoundInProof_570 {n g l δ : ℕ} (hg : n ≤ g) (P : ℕ) :
    n * P + (n * ((l + 10 * g + 10) * P) + 2 * (g * 2 ^ l * (l + 10 * g + 10) * P) * (n * 2 ^ δ) +
      4 * (n + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10) * P)) +
      g * 2 ^ l * (l + 10 * g + 10) * P ≤
    10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) * P := by
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set A := 2 ^ δ with hA
  have hm : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hD1 : 1 ≤ D := by omega
  have a1 : n + n * D ≤ 2 * W := by
    calc n + n * D = n * (1 + D) := by ring
      _ ≤ g * (2 * D) := Nat.mul_le_mul hg (by omega)
      _ = 2 * (g * 1 * D) := by ring
      _ ≤ 2 * W := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : 2 * W * (n * A) ≤ 2 * W * ((g + 1) * (A + 1)) := Nat.mul_le_mul_left _ hB
  have a3 : 4 * (n + 1) * (A + 1) * W ≤ 4 * (g + 1) * (A + 1) * W := by gcongr
  have hB1 : 1 ≤ (g + 1) * (A + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have a4Impl : W ≤ (g + 1) * (A + 1) * W := Nat.le_mul_of_pos_left _ hB1
  have inner : n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W ≤
      10 * (g + 1) * (A + 1) * W := by nlinarith
  calc n * P + (n * (D * P) + 2 * (W * P) * (n * A) + 4 * (n + 1) * (A + 1) * (W * P)) + W * P
        = (n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W) * P := by ring
    _ ≤ 10 * (g + 1) * (A + 1) * W * P := Nat.mul_le_mul_right _ inner

private lemma evalMemCard_2 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K]
    [Finite σ] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν (MatrixCoeffCarrier K (M + 1) (σ ⊕ ν)))
    (f : MvPolynomial (Fin n) K →+* MatrixCoeffCarrier K (M + 1) (σ ⊕ ν))
    (hf : ∀ c, f c ∈ submoduleDep p (fun _ : σ ⊕ ν => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M))
    (g : Fin n × Fin M → MatrixCoeffCarrier K (M + 1) (σ ⊕ ν))
    (hgν : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1))
    (finiteIndexInProof_21 : ∀ s (j : Fin M), g (e (.inl s), j) = X (elimInr_6 M (.inl s, j)))
    (L V k : ℕ) (b : Fin n × Fin M →₀ ℕ) (c : MvPolynomial (Fin n) K)
    (hL : ∀ i, L * p ^ M ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b)
    (hV : ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ V * p ^ M) (hVLeK : V ≤ k)
    (hTotalDegreeLePow : c.totalDegree + V * p ^ M ≤ k * p ^ M) :
    eval₂ f g (monomial b c) ∈ maximalIdealIdentity p K (M + 1) ((card ν * L : ℕ) : ℝ) k R *
      submoduleDep p (fun _ : σ ⊕ ν => M + 1) K 1 k := by
  classical
  have := Fintype.ofFinite σ
  have hP : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  have hsplit : ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b =
      ∑ s : σ, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inl s))) b +
        ∑ k' : ν, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inr k'))) b := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hValueNonneg_75 : ∑ s : σ, ∑ j : Fin M, b (e (.inl s), j) * p ^ ((j : ℕ) + 1) =
      ∑ s : σ, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inl s))) b := by simp only [finsuppEqSum_6]
  have hLogHeightEqSumNonneg : ∑ k' : ν, ∑ j : Fin M, b (e (.inr k'), j) * p ^ ((j : ℕ) + 1) =
      ∑ k' : ν, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inr k'))) b := by simp only [finsuppEqSum_6]
  have hCardEqBy_96 : card ν * L * p ^ M ≤ ∑ k' : ν, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inr k'))) b := by
    calc card ν * L * p ^ M = ∑ cardCardUniv : ν, L * p ^ M := by simp [Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun k' _ => hL _
  obtain ⟨hMulEqCastLe, hWeight_5⟩ := prodMemSum_13 (p := p) (K := K) (τ := ν) M (fun k' => k')
    (fun k' j => b (e (.inr k'), j))
  obtain ⟨hBBound_11, -⟩ := prodMemSum_13 (p := p) (K := K) (τ := σ ⊕ ν) M Sum.inl
    (fun s j => b (e (.inl s), j))
  rw [hLogHeightEqSumNonneg] at hMulEqCastLe hWeight_5
  rw [hValueNonneg_75] at hBBound_11
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)), Fintype.prod_sum_type]
  simp only [hgν, finiteIndexInProof_21]
  have logHeightLeFinrank : ∏ k' : ν, ∏ j : Fin M, ((R k').coeff ((j : ℕ) + 1)) ^ b (e (.inr k'), j) =
      ev K (fun _ : ν => M + 1) R
        (∏ k' : ν, ∏ j : Fin M, X (elimInr_6 M (k', j)) ^ b (e (.inr k'), j)) := by
    simp only [map_prod, map_pow, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqCoeff]
    rfl
  rw [logHeightLeFinrank, show ∀ x y z : MatrixCoeffCarrier K (M + 1) (σ ⊕ ν), x * (y * z) = z * (x * y) from
    fun x y z => by ring]
  refine Submodule.mul_mem_mul ⟨_, Submodule.mem_inf.2 ⟨qMemDep_4 ?_ hWeight_5, qMemDep_2 ?_ hMulEqCastLe⟩,
    rfl⟩ (qMemDep_2 ?_ (mulMemDep (hf c) hBBound_11))
  · rw [le_div_iff₀ hP]
    exact_mod_cast hCardEqBy_96
  · rw [div_le_iff₀ hP]
    exact_mod_cast (show _ ≤ k * p ^ M by
      have := Nat.mul_le_mul_right (p ^ M) hVLeK
      omega)
  · rw [← add_div, div_le_iff₀ hP]
    exact_mod_cast (show c.totalDegree + _ ≤ k * p ^ M by omega)

theorem coeffCard (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K]
    [Fintype σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ)
    (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
    (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      mvPolynomialWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
      (mvPolynomialWittVector p K x (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).det).coeff 0 ^
          (2 * analyticAtMatrix p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolynomialWittVector p K x (mvPolynomialWittVector_7 e ρ v'.1)).coeff (v'.2 + 1)) (η v))
    (polynomialCondition_13 : ∀ v, PolynomialCondition (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * analyticAtMatrix p v)
    (hg : card (σ ⊕ ν) ≤ g) (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ)
    (q : mvPolynomialWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hq : ∀ b, q.coeff b ∈ submoduleMvPolynomial_2 p K (card (σ ⊕ ν)) (2 ^ l))
    (hw : PolynomialCondition (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q)
    (hvan : ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
      (mvPolynomialInProof_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
        (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) η q).coeff b = 0) :
    AevalIdentityMatrixDependent_2 p (2 ^ l) ρ (card ν * (l - y - 4))
      (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)))
      (supportRename p K e (2 ^ l) (l + 10 * g + 10) q) := by
  classical
  set U := ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : Pt p (Fin (card (σ ⊕ ν))) (MatrixCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (mvPolynomialWittVector p K x (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).det).coeff 0 =
      (mvPolynomialWittVector p K U (matrixDependent ρ)).coeff 0 := by
    rw [matrixEqRename, renameIdentity_2, hxe]
  have weierstrassCurve_32 : aeval (fun l => (x l).coeff 0) (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) =
      (mvPolynomialWittVector p K x (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).det).coeff 0 :=
    aevalEqCoeff_3 x _
  have hlift : (mvPolynomialWittVector p K U (matrixDependent ρ)).coeff 0 ^
        (2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)) *
        supportRename p K e (2 ^ l) (l + 10 * g + 10) q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolynomialWittVector p K x (mvPolynomialWittVector_7 e ρ v'.1)).coeff (v'.2 + 1))
        (mvPolynomialInProof_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
          (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) η q) := by
    generalize g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l = w at hw ⊢
    generalize l + 10 * g + 10 = D
    rw [evalEqAeval_6 _ _ _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [weierstrassCurve_32]; exact hη _ x v) hw, weierstrassCurve_32, hΔ]
    refine congrArg (fun t => _ * t) ?_
    unfold supportRename
    refine Finset.sum_congr rfl fun b _ => ?_
    have hAevalIdentity_4 : (aeval fun i => (X (elimInr_2 (2 ^ l) (e.symm i)) :
        MatrixCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν))) = rename fun i => elimInr_2 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp
    simp only [hx, hU, aevalIdentityEqElimInr_3, aevalIdentityIdentity_29, hAevalIdentity_4]
  set R := mvPolynomialInProof_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
    (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) η q with hR
  have hf : ∀ i, (mvPolynomialWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolynomialWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hJImpl : (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)).totalDegree ≤
      card (σ ⊕ ν) * 2 ^ δ := by
    unfold mvPolynomialInProof_85
    refine (totalDegreeBound_6 _ _).trans (detLeCard_2 _ _ fun i j => ?_)
    exact (pderivEqZero _ _).trans (hf i)
  have hPolynomialIntegral : ∀ b, (q.coeff b).totalDegree ≤ card (σ ⊕ ν) * p ^ 2 ^ l := by
    intro b
    have hmem := (mem_restrictSupport_iff K).1 (hq b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => p ^ 2 ^ l) fun i _ => hmem ha i).trans (by simp)
  have hIsWeightedHomogeneousGtOne : PolynomialCondition (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) R :=
    unfoldMono p K _ _ _ _ η q (fun v => (polynomialCondition_13 v).1) (fun b hb => hw b hb)
  have hfl : ∀ c : MvPolynomial (Fin (card (σ ⊕ ν))) K,
      (aeval fun l => (x l).coeff 0).toRingHom c ∈
        submoduleDep p (fun _ : σ ⊕ ν => 2 ^ l + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ 2 ^ l) := by
    intro c
    have hAevalIdentity_4 : (aeval fun i => (x i).coeff 0 :
        MvPolynomial (Fin (card (σ ⊕ ν))) K →ₐ[K] MatrixCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν)) =
        rename fun i => elimInr_2 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp [hx, hU, aevalIdentityEqElimInr_3]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hAevalIdentity_4]
    exact renameMemTotalDegree (2 ^ l) e.symm c
  have hk : 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) := by
    have h1 : 1 ≤ (g + 1) * (2 ^ δ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        10 * ((g + 1) * (2 ^ δ + 1)) * (g * 2 ^ l * (l + 10 * g + 10)) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = _ := by ring
  refine ⟨2 * (g * 2 ^ l * (l + 10 * g + 10)), hk, ?_⟩
  rw [show 2 * (g * 2 ^ l * (l + 10 * g + 10)) * p ^ 2 ^ l =
    2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) by ring, hlift]
  rw [show R = ∑ b ∈ R.support, monomial b (R.coeff b) from R.as_sum, eval₂_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hallImpl : ¬ ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
    fun h => (mem_support_iff.1 hb) (hvan b h)
  simp only [not_exists, not_lt] at hallImpl
  have h1 := coeffLePow p K (l + 10 * g + 10)
    (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (card (σ ⊕ ν) * p ^ 2 ^ l)
    (card (σ ⊕ ν) * 2 ^ δ) (4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1)) _ η q hPolynomialIntegral hJImpl
    (fun v c => (polynomialCondition_13 v).2 c) (fun b hb => hw b hb) b
  have h2 := powBoundInProof_570 (n := card (σ ⊕ ν)) (g := g) (l := l) (δ := δ) hg (p ^ 2 ^ l)
  refine evalMemCard_2 e (fun i => mvPolynomialWittVector p K U (ρ i)) _ hfl _ (fun k j => ?_)
    (fun s j => ?_) (l - y - 4) (g * 2 ^ l * (l + 10 * g + 10)) _ b (R.coeff b) (fun i => ?_)
    ((finsuppBound_16 b).trans (hIsWeightedHomogeneousGtOne b hb)) (Nat.le_mul_of_pos_left _ ?_)
    ((Nat.add_le_add_right h1 _).trans h2)
  · simp only [hx]
    rw [show mvPolynomialWittVector_7 e ρ (e (.inr k)) = rename e (ρ k) by simp [mvPolynomialWittVector_7],
      renameIdentity_2, hxe]
  · simp only [hx]
    rw [show mvPolynomialWittVector_7 e ρ (e (.inl s)) = X (e (.inl s)) by simp [mvPolynomialWittVector_7]]
    simp only [mvPolynomialWittVector, coe_eval₂Hom, eval₂_X, Equiv.symm_apply_apply]
    exact aevalIdentityIdentity_29 (2 ^ l) (Sum.inl s) j
  · rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (hallImpl i)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)

end Arithmetic.FixedDegree
