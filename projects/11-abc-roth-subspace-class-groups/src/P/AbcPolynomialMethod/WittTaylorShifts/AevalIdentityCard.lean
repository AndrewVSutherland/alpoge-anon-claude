import P.AbcPolynomialMethod.WittTaylorShifts.ArithmeticCondition2

section

noncomputable section

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps

open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Fintype (card)

private lemma renameIdentity_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    SharpInequalityReduction.mvPolynomialWittVector p K x (rename f P) = SharpInequalityReduction.mvPolynomialWittVector p K (x ∘ f) P := by
  simp only [SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom, eval₂_rename]

private lemma aevalEqCoeff_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (SharpInequalityReduction.mvPolynomialWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [SharpInequalityReduction.mvPolynomialWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom, eval₂_X]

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
  simp only [aevalIdentity, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma aevalIdentityIdentity_29 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aevalIdentity p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (elimInr_6 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [aevalIdentity, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma evalEqAeval_6 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n M) (q :
        SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * SharpInequalityReduction.elimInProof_12 p v) * y v = eval₂ (aeval x₀).toRingHom g (η
        v))
    (hw : WittVectorDegrees.PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvPolynomialInProof_86 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b)) * ∏ v ∈ b.support,
            y v ^ b v := by
  unfold mvPolynomialInProof_86
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have existsCongr : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * SharpInequalityReduction.elimInProof_12 p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, existsCongr]
  have hprodImpl : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * SharpInequalityReduction.elimInProof_12 p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have hpowImpl : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [hprodImpl, ← hpowImpl]
  ring

section Degree

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma submoduleDepBound_3 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_3 p dep K ω γ) :
    Q ∈ submoduleDep_3 p dep K ω γ' :=
  depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha)

private lemma depMemSubmoduleDep_6 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω 0 := by
  classical
  refine depIffSupport_3.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [asIdealEqP]

private lemma prodMemSubmoduleDep_8 {α : Type} (s : Finset α) (f : α → idealMvPowerSeries K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDep_3 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ submoduleDep_3 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (depMemSubmoduleDep_6 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep_4 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma depMemSubmoduleDep_11 (v : elimInr dep) (c : ℕ) :
    (X v ^ c : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω (c * (ω v.1.1 * natDegreeBound p v)) := by
  classical
  refine depIffSupport_3.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

end Degree

private lemma finsuppEqSum_6 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [SharpInequalityReduction.natCastNonneg, hi']]
  simp [SharpInequalityReduction.natCastNonneg]

private lemma evalMemIdeal_3 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ submoduleDep_3 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hRangeNotMem : ∀ (k : ν) (j : Fin M),
      natDegreeBound p (elimInr_6 M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [finsuppEqSum_6] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (elimInr_6 M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine submoduleDepBound_3 ?_ (prodMemSubmoduleDep_8 _ _ _ fun k _ => prodMemSubmoduleDep_8 _ _ _ fun j _ =>
      depMemSubmoduleDep_11 (elimInr_6 M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [hRangeNotMem]; simp))
  · simp only [map_prod, map_pow, depEqCoeff, hg]
    rfl

private lemma evalMemIdeal_4 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ submoduleDep_3 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (evalMemIdeal_3 e R f g hg L b (hT b hb))

theorem aevalIdentityCard : PrimeCharPCondition_66 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw hvan
  set U := aevalIdentity p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : Pt p (Fin (card (σ ⊕ ν))) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (2 ^ l + 1) (σ ⊕ ν)) :=
      fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (SharpInequalityReduction.mvPolynomialWittVector p K x (Matrix.of
      fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).det).coeff 0 =
      (SharpInequalityReduction.mvPolynomialWittVector p K U (matrixDependent ρ)).coeff 0 := by
    rw [matrixEqRename, renameIdentity_2, hxe]
  have weierstrassCurve_32 : aeval (fun l => (x l).coeff 0) (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) =
      (SharpInequalityReduction.mvPolynomialWittVector p K x (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).det).coeff 0 :=
    aevalEqCoeff_3 x _
  have hlift : (SharpInequalityReduction.mvPolynomialWittVector p K U (matrixDependent ρ)).coeff 0 ^ (2 * w) * supportRename p K e (2 ^ l)
      D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (SharpInequalityReduction.mvPolynomialWittVector p K x (mvPolynomialWittVector_7 e ρ v'.1)).coeff (v'.2 + 1))
        (mvPolynomialInProof_86 p K D w (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) η q) := by
    rw [evalEqAeval_6 D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [weierstrassCurve_32]; exact hη _ x v) hw, weierstrassCurve_32, hΔ]
    refine congrArg (_ * ·) ?_
    unfold supportRename
    refine Finset.sum_congr rfl fun b _ => ?_
    have hAevalIdentity_4 : (aeval
        fun i => (X (elimInr_2 (2 ^ l) (e.symm i)) :
            SharpInequalityReduction.ExplicitBoundsCarrier_2 K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => elimInr_2 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, aevalIdentityEqElimInr_3, aevalIdentityIdentity_29, hAevalIdentity_4]
  unfold AevalIdentityMatrixDependent
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine evalMemIdeal_4 e
      (fun i => SharpInequalityReduction.mvPolynomialWittVector p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show mvPolynomialWittVector_7 e ρ (e (.inr k)) = rename e (ρ k) by simp [mvPolynomialWittVector_7],
      renameIdentity_2, hxe]
  · have hallImpl : ¬ ∃ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b + (y + 4) * p ^ 2 ^ l < l * p ^
      2 ^ l :=
      fun h => (mem_support_iff.1 hb) (hvan b h)
    simp only [not_exists, not_lt] at hallImpl
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (hallImpl i)

end ExplicitBounds.NumberFieldAbc.GrowthSteps
