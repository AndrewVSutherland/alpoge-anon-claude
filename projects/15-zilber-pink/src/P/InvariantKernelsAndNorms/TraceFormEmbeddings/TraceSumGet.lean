import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealL
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.A
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory
open W (idealMvPolynomial_8 TrdegOverCondition_2 matrixInProof_6 IsStarProjectionCondition PrimeMatrixCondition)
variable {D₀ D : Dt} {e e' f ω : FlipCondition D.n ℝ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}

variable (D) in
def matrixInProof_40 (e : FlipCondition D.n ℝ) : Prop := subalgebraMatrix D e ∧ e * e = e ∧ e ≠ 0 ∧ ∀ ω, subalgebraMatrix D ω → ∃ c : ℝ, ω * e = c • e
lemma valuationBound {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.ext fun i j => by
  simpa using congrFun (h (Pi.single j 1)) i
lemma subalgebraMatrix_23 (a : subalgebraMatrix D e) (b : subalgebraMatrix D f) : subalgebraMatrix D (e * f) := fun x => by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
lemma matrixIdentity_898 (a : subalgebraMatrix D ω) : ωᵀ * matrixInProof_17 D.L D.y₀ = matrixInProof_17 D.L D.y₀ * ω := by
  have : Commute (matrixInProof_21 D.L D.y₀) ω := (Commute.one_left ω).add_left (((show Commute _ ω from a D.y₀).pow_left 2).smul_left _)
  rw [matrixInProof_17, mul_neg, neg_mul, ← mul_assoc, a.isKillingDistinct, mul_assoc, mul_assoc, this.eq]
lemma submoduleMembership_26 (a : subalgebraMatrix D ω) : ω ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support
  rw [show ω = ∑ k ∈ s, b k • matrixInProof_6 (ω.map (b.coord k)) from Matrix.ext fun i j => by
    rw [Matrix.sum_apply, ← b.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z => Matrix.ext fun i j => ?_, rfl⟩)
  have := congrArg (b.coord k) (congrFun (congrFun (a (isAdicCompleteIdeal z)) i) j)
  simp only [matrixIdentity_12, mul_apply, matrixInProof_4, map_apply, mul_comm (ω _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm] using this.symm
lemma matrixInProof_40.killingFormEqZero (a : matrixInProof_40 D e) (b : matrixInProof_40 D e') (n : e ≠ e') : e * e' = 0 := by
  obtain ⟨c, h⟩ := b.2.2.2 e a.1
  obtain ⟨c', h'⟩ := a.2.2.2 e' b.1
  have k : ∀ {e e' : FlipCondition D.n ℝ} {c : ℝ}, e * e = e → e * e' = c • e' → e * e' ≠ 0 → e * e' = e' := fun {e e' c} p q z => by
    have : c • (e * e') = c • e' := by rw [← mul_smul_comm, ← q, ← mul_assoc, p]
    exact smul_right_injective _ (fun o => z (by rw [q, o, zero_smul])) this
  exact by_contra fun z => n ((k b.2.1 h' (a.1.specIdentity_2 b.1 ▸ z)).symm.trans ((b.1.specIdentity_2 a.1).trans (k a.2.1 h z)))
lemma matrixInProof_40.logLeFinrank {r : ℕ} {f : Fin r → FlipCondition D.n ℝ} (a : ∀ i, matrixInProof_40 D (f i)) (b : matrixInProof_40 D e) :
    (∑ i, f i) * e = (Nat.card {i // f i = e} : ℝ) • e := by
  classical
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => if f i = e then e else 0) fun i _ => by
    split_ifs with c; exacts [c ▸ (a i).2.1, (a i).killingFormEqZero b c], ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]
lemma mulEqSubring : ∀ k (f : FlipCondition D.n ℝ), f.rank = k → subalgebraMatrix D f → f * f = f → f ∈ AddSubmonoid.closure {e | matrixInProof_40 D e} := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro f r a s
  by_cases z : f = 0
  · exact z ▸ zero_mem _
  by_cases p : ∀ ω, subalgebraMatrix D ω → ∃ c : ℝ, ω * f = c • f
  · exact AddSubmonoid.subset_closure ⟨a, s, z, p⟩
  push Not at p
  obtain ⟨ω, w, p⟩ := p
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef D.mem) (matrixIdentity_898 w)
  have m : ∀ t, subalgebraMatrix D (c.E t) := fun t x => (c.mapDomainEqDegree c (φ := id) (fun t _ v h => by
    rw [mulVec_mulVec, ← w, ← mulVec_mulVec, h, mulVec_smul]; rfl) fun x => if x = t then 1 else 0).symm
  have q : ∀ t, c.E t * c.E t = c.E t := fun t => valuationBound fun v => by rw [← mulVec_mulVec, c.vIdentity_9 (c.mulVecMulVecSmulMulVecEq t v)]
  rw [show f = ∑ t ∈ c.s, c.E t * f from valuationBound fun v => by simp only [sum_mulVec, ← mulVec_mulVec, c.sumEqV]]
  refine sum_mem fun t _ => ih _ (r ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => p t (valuationBound fun v => ?_))) _ rfl
    (subalgebraMatrix_23 (m t) a) (by rw [mul_assoc, ← mul_assoc f, a.specIdentity_2 (m t), mul_assoc, s, ← mul_assoc, q])
  · rw [(m t).specIdentity_2 a, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, h⟩ := h.ge ⟨v, rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← show (c.E t * f) *ᵥ u = f *ᵥ v from h, ← mulVec_mulVec, c.mulVecMulVecSmulMulVecEq]
lemma valueEqZero_81 (D : Dt) : ∃ (r : ℕ) (e : Fin r → FlipCondition D.n ℝ), (∀ i, matrixInProof_40 D (e i)) ∧ ∑ i, e i = 1 ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  obtain ⟨l, p, s⟩ := AddSubmonoid.exists_list_of_mem_closure (mulEqSubring (D := D) _ 1 rfl (fun x => by simp) (one_mul 1))
  have a : ∀ i, matrixInProof_40 D (l.get i) := fun i => p _ (l.get_mem i)
  have s' : ∑ i, l.get i = 1 := by rw [← s, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨_, l.get, a, s', fun i j n => (a i).killingFormEqZero (a j) fun h => n ?_⟩
  have := matrixInProof_40.logLeFinrank a (a j)
  rw [s', one_mul] at this
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (Nat.cast_eq_one.1 (smul_left_injective ℝ (a j).2.2.1
    (this.symm.trans (one_smul ℝ _).symm)))).1.elim (⟨i, h⟩ : {i // l.get i = l.get j}) ⟨j, rfl⟩)
structure Sc (D₀ D : Dt) (π : Matrix (Fin D.n) (Fin D₀.n) ℝ) (e : FlipCondition D.n ℝ) (s : Matrix (Fin D₀.n) (Fin D.n) ℝ) : Prop where
  psImpl : π * s = e
  epImpl : e * π = π
  starIdentity_2 : s * e = s
  ad : ∀ u, ad D.L ℝ (π *ᵥ u) = π * ad D₀.L ℝ u * s
  pm : matrixInProof_40 D₀ (s * π)
lemma surjectiveMvPolynomial {N X : ℕ} (b : PrimeMatrixCondition D₀ D ι N X) (a : matrixInProof_40 D e) (v : MatrixMvPolynomialCondition D.n ℝ) : ∃ u, (e * matrixInProof_4 ι) *ᵥ u = e *ᵥ v :=
  (submoduleIff (W := (LinearMap.range (e * matrixInProof_4 ι).mulVecLin).comap e.mulVecLin)).2
    (fun x hx => by
      induction b.2.2.2.2.2 hx using Submodule.span_induction with
      | mem x m =>
        obtain ⟨ω, x, w, rfl⟩ := m
        have w' : subalgebraMatrix D (matrixInProof_4 ω) := subalgebraMatrix.map (fun z => (w z).symm) (Rat.castHom ℝ)
        obtain ⟨c, k⟩ := a.2.2.2 _ w'
        refine ⟨c • isAdicCompleteIdeal x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, ← matrixIdentity_8, ← matrixIdentity_8, mulVec_mulVec _ e, a.1.specIdentity_2 w', k, mulVec_smul, smul_mulVec, mulVec_mulVec]
      | zero => exact (show isAdicCompleteIdeal 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
      | add x y _ _ p q => exact addIdentity_26 x y ▸ add_mem (p trivial) (q trivial)
      | smul c x _ p => exact (show isAdicCompleteIdeal (c • x) = (c : ℝ) • isAdicCompleteIdeal x from funext fun _ => Rat.cast_mul _ _) ▸
          Submodule.smul_mem _ _ (p trivial)) yMemSubmodule
lemma existsMemIsUnit {π κ : Matrix (Fin D.n) (Fin D₀.n) ℝ} (a : matrixInProof_40 D e) (injectiveIdentity : ∀ v, ∃ u, π *ᵥ u = e *ᵥ v) (epImpl : e * π = π)
    (p1 : ∀ u, π * ad D₀.L ℝ u = ad D.L ℝ (κ *ᵥ u) * π) (p2 : ∀ u, ad D.L ℝ (π *ᵥ u) = e * ad D.L ℝ (κ *ᵥ u))
    (y1Impl : κ *ᵥ D₀.y₀ ∈ pts D.L) (polynomialMvPolynomial : π * matrixInProof_21 D₀.L D₀.y₀ = matrixInProof_21 D.L (κ *ᵥ D₀.y₀) * π) : ∃ s, Sc D₀ D π e s := by
  have u0 := (detNeZero (R := ℝ) D₀.mem).isUnit
  have cn : ∀ {A B : Matrix (Fin D₀.n) (Fin D.n) ℝ}, isKillingDistinct D₀.L ℝ * A = isKillingDistinct D₀.L ℝ * B → A = B := fun k => by
    simpa only [nonsing_inv_mul_cancel_left _ _ u0] using congrArg ((isKillingDistinct D₀.L ℝ)⁻¹ * ·) k
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin D₀.n) (Fin D.n) ℝ, isKillingDistinct D₀.L ℝ * s = πᵀ * isKillingDistinct D.L ℝ := ⟨_, mul_nonsing_inv_cancel_left _ _ u0⟩
  have s1 : ∀ u, s * ad D.L ℝ (κ *ᵥ u) = ad D₀.L ℝ u * s := fun u => cn (neg_injective (by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_neg, ← mulIdentity_13, ← Matrix.mul_assoc, ← transpose_mul, ← p1,
      transpose_mul, Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, mulIdentity_13, Matrix.neg_mul, Matrix.mul_assoc]))
  have s2 : s * e = s := cn (by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← a.1.isKillingDistinct, ← Matrix.mul_assoc, ← transpose_mul, epImpl])
  have ce : ∀ ω : FlipCondition D₀.n ℝ, subalgebraMatrix D₀ ω → ∃ c : ℝ, π * (ω * s) = c • e := fun ω w => by
    obtain ⟨c, k⟩ := a.2.2.2 (π * (ω * s)) fun v => by
      obtain ⟨u, k⟩ := injectiveIdentity v
      have k1Impl : e * ad D.L ℝ v = e * ad D.L ℝ (κ *ᵥ u) := by rw [← p2, k, a.1.ad]
      have k2Impl : ad D.L ℝ v * π = π * ad D₀.L ℝ u := by rw [p1, ← epImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.1, a.1, k1Impl]
      have k3 : s * ad D.L ℝ v = ad D₀.L ℝ u * s := by rw [← s1, ← s2, Matrix.mul_assoc, Matrix.mul_assoc, k1Impl]
      rw [← Matrix.mul_assoc, k2Impl, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, k3, ← Matrix.mul_assoc ω, ← w, Matrix.mul_assoc]
    exact ⟨c, by rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, s2]⟩
  obtain ⟨c, hc⟩ := ce 1 fun x => by simp
  rw [Matrix.one_mul] at hc
  have c0 : c ≠ 0 := fun z => a.2.2.1 (valuationBound fun v => by
    have q : matrixInProof_17 D₀.L D₀.y₀ * s = πᵀ * matrixInProof_17 D.L (κ *ᵥ D₀.y₀) := by
      rw [matrixInProof_17, matrixInProof_17, ← matrixIdentity_114 D₀.mem, Matrix.neg_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, ← matrixIdentity_114 y1Impl,
        Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, polynomialMvPolynomial]
    have k : ∀ u w, u ⬝ᵥ matrixInProof_17 D₀.L D₀.y₀ *ᵥ s *ᵥ w = (π *ᵥ u) ⬝ᵥ matrixInProof_17 D.L (κ *ᵥ D₀.y₀) *ᵥ w := fun u w => by
      rw [mulVec_mulVec, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have z1Impl : ∀ w, s *ᵥ w = 0 := fun w => by_contra fun o => ((matrixPosDef D₀.mem).dotProduct_mulVec_pos o).ne' ((k _ w).trans (by
      rw [star_trivial, mulVec_mulVec, hc, z, zero_smul, zero_mulVec, zero_dotProduct]))
    obtain ⟨u, r⟩ := injectiveIdentity v
    rw [← r, zero_mulVec]
    exact by_contra fun o => ((matrixPosDef y1Impl).dotProduct_mulVec_pos o).ne' ((k u _).symm.trans (by rw [z1Impl, mulVec_zero, dotProduct_zero])))
  have psImpl : π * c⁻¹ • s = e := by rw [Matrix.mul_smul, hc, inv_smul_smul₀ c0]
  have c1 : subalgebraMatrix D₀ (c⁻¹ • s * π) := fun u => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1]
  have c2 : c⁻¹ • s * π * (c⁻¹ • s * π) = c⁻¹ • s * π := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, psImpl, epImpl]
  refine ⟨c⁻¹ • s, psImpl, epImpl, by rw [Matrix.smul_mul, s2], fun u => by
    rw [p2, ← psImpl, Matrix.mul_assoc, Matrix.smul_mul, s1, Matrix.mul_assoc, Matrix.mul_smul (ad _ _ _)], c1, c2, fun z => a.2.2.1 ?_,
    fun ω w => (ce ω w).elim fun d k => ⟨c⁻¹ * d, ?_⟩⟩
  · rw [← a.2.1, ← psImpl, Matrix.mul_assoc, ← Matrix.mul_assoc _ π, z, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← c2, ← mul_assoc, w.specIdentity_2 c1, c2, mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ω, ← Matrix.mul_assoc π,
      Matrix.mul_smul ω, Matrix.mul_smul π, k, smul_smul, Matrix.smul_mul _ e, epImpl, Matrix.mul_smul]
lemma bijectiveKer {N X : ℕ} (b : PrimeMatrixCondition D₀ D ι N X) (a : matrixInProof_40 D e) : ∃ s, Sc D₀ D (e * matrixInProof_4 ι) e s := by
  have h := matrixIdentity_14 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have epImpl : e * (e * matrixInProof_4 ι) = e * matrixInProof_4 ι := by rw [← Matrix.mul_assoc, a.2.1]
  have p1 : ∀ u, e * matrixInProof_4 ι * ad D₀.L ℝ u = ad D.L ℝ (matrixInProof_4 ι *ᵥ u) * (e * matrixInProof_4 ι) := fun u => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← a.1, Matrix.mul_assoc]
  have p2 : ∀ u, ad D.L ℝ ((e * matrixInProof_4 ι) *ᵥ u) = e * ad D.L ℝ (matrixInProof_4 ι *ᵥ u) := fun u => by rw [← mulVec_mulVec, a.1.ad]
  have y1Impl := yMemPts (b.2.2.2.1 _ AutomorphicForms.P.mvPolynomialEqSum)
  have polynomialMvPolynomial : e * matrixInProof_4 ι * matrixInProof_21 D₀.L D₀.y₀ = matrixInProof_21 D.L (matrixInProof_4 ι *ᵥ D₀.y₀) * (e * matrixInProof_4 ι) := by
    simp only [matrixInProof_21, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, p1, Matrix.mul_assoc, p1, Matrix.mul_assoc (ad _ _ _)]
  exact existsMemIsUnit a (surjectiveMvPolynomial b a) epImpl p1 p2 y1Impl polynomialMvPolynomial
lemma cardIdentity {N X : ℕ} (s₀ : IsStarProjectionCondition D₀) (s₁ : IsStarProjectionCondition D) (b : PrimeMatrixCondition D₀ D ι N X) : ∃ (r : ℕ) (e : Fin r → FlipCondition D.n ℝ)
    (s : Fin r → Matrix (Fin D₀.n) (Fin D.n) ℝ), (∀ i, matrixInProof_40 D (e i)) ∧ ∑ i, e i = 1 ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, Sc D₀ D (e i * matrixInProof_4 ι) (e i) (s i)) ∧ ∀ f, matrixInProof_40 D₀ f → Nat.card {i // s i * (e i * matrixInProof_4 ι) = f} * D₀.n = D.n := by
  obtain ⟨r, e, p, e1, o⟩ := valueEqZero_81 D
  choose s hs using fun i => bijectiveKer b (p i)
  refine ⟨r, e, s, p, e1, o, hs, fun f hf => ?_⟩
  have k : isKillingDistinct D₀.L ℝ * ∑ i, s i * (e i * matrixInProof_4 ι) = (matrixInProof_4 ι)ᵀ * isKillingDistinct D.L ℝ * matrixInProof_4 ι := mvPolynomialIdentity_4 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose, traceIdentity, traceIdentity, sum_mulVec,
      sumIdentity_2, ← one_mul (ad D.L ℝ (matrixInProof_4 ι *ᵥ v)), ← e1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).pm.1.ad, ← (p i).1.ad, mulVec_mulVec, (hs i).ad, ← Matrix.mul_assoc (ad D.L ℝ _), trace_mul_comm _ (s i),
      ← Matrix.mul_assoc (ad D.L ℝ _), ← Matrix.mul_assoc (ad D.L ℝ _), (p i).1, Matrix.mul_assoc (e i),
      ← matrixIdentity_14 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩, ← mul_assoc, (hs i).pm.1]
    simp only [Matrix.mul_assoc]
  have matrixInProof_58 : ∀ D : Dt, matrixInProof_4 (isKillingDistinct D.L ℚ) = isKillingDistinct D.L ℝ := fun D => Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨w, hw⟩ : ∃ w : FlipCondition D₀.n ℚ, matrixInProof_4 w = ∑ i, s i * (e i * matrixInProof_4 ι) := ⟨(isKillingDistinct D₀.L ℚ)⁻¹ * (ιᵀ * isKillingDistinct D.L ℚ * ι),
    ((isUnit_iff_isUnit_det _).2 (detNeZero (R := ℝ) D₀.mem).isUnit).mul_left_cancel (by
      rw [k, ← matrixInProof_58, ← mulIdentity_4, mul_nonsing_inv_cancel_left _ _ (detNeZero D₀.mem).isUnit, mulIdentity_4, mulIdentity_4, matrixInProof_58]; rfl)⟩
  have c := matrixInProof_40.logLeFinrank (fun i => (hs i).pm) hf
  generalize Nat.card {i // s i * (e i * matrixInProof_4 ι) = f} = m at c
  have w1Impl : matrixInProof_4 (w - (m : ℚ) • 1) = ∑ i, s i * (e i * matrixInProof_4 ι) - (m : ℝ) • 1 := by
    rw [← hw]; ext i j; simp [matrixInProof_4, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have w2Impl : subalgebraMatrix D₀ (matrixInProof_4 (w - (m : ℚ) • 1)) := fun x => by
    simp only [w1Impl, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, (hs _).pm.1 x, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ci : ∀ {x : MatrixMvPolynomialCondition D₀.n ℚ}, isAdicCompleteIdeal x = 0 ↔ x = 0 := ⟨fun h => funext fun i => Rat.cast_eq_zero.1 (congrFun h i),
    fun h => h ▸ funext fun _ => Rat.cast_zero⟩
  rcases s₀.2 (LinearMap.ker (w - (m : ℚ) • 1).mulVecLin) fun x y h => ci.1 (by
    rw [mulVecLin_apply, ← matrixIdentity_8, ← matrixIdentityMapNegEq_2, mulVec_mulVec, ← w2Impl, ← mulVec_mulVec, matrixIdentity_8, ← mulVecLin_apply _ y, ci.2 h, mulVec_zero]) with z | z
  · have u := (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 z)).map (Rat.castHom ℝ).mapMatrix
    exact (hf.2.2.1 (u.mul_right_eq_zero.1 ((congrArg (· * f) w1Impl).trans (by rw [sub_mul, c, smul_mul_assoc, one_mul, sub_self])))).elim
  rw [show w - (m : ℚ) • 1 = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z)] at w1Impl
  have t := congrArg trace (sub_eq_zero.1 (w1Impl.symm.trans (Matrix.map_zero _ Rat.cast_zero)))
  rw [trace_sum, Finset.sum_congr rfl fun i _ => (trace_mul_comm _ _).trans (congrArg trace (hs i).psImpl), ← trace_sum, e1, trace_smul,
    trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact_mod_cast t.symm

theorem qDvdG : SubmoduleMatrixAlgebraicCondition_2 := by
  rintro D₀ ⟨n, L, a, m⟩ ι ⟨n', L', a', m'⟩ ι' N X N' X' s₀ s₁ s₂ b b' (rfl : n = n')
  obtain ⟨r, e, s, p, e1, o, h, c⟩ := cardIdentity s₀ s₁ b
  obtain ⟨r', e', s', p', e1', o', h', c'⟩ := cardIdentity s₀ s₂ b'
  have n0 : 0 < D₀.n := Nat.pos_of_ne_zero fun z => s₀.1 (funext fun i => (Fin.cast z i).elim0)
  let τ : Fin r ≃ Fin r' := Equiv.ofFiberEquiv (f := fun i => s i * (e i * matrixInProof_4 ι)) (g := fun i => s' i * (e' i * matrixInProof_4 ι')) fun f =>
    (Finite.card_eq.1 (by
      by_cases q : matrixInProof_40 D₀ f
      · exact Nat.eq_of_mul_eq_mul_right n0 ((c f q).trans (c' f q).symm)
      · exact Eq.trans (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h i.1).pm)⟩))
          (Eq.symm (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h' i.1).pm)⟩))))).some
  have t : ∀ i, s' (τ i) * (e' (τ i) * matrixInProof_4 ι') = s i * (e i * matrixInProof_4 ι) :=
    Equiv.ofFiberEquiv_map (f := fun i => s i * (e i * matrixInProof_4 ι)) (g := fun i => s' i * (e' i * matrixInProof_4 ι')) _
  obtain ⟨g, hg⟩ : ∃ g : FlipCondition n ℝ, g = ∑ i, e' (τ i) * matrixInProof_4 ι' * s i := ⟨_, rfl⟩
  have g1 : ∀ i, g * e i = e' (τ i) * matrixInProof_4 ι' * s i := fun i => by
    rw [hg, Finset.sum_mul, Finset.sum_eq_single i (fun j _ d => by
      rw [← (h j).starIdentity_2, Matrix.mul_assoc, Matrix.mul_assoc (s j), o j i d, Matrix.mul_zero, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h i).starIdentity_2]
  have g2 : ∀ i, e' (τ i) * g = e' (τ i) * matrixInProof_4 ι' * s i := fun i => by
    rw [hg, Finset.mul_sum, Finset.sum_eq_single i (fun j _ d => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o' _ _ (τ.injective.ne d.symm), Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      ← Matrix.mul_assoc, (h' _).epImpl]
  have continuousLinearMapInProof : ∀ i, g * (e i * matrixInProof_4 ι) = e' (τ i) * matrixInProof_4 ι' := fun i => by
    rw [← (h i).epImpl, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, (h' _).psImpl, (h' _).epImpl]
  have subgroupInProof_2 : ∀ i, s' (τ i) * g = s i := fun i => by
    rw [← (h' _).starIdentity_2, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, t, Matrix.mul_assoc, (h i).psImpl, (h i).starIdentity_2]
  have gi : g * matrixInProof_4 ι = matrixInProof_4 ι' := by
    rw [← Matrix.one_mul (matrixInProof_4 ι), ← Matrix.one_mul (matrixInProof_4 ι'), ← e1', ← τ.sum_comp, τ.sum_comp, e1'.trans e1.symm, Matrix.sum_mul,
      Matrix.mul_sum, e1.trans e1'.symm, ← τ.sum_comp, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => continuousLinearMapInProof i
  have i : Is L L' g (∑ i, e i * matrixInProof_4 ι * s' (τ i)) := ⟨by
    rw [Finset.mul_sum, ← e1', ← τ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, continuousLinearMapInProof, (h' _).psImpl], fun x => by
    rw [show x = ∑ i, (e i * matrixInProof_4 ι) *ᵥ s i *ᵥ x by simp only [mulVec_mulVec, (h _).psImpl, ← sum_mulVec, e1, one_mulVec], mulVec_sum, sumIdentity_2,
      sumIdentity_2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec _ g, continuousLinearMapInProof, (h i).ad, (h' _).ad, Matrix.mul_assoc _ (s' _), subgroupInProof_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, continuousLinearMapInProof]⟩
  have y1Impl := b.2.2.2.1 _ AutomorphicForms.P.mvPolynomialEqSum
  refine ⟨g, ⟨(rank_of_isUnit _ ⟨⟨_, _, i.e, i.e'⟩, rfl⟩).trans (Fintype.card_fin _), rfl, i.h, i.mvPolynomialEqAdjoin (a := matrixInProof_4 ι *ᵥ D₀.y₀) (by
    rw [mulVec_mulVec, gi]; exact b'.2.2.2.1 _ AutomorphicForms.P.mvPolynomialEqSum) (yMemPts y1Impl) ((connectedComponentInEqPtsEq y1Impl).ge AutomorphicForms.P.mvPolynomialEqSum)⟩, gi, fun ω w => ?_⟩
  have w' : subalgebraMatrix ⟨n, L, a, m⟩ (matrixInProof_6 ω) := subalgebraMatrix.map (fun z => (w z).symm) (Rat.castHom ℝ)
  generalize ∑ i, e i * matrixInProof_4 ι * s' (τ i) = g' at i
  refine ⟨g * matrixInProof_6 ω * g', submoduleMembership_26 fun x => ?_, by rw [mul_assoc, i.e', mul_one]⟩
  have k1Impl := i.h (g' *ᵥ x)
  have k2Impl : ad L ℝ (g' *ᵥ x) * matrixInProof_6 ω = matrixInProof_6 ω * ad L ℝ (g' *ᵥ x) := w' _
  rw [i.symm.submatrixIdentity] at k1Impl
  change ad L' ℝ x * _ = _ * ad L' ℝ x
  rw [← mul_assoc, ← mul_assoc, ← k1Impl, mul_assoc g, k2Impl, mul_assoc (g * matrixInProof_6 ω), i.symm.h]
  simp only [mul_assoc]

end PureShimura.InvariantKernel.A
