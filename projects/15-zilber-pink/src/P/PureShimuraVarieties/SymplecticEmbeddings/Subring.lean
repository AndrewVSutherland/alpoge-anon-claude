import P.PureShimuraVarieties.SymplecticEmbeddings.MvPolynomialBound
import P.PureShimuraVarieties.SymplecticEmbeddings.TraceMulCommTrace

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.MvPolynomialTotalDegreeCondition_6
open Matrix PureShimura.L BinaryPolynomialImpl
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {Γ : Subring ℚ}

def morGt {K : Type} (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
theorem morGtIdentity_5 {K : Type} [Field K] (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ morGt T = morGt (A * T * Bᵀ) := funext fun p => by
  simp only [morGt, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem morGtEqTrace_2 {K : Type} [Field K] (S T : Matrix ι ι K) : morGt Sᵀ ⬝ᵥ morGt T = (S * T).trace := by
  simp only [morGt, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem sEqT_10 {K : Type} [Field K] {S T : Matrix ι ι K} (h : morGt S = morGt T) : S = T := Matrix.ext fun a b => congrFun h (a, b)
theorem matrixMembership_7 {K : Type} [Field K] {Γ : Subring K} {c : K} {x : Matrix ι ι K} (a : c ∈ Γ) (h : x ∈ Γ.matrix) : c • x ∈ Γ.matrix :=
  fun i j => Γ.mul_mem a (h i j)
theorem subsemiringDepMemOfEqOfMemMem {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} {v : ι → K} (h : x ∈ Γ.matrix) (a : ∀ j, v j ∈ Γ) (j : ι) :
    (x *ᵥ v) j ∈ Γ := sum_mem fun k _ => Γ.mul_mem (h j k) (a k)
theorem singleInProof_15 (j k : ι) : (Pi.single j 1 : ι → ℚ) k ∈ Γ := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem inlGtInr {N : ℕ} (h : D.MatrixSubmoduleCondition U N) (u : (N : ℚ)⁻¹ ∈ Γ) : ∃ p ∈ Γ.matrix, diagonalFMembership U p (isKillingDistinct D.L ℚ)⁻¹ := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let P : FlipCondition D.n ℚ := of fun i j => (N : ℚ)⁻¹ * b j i
  have e : ∀ z, P *ᵥ z = ∑ j, z j • (N : ℚ)⁻¹ • zeroLocusGt (b j) := fun z => funext fun i => by
    simp [P, mulVec, dotProduct, zeroLocusGt, mul_comm]
  have m : ∀ z, P *ᵥ z ∈ U := fun z => e z ▸ sum_mem fun j _ => U.smul_mem _ (U.smul_mem _ (p j))
  have a : ∀ x ∈ U, ∀ z, x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ P *ᵥ z = x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ z := fun x hx z => by
    rw [traceIdentityTraceMulCommEq, traceIdentityTraceMulCommEq x, e, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := q j x hx
    rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show zeroLocusGt (Pi.single j 1) = Pi.single j 1 from
      funext fun i => by by_cases e : i = j <;> simp [zeroLocusGt, e], single_dotProduct] at this
    rw [smul_dotProduct, smul_dotProduct, ← this]; simp [n]
  refine ⟨P, fun i j => Γ.mul_mem u (intCast_mem Γ _), m, fun x hx => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero
    (detNeZero D.mem) (funext fun i => ?_)), a, mul_nonsing_inv _ (detNeZero D.mem).isUnit⟩
  have : Pi.single i 1 ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ P *ᵥ x = Pi.single i 1 ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x := by
    rw [traceIdentityTraceMulCommEq, ← a _ (m x), traceIdentityTraceMulCommEq, a _ (m _), traceIdentityTraceMulCommEq, a _ hx, traceIdentityTraceMulCommEq]
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  rw [mulVec_sub, Pi.sub_apply, this, sub_self]; rfl

def mvPolynomialIsHomogeneous_2 {K : Type} [Field K] (A B : Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K := A ⊗ₖ 1 - 1 ⊗ₖ Bᵀ
theorem morGtIdentity_22 {K : Type} [Field K] (A B T : Matrix ι ι K) : mvPolynomialIsHomogeneous_2 A B *ᵥ morGt T = morGt (A * T - T * B) := by
  rw [mvPolynomialIsHomogeneous_2, sub_mulVec, morGtIdentity_5, morGtIdentity_5]; simp; rfl
theorem aEqB_151 {K : Type} [Field K] {A B : Matrix (ι × ι) (ι × ι) K} (h : ∀ T, A *ᵥ morGt T = B *ᵥ morGt T) : A = B :=
  toLin'.injective (LinearMap.ext fun v => h (of fun a b => v (a, b)))
theorem morGtIdentity_21 {K : Type} [Field K] (S T : Matrix ι ι K) : morGt S - morGt T = morGt (S - T) := rfl
theorem transposeSubKroneckerMapTransposeEq {K : Type} [Field K] (A B : Matrix ι ι K) : (mvPolynomialIsHomogeneous_2 A B)ᵀ = mvPolynomialIsHomogeneous_2 Aᵀ Bᵀ := by
  rw [mvPolynomialIsHomogeneous_2, mvPolynomialIsHomogeneous_2, transpose_sub, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]

structure subsemiringMvPolynomial (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (Γ : Subring ℚ) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  r : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  q : ∃ Q : Matrix ι ι ℝ, Q.PosDef ∧ ∀ x ∈ submoduleInProof_2 U, (matrixInProof_30 ρ ℝ x)ᵀ * Q = -(Q * matrixInProof_30 ρ ℝ (matrixInProof_21 D.L y *ᵥ x))
  m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix

theorem mulMemOfReal (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (t : D.valuationPrimes U y)
    {N : ℕ} (h : D.MatrixSubmoduleCondition U N) (u : (N : ℚ)⁻¹ ∈ Γ) (k : (isKillingDistinct D.L ℚ)⁻¹ ∈ Γ.matrix)
    (u' : ∀ a : ℕ, a ≤ mvPolynomialBound D.n (Fintype.card (ι × ι)) → (a : ℚ)⁻¹ ∈ Γ) {ρ₁ ρ₂ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
    (r₁ : subsemiringMvPolynomial y U Γ ρ₁) (r₂ : subsemiringMvPolynomial y U Γ ρ₂) : ∃ π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ₁ x = ρ₂ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ₂ x = ρ₁ x * ψ) → (ψ * π T).trace = (ψ * T).trace := by
  obtain ⟨p, p1, p2⟩ := inlGtInr h u
  obtain ⟨a, a1, a2⟩ := (addBound_3 D U y t.1).2.2.1
  obtain ⟨Q₁, q1Impl, hIdealSpanIdentity⟩ := r₁.q
  obtain ⟨Q₂, q2Impl, hMulIdentity_31⟩ := r₂.q
  let X : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Matrix (ι × ι) (ι × ι) ℚ :=
    { toFun := fun x => mvPolynomialIsHomogeneous_2 (ρ₂ x) (ρ₁ x)
      map_add' := fun x z => by simp only [mvPolynomialIsHomogeneous_2, map_add, add_kronecker, kronecker_add, transpose_add]; abel
      map_smul' := fun c x => by
        simp only [mvPolynomialIsHomogeneous_2, map_smul, smul_kronecker, kronecker_smul, transpose_smul, smul_sub, RingHom.id_apply] }
  have rangeMeasure : ∀ x, X x = mvPolynomialIsHomogeneous_2 (ρ₂ x) (ρ₁ x) := fun _ => rfl
  have ofRealMulVec : ∀ x, matrixInProof_30 X ℝ x = mvPolynomialIsHomogeneous_2 (matrixInProof_30 ρ₂ ℝ x) (matrixInProof_30 ρ₁ ℝ x) := fun x => by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply, rangeMeasure, mvPolynomialIsHomogeneous_2, Matrix.smul_apply, map_apply,
      Matrix.sub_apply,
      kroneckerMap_apply, transpose_apply, one_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_sub]
  have inlInProof : ∀ x, (∀ j, x j ∈ Γ) → X (p *ᵥ x) ∈ Γ.matrix := fun x hx i j =>
    Γ.sub_mem (Γ.mul_mem (r₂.m _ (p2.m x) (subsemiringDepMemOfEqOfMemMem p1 hx) _ _) (Γ.matrix.one_mem _ _))
      (Γ.mul_mem (Γ.matrix.one_mem _ _) (r₁.m _ (p2.m x) (subsemiringDepMemOfEqOfMemMem p1 hx) _ _))
  obtain ⟨π, isUnitInProof_122, hVNotMem, hDetBoundMulVecLin⟩ := isNilpotentMemSubmodule (X := X) fx t ((dimInProof_2 D U y).2 t).2.1 a1 (fun x e => by
      have := submoduleIff_4.1 a2 x e
      rw [mulVecDotProductEq, neg_eq_zero, subIdentity, sub_mulVec, sub_eq_zero] at this
      exact this.symm) p2 (fun x e z f => aEqB_151 fun T => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [rangeMeasure, morGtIdentity_22, morGtIdentity_21, r₁.r x e z f, r₂.r x e z f]
      congr 1; noncomm_ring) (q2Impl.kronecker q1Impl.inv) (fun x e => aEqB_151 fun T => by
      have s : Q₁ᵀ = Q₁ := q1Impl.1
      have i : IsUnit Q₁.det := q1Impl.det_pos.ne'.isUnit
      have : Q₁⁻¹ * (matrixInProof_30 ρ₁ ℝ x)ᵀ = -(matrixInProof_30 ρ₁ ℝ (matrixInProof_21 D.L y *ᵥ x) * Q₁⁻¹) := by
        rw [← mul_nonsing_inv_cancel_right _ (matrixInProof_30 ρ₁ ℝ x)ᵀ i, hIdealSpanIdentity x e, neg_mul, mul_neg, mul_assoc,
          nonsing_inv_mul_cancel_left _ _ i]
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ofRealMulVec, ofRealMulVec, transposeSubKroneckerMapTransposeEq, morGtIdentity_5, morGtIdentity_22, morGtIdentity_22, morGtIdentity_5, transpose_nonsing_inv, s,
        mul_assoc _ Q₁⁻¹, this, ← mul_assoc, ← mul_assoc, hMulIdentity_31 x e]
      refine congrArg morGt (a₂ := -_) ?_
      noncomm_ring) Γ u' fun j => ⟨inlInProof _ (singleInProof_15 j), inlInProof _ (subsemiringDepMemOfEqOfMemMem k (singleInProof_15 j))⟩
  refine ⟨{ toFun := fun T => of fun a b => (π *ᵥ morGt T) (a, b)
            map_add' := fun S T => sEqT_10 (mulVec_add π (morGt S) (morGt T))
            map_smul' := fun c T => sEqT_10 (mulVec_smul π c (morGt T)) }, fun T => ⟨fun m a b => subsemiringDepMemOfEqOfMemMem isUnitInProof_122 (fun j => m _ _) _,
    fun x e => (sub_eq_zero.1 (sEqT_10 ((morGtIdentity_22 _ _ _).symm.trans ?_))).symm, fun ψ e => ?_⟩⟩
  · exact (mulVec_mulVec (morGt T) (X x) π).trans (by rw [hVNotMem x e, zero_mulVec]; rfl)
  · refine (morGtEqTrace_2 ψ _).symm.trans (((dotProduct_mulVec _ π (morGt T)).trans ?_).trans (morGtEqTrace_2 ψ T))
    rw [hDetBoundMulVecLin _ fun x f => by
      rw [← mulVec_transpose, rangeMeasure, transposeSubKroneckerMapTransposeEq, morGtIdentity_22, ← transpose_mul, ← transpose_mul, e x f, sub_self]; rfl]

theorem fieldIdentity {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} (i1Impl : i * i = -1) (i2Impl : ∀ x ∈ U, i * ρ x = ρ x * i)
    (isIntegralInProof : i ∈ Γ.matrix) (u : ((2 : ℕ) : ℚ)⁻¹ ∈ Γ) {B : Subalgebra ℚ (Matrix ι ι ℚ)}
    (hB : B = Subalgebra.centralizer ℚ (insert i (ρ '' U))) (n : ∀ a ∈ B, (∀ c ∈ B, (a * c).trace = 0) → a = 0)
    {π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} (p : ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ x = ρ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ x = ρ x * ψ) → (ψ * π T).trace = (ψ * T).trace) :
    ∃ b b' : ι × ι → Matrix ι ι ℚ, AddSubgroupCondition B.toSubmodule b b' ∧ ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix := by
  let E : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ := ((2 : ℕ) : ℚ)⁻¹ • (π - LinearMap.mulLeft ℚ i ∘ₗ LinearMap.mulRight ℚ i ∘ₗ π)
  have e0 : ∀ T, E T = ((2 : ℕ) : ℚ)⁻¹ • (π T - i * (π T * i)) := fun _ => rfl
  have e1 : ∀ T, E T ∈ B := fun T => B.smul_mem (x := π T - i * (π T * i)) (by
    rw [hB]
    rintro a (e | ⟨x, e, rfl⟩)
    · rw [e, mul_sub, sub_mul, ← mul_assoc, i1Impl, mul_assoc, mul_assoc, i1Impl]; noncomm_ring
    · rw [mul_sub, sub_mul, ← mul_assoc, ← i2Impl x e, mul_assoc, mul_assoc, mul_assoc, i2Impl x e, ← mul_assoc (π T),
        (p T).2.1 x e, mul_assoc]) _
  have e3Impl : ∀ a ∈ B, ∀ T, (a * E T).trace = (a * T).trace := fun a o T => by
    rw [hB] at o
    have k := (p T).2.2 a fun x e => (o _ (.inr ⟨x, e, rfl⟩)).symm
    rw [e0, mul_smul_comm, trace_smul, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm _ i, ← mul_assoc,
      ← o i (.inl rfl), ← mul_assoc, i1Impl, neg_one_mul, neg_mul, trace_neg, k, smul_eq_mul]
    push_cast; ring
  have ez : ∀ a b, E (single a b 1) ∈ Γ.matrix := fun a b => by
    have k := (p (single a b 1)).1 fun s t => by
      rw [single_apply]; split_ifs; exacts [Γ.one_mem, Γ.zero_mem]
    exact matrixMembership_7 u (sub_mem k (mul_mem isIntegralInProof (mul_mem k isIntegralInProof)))
  exact ⟨_, _, singleGt (A := B.toSubmodule) E e1 (fun a o => sub_eq_zero.1 (n _ (sub_mem (e1 a) o) fun c k => by
    rw [trace_mul_comm, mul_sub, trace_sub, e3Impl c k, sub_self])) e3Impl, fun j => ⟨ez _ _, ez _ _⟩⟩

theorem eNNRealLeBall {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : AddSubgroupCondition B.toSubmodule b b')
    {w : Matrix ι ι ℚ} (w2Impl : w ∈ B) (submoduleExpSym : ∀ a ∈ B, a * w = w * a) (submoduleInProof_20 : w * ∑ j, b j * b' j = 1) (γ₁ γ₂ : (Matrix ι ι ℚ)ˣ)
    (S φ : Matrix ι ι ℚ) (f : φ = ∑ j, γ₂.1 * b j * γ₂⁻¹.1 * S * (γ₁.1 * (b' j * w) * γ₁⁻¹.1)) :
    (∀ a ∈ B, φ * (γ₁.1 * a * γ₁⁻¹.1) = γ₂.1 * a * γ₂⁻¹.1 * φ) ∧
      (∀ ψ, (∀ a ∈ B, ψ * (γ₂.1 * a * γ₂⁻¹.1) = γ₁.1 * a * γ₁⁻¹.1 * ψ) → (ψ * φ).trace = (ψ * S).trace) ∧
      ∀ x₁ x₂, S * x₁ = x₂ * S → (∀ a ∈ B, γ₁.1 * a * γ₁⁻¹.1 * x₁ = x₁ * (γ₁.1 * a * γ₁⁻¹.1)) →
        (∀ a ∈ B, γ₂.1 * a * γ₂⁻¹.1 * x₂ = x₂ * (γ₂.1 * a * γ₂⁻¹.1)) → φ * x₁ = x₂ * φ := by
  have f' : φ = γ₂.1 * ((∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j) * w) * γ₁⁻¹.1 := by
    simp only [f, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun a o => ?_, fun ψ k => ?_, fun x₁ x₂ q c₁ c₂ => ?_⟩
  · have k := d.cenImpl o (γ₂⁻¹.1 * S * γ₁.1)
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at k f'
    simp only [f', mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc a, k, ← mul_assoc w, ← submoduleExpSym a o]
    simp only [mul_assoc]
  · have s : ∀ a ∈ B, a * (γ₁⁻¹.1 * ψ * γ₂.1) = γ₁⁻¹.1 * ψ * γ₂.1 * a := fun a o => by
      have := congrArg (γ₁⁻¹.1 * · * γ₂.1) (k a o)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this.symm
    have t := d.traceIdentity_3 (γ₂⁻¹.1 * S * γ₁.1) (w * (γ₁⁻¹.1 * ψ * γ₂.1)) fun a o => by
      rw [← mul_assoc, submoduleExpSym a o, mul_assoc, s a o, mul_assoc w]
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at t f'
    calc _ = (ψ * γ₂.1 * (R * (w * γ₁⁻¹.1))).trace := by simp only [f', mul_assoc]
      _ = (R * (w * (γ₁⁻¹.1 * ψ * γ₂.1))).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (γ₂⁻¹.1 * (S * ψ * γ₂.1)).trace := by
        rw [t, s w w2Impl, mul_assoc _ w, submoduleInProof_20, mul_one]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_mul_comm]
  · rw [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, c₁ _ (mul_mem (d.m' j).2 w2Impl), ← mul_assoc, mul_assoc _ S, q, ← mul_assoc _ x₂, c₂ _ (d.m' j).1]
    simp only [mul_assoc]

abbrev subringInProof_37 (l : ℕ) [Fact l.Prime] : Subring ℚ := (PadicInt.subring l).comap (Rat.castHom ℚ_[l])
theorem subringMembership_30 {l : ℕ} [Fact l.Prime] {a : ℕ} (h : ¬l ∣ a) : (a : ℚ)⁻¹ ∈ subringInProof_37 l := by
  show ‖(((a : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem matrixIdentity_153 (k : Matrix ι ι ℚ) (u : ∀ a ≤ ∑ p : ι × ι, (k p.1 p.2).den, (a : ℚ)⁻¹ ∈ Γ) : k ∈ Γ.matrix := fun a b => by
  rw [← Rat.num_div_den (k a b), div_eq_mul_inv]
  exact Γ.mul_mem (intCast_mem _ _) (u _ (Finset.single_le_sum (f := fun p : ι × ι => (k p.1 p.2).den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))))

end PureShimura.SymplecticEmbeddings.MvPolynomialTotalDegreeCondition_6
