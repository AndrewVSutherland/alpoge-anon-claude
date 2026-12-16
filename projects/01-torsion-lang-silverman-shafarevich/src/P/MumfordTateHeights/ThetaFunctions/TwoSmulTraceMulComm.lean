import P.MumfordTateHeights.ThetaFunctions.MvPolynomial

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem tracePos {Q P x : Matrix ι ι ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (hx : x ≠ 0) : 0 < (xᵀ * Q * x * P).trace := by
  have := (hP.transpose.kronecker hQ).dotProduct_mulVec_pos (x := x.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at this

omit [DecidableEq ι] in
theorem matrixIdentity_941 (f : ℝ →ₗ[ℚ] ℚ) (Y : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) :
    (Y * matrixInProof_4 x).map f = Y.map f * x ∧ (matrixInProof_4 x * Y).map f = x * Y.map f := by
  have : ∀ (q : ℚ) r, f (q * r) = q * f r := fun q r => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  constructor <;> ext i j <;> simp only [mul_apply, map_apply, matrixInProof_4, map_sum, mul_comm (Y _ _), this, mul_comm (f _)]

theorem submoduleMatrixIff_6 (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ submoduleMatrix_63 (U : Set (Matrix ι ι ℚ)) ↔ ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f ∈ U := by
  have e : ∀ (f : ℝ →ₗ[ℚ] ℚ) B, f (matrixInProof_4 B * Y).trace = (B * Y.map f).trace := fun f B => by
    rw [← (matrixIdentity_941 f Y B).2]
    simp [Matrix.trace]
  rw [submoduleSpanInProof_13]
  exact ⟨fun h f => (matrixEqU_2 U).le fun B hB => by rw [trace_mul_comm, ← e, h B hB, map_zero],
    fun h B hB => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (e f B).trans (hB _ (h f))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem evalIdentityIdentity_2 {Y Z : Matrix ι ι ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f = Z.map f) : Y = Z :=
  Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f =>
    (map_sub f _ _).trans (sub_eq_zero.2 (congrFun (congrFun (h f) i) j)))

theorem mulMemSubmoduleMatrix_5 (C : Subalgebra ℚ (Matrix ι ι ℚ)) {Y Z : Matrix ι ι ℝ} (hY : Y ∈ submoduleMatrix_63 (C : Set (Matrix ι ι ℚ)))
    (hZImpl : Z ∈ submoduleMatrix_63 (C : Set (Matrix ι ι ℚ))) : Y * Z ∈ submoduleMatrix_63 (C : Set (Matrix ι ι ℚ)) := by
  have := Submodule.mul_mem_mul hY hZImpl
  rw [submoduleMatrix_63, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, C.mul_mem ha hb, mulIdentity_4 a b⟩

theorem addSubmonoidInProof.natDegreeIdentity {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : addSubmonoidInProof E J) :
    Jᵀ * matrixInProof_4 (isAlgebraicIff E) = -(matrixInProof_4 (isAlgebraicIff E) * J) ∧ (Jᵀ * matrixInProof_4 (isAlgebraicIff E)).PosDef := by
  have e : ∀ x y, subringIdentity E (J *ᵥ x) y = x ⬝ᵥ (Jᵀ * matrixInProof_4 (isAlgebraicIff E)) *ᵥ y := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, subringIdentity]
    congr 2
  have s : (Jᵀ * matrixInProof_4 (isAlgebraicIff E))ᵀ = Jᵀ * matrixInProof_4 (isAlgebraicIff E) := by
    ext i j
    have := h.sym (Pi.single j 1) (Pi.single i 1)
    rw [e, e] at this
    simp only [mulVec_single_one, single_dotProduct, one_mul] at this
    exact this
  refine ⟨?_, .of_dotProduct_mulVec_pos s fun x hx => (h.pos x hx).trans_eq (e x x)⟩
  rw [← s, transpose_mul, transpose_transpose, show (matrixInProof_4 (isAlgebraicIff E))ᵀ = matrixInProof_4 (isAlgebraicIff Eᵀ) from rfl, h.equivPerm_3, matrixMapNegEq_2,
    show matrixInProof_4 (-isAlgebraicIff E) = -matrixInProof_4 (isAlgebraicIff E) from map_neg matrixInProof_82 (isAlgebraicIff E), neg_mul]

abbrev ev (J : Matrix ι ι ℝ) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  Algebra.adjoin ℚ (Set.range fun f : ℝ →ₗ[ℚ] ℚ => J.map f)

theorem jMemSubmoduleMatrix (J : Matrix ι ι ℝ) : J ∈ submoduleMatrix_63 (ev J : Set (Matrix ι ι ℚ)) :=
  (submoduleMatrixIff_6 (Subalgebra.toSubmodule (ev J)) J).2 fun f => Algebra.subset_adjoin ⟨f, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem matrixMemSubmoduleMatrix {U : Set (Matrix ι ι ℚ)} {x} (h : x ∈ U) : matrixInProof_4 x ∈ submoduleMatrix_63 U := Submodule.subset_span ⟨x, h, rfl⟩

theorem subalgebraEndEqMatrix (J : Matrix ι ι ℝ) : subalgebraEnd_2 J = matrixInProof_96 (ev J) {0} := by
  refine Set.ext fun x => ⟨fun h y hy => sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_),
    fun h => evalIdentityIdentity_2 fun f => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (matrixIdentity_941 f J x).2.symm.trans ((congrArg (Matrix.map · f) h).symm.trans (matrixIdentity_941 f J x).1)
  · rw [(matrixIdentity_941 f J x).1, (matrixIdentity_941 f J x).2]
    exact (sub_eq_zero.1 (h _ (Algebra.subset_adjoin ⟨f, rfl⟩))).symm

theorem matrixInProof_941 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (mNePolynomial : addSubmonoidInProof E J) : TraceMatrixCondition (ev J : Set (Matrix ι ι ℚ)) := by
  intro x hx h
  obtain ⟨p1, p2⟩ := mNePolynomial.natDegreeIdentity
  obtain ⟨y, hy, e⟩ : ∃ y ∈ ev J, xᵀ * isAlgebraicIff E = isAlgebraicIff E * y := by
    clear h
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨_, neg_mem (Algebra.subset_adjoin hx), ?_⟩
      obtain ⟨f, rfl⟩ := hx
      have := congrArg (Matrix.map · f) p1
      beta_reduce at this ⊢
      rw [(matrixIdentity_941 f _ _).1, Matrix.map_neg _ (map_neg f), (matrixIdentity_941 f _ _).2] at this
      exact this.trans (mul_neg _ _).symm
    | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, add_mem hc hd, by rw [transpose_add, add_mul, mul_add, p, q]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, mul_mem hd hc, by rw [transpose_mul, mul_assoc, p, ← mul_assoc, q, mul_assoc]⟩
  have t := (submoduleSpanInProof_13 (Subalgebra.toSubmodule (ev J)) _).1 (mulMemSubmoduleMatrix_5 _ (jMemSubmoduleMatrix J) (mulMemSubmoduleMatrix_5 _ (matrixMemSubmoduleMatrix hy) (jMemSubmoduleMatrix J))) x h
  have e' : (matrixInProof_4 x)ᵀ * matrixInProof_4 (isAlgebraicIff E) = matrixInProof_4 (isAlgebraicIff E) * matrixInProof_4 y := (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 e).trans (mulIdentity_4 _ _))
  have e2 : (matrixInProof_4 x)ᵀ * (Jᵀ * matrixInProof_4 (isAlgebraicIff E)) = -(Jᵀ * matrixInProof_4 (isAlgebraicIff E) * (J * (matrixInProof_4 y * J))) := by
    rw [p1, mul_neg, ← mul_assoc, e', neg_mul, mul_assoc _ J, ← mul_assoc J, mNePolynomial.sq, neg_one_mul, mul_neg,
      neg_neg, mul_assoc]
  by_contra x0
  have := tracePos p2 p2.inv fun h : matrixInProof_4 x = 0 => x0 (injectiveMatrix_3 (h.trans matrixInProof_82.map_zero.symm))
  rw [e2, trace_mul_comm, neg_mul, mul_neg, mul_assoc _ _ (matrixInProof_4 x), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 p2.isUnit), trace_neg, trace_mul_comm, t, neg_zero] at this
  exact this.false

def matrixInProof_152 : Matrix ι ι ℝ →ₗ[ℝ] ι × ι → ℝ := ⟨⟨comapIffValuation_3, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem submoduleMatrixMemSubmodule (J : Matrix ι ι ℝ) : (submoduleMatrix_63 (ev J : Set (Matrix ι ι ℚ))).map matrixInProof_152 ∈
    submoduleInProof_80 (valuationLePow J) (toSubmoduleInProof (comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)))) := by
  refine ⟨Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_), ?_, _, matrixMemSubmoduleMatrix ?_, (matrixTraceEq _).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, z, e0, hz⟩ := aevalIdentity_34 y
    refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
      ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (matrixMemSubmoduleMatrix hy)), comapIffValuation_3 z, ?_⟩)
    rw [matrixTraceEq, ← hz]
    ext p
    change (e : ℝ) * (y p.1 p.2 : ℝ) = ((e * y p.1 p.2 : ℚ) : ℝ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mulMemSubmoduleMatrix_5 _ (jMemSubmoduleMatrix J) hx, (mulIdentity_131 J x).symm⟩
  · rw [two_smul, addIdentity_75, matrixEqOne_5]
    exact add_mem (one_mem _) (one_mem _)

theorem submoduleMatrixLeW_2 (J : Matrix ι ι ℝ) {W} (h : W ∈ submoduleInProof_80 (valuationLePow J) (toSubmoduleInProof (comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ))))) :
    (submoduleMatrix_63 (ev J : Set (Matrix ι ι ℚ))).map matrixInProof_152 ≤ W := by
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := h
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (Matrix ι ι ℚ), ∀ y, y ∈ U ↔ comapIffValuation_3 (matrixInProof_4 y) ∈ W :=
    ⟨((W.comap matrixInProof_152).restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix, fun _ => Iff.rfl⟩
  have r : W ≤ (submoduleMatrix_63 (U : Set (Matrix ι ι ℚ))).map matrixInProof_152 := w1Impl.trans (Submodule.span_le.2 (by
    rintro _ ⟨h, a, rfl⟩
    have e : toSubmoduleInProof a = _ := matrixTraceEq (of fun i j => a (i, j))
    exact ⟨_, matrixMemSubmoduleMatrix ((hU _).2 (e ▸ h)), e.symm⟩))
  have k : ∀ c ∈ ev J, ∀ y ∈ U, c * y ∈ U := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      intro y hy
      obtain ⟨Y, h1, h2⟩ := r (w2Impl _ ((hU y).1 hy))
      rw [mulIdentity_131] at h2
      obtain rfl : Y = J * matrixInProof_4 y := Matrix.ext fun i j => congrFun h2 (i, j)
      exact (matrixIdentity_941 f J y).1 ▸ (submoduleMatrixIff_6 U _).1 h1 f
    | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ U.smul_mem r hy
    | add a b _ _ p q => exact fun y hy => add_mul a b y ▸ add_mem (p y hy) (q y hy)
    | mul a b _ _ p q => exact fun y hy => mul_assoc a b y ▸ p _ (q y hy)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [matrixTraceEq] at submoduleExpSym
  have := k y hy _ ((hU _).2 submoduleExpSym)
  rw [two_smul, addIdentity_75, matrixEqOne_5, ← two_smul ℚ, Matrix.mul_smul, mul_one] at this
  exact (hU y).1 ((U.smul_mem_iff two_ne_zero).1 this)

theorem e2 : AlgebraicNumbersCondition := fun _ _ _ _ J mNePolynomial => ⟨ev J, fun _ hx => hx (lieSubalgebraOfSubalgebra ℚ _ (ev J)) (jMemSubmoduleMatrix J), subalgebraEndEqMatrix J,
  matrixInProof_941 mNePolynomial, _, ⟨submoduleMatrixMemSubmodule J, fun _ => submoduleMatrixLeW_2 J⟩, fun x => ⟨fun ⟨y, h, e⟩ =>
    (Matrix.ext fun i j => congrFun e (i, j) : y = x) ▸ h, fun h => ⟨x, h, rfl⟩⟩⟩

end ThetaFunctions
