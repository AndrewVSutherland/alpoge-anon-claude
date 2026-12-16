import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction
open Matrix Module PureShimura.L
variable {D : Dt} (T : ExpSymYData D) {σ : ℂ ≃+* ℂ} {y y' x x' z z' : MatrixMvPolynomialCondition D.n ℝ} {u u' : ℕ → FlipCondition D.n ℤ} {N : ℕ}

theorem expSym_9 {n : ℕ} {A B : FlipCondition n ℤ} (h : expSym N (A * B) 1) : expSym N (B * A) 1 := by
  rw [expSymIffCastRingHom, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h ⊢
  exact mul_eq_one_comm.1 h
theorem arithmeticActionIdentity_2 {n : ℕ} (γ : memPts n) (y : MatrixMvPolynomialCondition n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by
  rw [arithmeticAction, arithmeticAction, mulVec_mulVec, (idealIdentityIdentity γ).2, one_mulVec]
theorem subMembershipLePow {M : ℕ} (d : N ∣ M) : D.subMembership M ≤ D.subMembership N := Subgroup.closure_mono fun _ h => ⟨h.1, expSym_4 d h.2⟩
namespace ExpSymYData
theorem one' (h : y ∈ D.X) {γ : memPts D.n} (g : γ ∈ D.subMembership 3) : T.SrcTgtCoreConditionToRData (.refl ℂ) y (arithmeticAction γ y) fun _ => γ.1 :=
  (T.one y h _ _).2 ⟨γ, g, rfl, fun _ _ => expSym_3⟩
theorem tEqMul (p : 0 < N) (e : expSym N (u N * u' N) 1) (h : T.CoreConditionGeneralPosition σ u N x x') : T.CoreConditionGeneralPosition σ.symm u' N x' x := by
  obtain ⟨v, m, c⟩ := h
  obtain ⟨v', m', c'⟩ := T.inv _ _ _ _ m
  have a := expSym_5 (expSym_3 (A := v' N)) (expSym_2 (expSym_5 c expSym_3) e)
  have b := expSym_5 (c' N p) (expSym_3 (A := u' N))
  rw [← mul_assoc, mul_one] at a
  rw [one_mul] at b
  exact ⟨v', m', expSym_2 (isSymmInProof a) b⟩
theorem valuationStrictBound (m : T.SrcTgtCoreConditionToRData σ y y' u) {γ : memPts D.n} (g : γ ∈ D.subMembership 3) (m' : T.SrcTgtCoreConditionToRData σ (arithmeticAction γ y) z u') :
    ∃ β ∈ D.subMembership 3, z = arithmeticAction β y' ∧ ∀ N, 0 < N → expSym N (u' N * γ.1) (β.1 * u N) := by
  obtain ⟨v, i, c⟩ := T.inv _ _ _ _ m
  have a := T.mul _ _ _ _ _ _ _ i (T.mul _ _ _ _ _ _ _ (T.one' (T.wf _ _ _ _ m).1 g) m')
  rw [show σ.symm.trans ((RingEquiv.refl ℂ).trans σ) = .refl ℂ from σ.symm_trans_self] at a
  obtain ⟨β, b, e, f⟩ := (T.one _ (T.wf _ _ _ _ m).2.1 _ _).1 a
  refine ⟨β, b, e, fun N p => expSym_2 ?_ (expSym_5 (f N p) expSym_3)⟩
  have := expSym_5 (expSym_3 (A := u' N * γ.1)) (c N p)
  rw [mul_one, ← mul_assoc] at this
  exact isSymmInProof this
theorem subMembershipMembership_4 (p : 0 < N) (d : 3 ∣ N) (e : expSym N (u N * u' N) 1) (h : T.CoreConditionGeneralPosition σ u N x x') (h' : T.CoreConditionGeneralPosition σ u N z z')
    (o : z ∈ fixedFieldMemIcc (D.subMembership N) {x}) : z' ∈ fixedFieldMemIcc (D.subMembership N) {x'} := by
  obtain ⟨γ, g, _, rfl, rfl⟩ := o
  obtain ⟨v, m, c⟩ := h
  obtain ⟨w, m', c'⟩ := h'
  obtain ⟨β, b, rfl, f⟩ := T.valuationStrictBound m (subMembershipLePow d g) m'
  refine ⟨β, Subgroup.subset_closure ⟨(((canonicalHeights D 3).1 β).1 b).1, ?_⟩, _, rfl, rfl⟩
  have a := expSym_5 (expSym_2 (isSymmInProof (expSym_2 (f N p) (expSym_5 expSym_3 c))) (expSym_5 c' (((canonicalHeights D N).1 γ).1 g).2))
    (expSym_3 (A := u' N))
  have a' := expSym_5 (expSym_3 (A := β.1)) e
  rw [mul_one, mul_assoc] at a
  rw [mul_one] at a'
  exact expSym_2 (isSymmInProof a') (expSym_2 a e)
end ExpSymYData

theorem matrixEqZero_4 : modelInProof_2 := fun D T σ y y' u m => by
  obtain ⟨u', m', c⟩ := T.inv _ _ _ _ m
  have w := T.wf _ _ _ _ m
  have w' := T.wf _ _ _ _ m'
  refine ⟨⟨u', ⟨fun N N' p d => ⟨w.2.2.2.1 N N' p d, w'.2.2.2.1 N N' p d⟩, fun N p a => ⟨(w.2.2.2.2 N p a).1, (w'.2.2.2.2 N p a).1⟩,
    fun N p => ⟨c N p, expSym_9 (c N p)⟩⟩, m', fun N p x x' => ⟨T.tEqMul p (expSym_9 (c N p)), T.tEqMul p (c N p)⟩⟩,
    fun γ g _ _ => T.valuationStrictBound m g, fun γ g => ⟨T.mul _ _ _ _ _ _ _ m (T.one' w.2.1 g), ?_⟩, fun M x x' p d h =>
      ⟨fun N e => ?_, fun z z' h' => ⟨T.subMembershipMembership_4 p d (expSym_9 (c M p)) h h',
        T.subMembershipMembership_4 p d (c M p) (T.tEqMul p (expSym_9 (c M p)) h) (T.tEqMul p (expSym_9 (c M p)) h')⟩⟩⟩
  · have := T.one' (T.wf _ _ _ _ (T.one' w.1 g)).2.1 (inv_mem g)
    rw [arithmeticActionIdentity_2] at this
    exact T.mul _ _ _ _ _ _ _ this m
  · obtain ⟨v, a, b⟩ := h
    exact ⟨v, a, expSym_2 ((T.wf _ _ _ _ a).2.2.2.1 N M p e) (expSym_2 (expSym_4 e b) (isSymmInProof (w.2.2.2.1 N M p e)))⟩

end PureShimura.AdelicGaloisAction
