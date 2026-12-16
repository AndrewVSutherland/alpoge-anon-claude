module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Coeff
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MatrixNeAlgebraicIndependent

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open NumberField Height Module MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

private theorem matrixIdentity_1102 {K : Type} [Field K] [CharZero K] {p m d : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (b b' : Basis (Fin d) K (Derivation ℚ K K)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => ∑ l, V (J i) l * b' t (z l)).det =
      (Matrix.of fun i t => ∑ l, V (J i) l * b t (z l)).det * (b.toMatrix b').det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i t
  have h : ∀ x, b' t x = ∑ u, b.toMatrix b' u t * b u x := by
    intro x
    conv_lhs => rw [← b.sum_toMatrix_smul_self b' t]
    rw [IntegralCondition_2.finset_sum_derivation_apply]
    simp [smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring

private theorem toMatrixNeZero {K M : Type} [Field K] [AddCommGroup M] [Module K M] {d : ℕ}
    (b b' : Basis (Fin d) K M) : (b.toMatrix b').det ≠ 0 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem lamNeAlgebraicIndependent (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ)
    (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.AevalCondition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value b (o j) (fun l => y (j, l)) D = n j • w D i)
    (hstat : ∀ D, DerivationIntegralIdentityCondition w D → D = 0)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hNeInProof : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => finsuppMembership θ lam y t))
      (finsuppMembership θ lam y i)) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (j₀ : Fin N) :
    ∃ J : Fin (d + 1) → Fin d → Fin p, adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J 0) ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin d =>
        adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J s.succ) / adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J 0) := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let V : Fin p → Fin (S.r + 1) → gen (finsuppMembership θ lam y) := coeff S θ lam y hθ n o j₀
  let z : Fin (S.r + 1) → gen (finsuppMembership θ lam y) := valuationIdentity_4 S θ lam y j₀
  have hn0Impl : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have hWBound : ∀ D : Derivation S.E C C, w D = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    have h := (hy j₀).2.2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n j₀ : C)⁻¹ * ∑ b, lam (i, b) • S.ω.value b (o j₀) (fun l => y (j₀, l)) D := by
      rw [h, inv_mul_cancel_left₀ hn0Impl]
    rw [h2]
    simp only [LogForms.value, Algebra.smul_def, Finset.mul_sum, V, z, coeff, algebraMapLam_2, valuationIdentity_4, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hclImpl : ∀ (D D' : Derivation S.E C C) i, D (w D' i) - D' (w D i) = w ⁅D, D'⁆ i := by
    intro D D' i
    have hvImpl : ∀ X : Derivation S.E C C,
        (n j₀ : C) * w X i = ∑ b, lam (i, b) • S.ω.value b (o j₀) (fun l => y (j₀, l)) X := fun X => by
      rw [← nsmul_eq_mul]; exact ((hy j₀).2.2.2 X i).symm
    have hc : ∀ b, D (S.ω.value b (o j₀) (fun l => y (j₀, l)) D') - D' (S.ω.value b (o j₀) (fun l => y (j₀, l)) D) =
        S.ω.value b (o j₀) (fun l => y (j₀, l)) (⁅D, D'⁆ : Derivation S.E C C) := by
      intro b
      have hfunImpl : (⇑(⁅D.restrictScalars S.k, D'.restrictScalars S.k⁆ : Derivation S.k C C) : C → C) = ⇑(⁅D, D'⁆ : Derivation S.E C C) :=
        funext fun a => by simp [Derivation.commutator_apply]
      have h := S.closed C (o j₀) (fun l => y (j₀, l)) (hy j₀).2.2.1 b (D.restrictScalars S.k)
        (D'.restrictScalars S.k)
      rw [hfunImpl] at h
      exact h
    have hmul : ∀ (X : Derivation S.E C C) (c : C), X ((n j₀ : C) * c) = (n j₀ : C) * X c := fun X c => by
      simp [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    refine mul_left_cancel₀ hn0Impl ?_
    rw [mul_sub, ← hmul, ← hmul, hvImpl, hvImpl, hvImpl, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul, ← smul_sub, hc]
  have hLeMinIdentity : ∀ D, w D = 0 → DerivationIntegralIdentityCondition w D := fun D hD u => ⟨⁅D, u⁆, funext fun i => by
    have h := hclImpl D u i
    rw [hD] at h
    simpa using h⟩
  have hinj : ∀ D : Derivation S.E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0 :=
    fun D h => hstat D (hLeMinIdentity D (by rw [hWBound]; exact h))
  have hDIdentity_5 : ∀ D, DerivationIntegralIdentityCondition (fun (D : Derivation S.E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0 :=
    fun D h => hstat D (by rw [funext hWBound]; exact h)
  have hDDistinct : ∃ D : Derivation S.E C C, D ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := hNeInProof
    let x : gen (finsuppMembership θ lam y) := ⟨finsuppMembership θ lam y t₀, IntermediateField.subset_adjoin _ _ ⟨t₀, rfl⟩⟩
    have htrImpl : Transcendental ℚ (finsuppMembership θ lam y t₀) := hind.transcendental ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y)), δ x ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : IsAlgebraic (⊥ : IntermediateField ℚ (gen (finsuppMembership θ lam y))) x :=
        GeneratedCotangent.isAlgebraicInProof_20 ⊥ fun D _ => h D
      haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ (gen (finsuppMembership θ lam y))) :=
        Algebra.IsAlgebraic.of_finite ℚ _
      exact htrImpl ((h1.restrictScalars ℚ).algHom (gen (finsuppMembership θ lam y)).val)
    obtain ⟨Δ, hΔ⟩ := IntegralCondition_2.algebraMapDistinct (gen (finsuppMembership θ lam y)) hE δ
    refine ⟨Δ, fun h0 => hδ (Subtype.ext ?_)⟩
    have h := hΔ x
    rw [h0] at h
    simpa using h.symm
  have hfg : ∃ (m : ℕ) (ξ : Fin m → gen (finsuppMembership θ lam y)), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, intermediateFieldEqTop_9 (finsuppMembership θ lam y)⟩
  obtain ⟨hneInProof, hULift_2, hHbmax_9⟩ :=
    IntegralCondition_2.dEqZero_9 (gen (finsuppMembership θ lam y)) hfg hE V z hDDistinct hinj hDIdentity_5
  have hK : (⊤ : IntermediateField ℚ (gen (finsuppMembership θ lam y))).FG :=
    ⟨Finset.univ.image (imLmEqReLm (finsuppMembership θ lam y)), by simpa using intermediateFieldEqTop_9 (finsuppMembership θ lam y)⟩
  obtain ⟨d', valuationStrictBound_6, J, -, hJ0Impl, hAlgebraicIndependentIdentity⟩ := IntegralCondition_2.matrixNeAlgebraicIndependent hK V z hneInProof hULift_2 hHbmax_9
  have hd : d' = d := by
    have h1 := Module.finrank_eq_card_basis aevalEqPolynomial
    have h2 := Module.finrank_eq_card_basis valuationStrictBound_6
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hd
  have hP := toMatrixNeZero aevalEqPolynomial valuationStrictBound_6
  have hm : ∀ s, (Matrix.of fun i t => ∑ l, V (J s i) l * valuationStrictBound_6 t (z l)).det =
      adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J s) * (aevalEqPolynomial.toMatrix valuationStrictBound_6).det :=
    fun s => matrixIdentity_1102 V z aevalEqPolynomial valuationStrictBound_6 (J s)
  refine ⟨J, fun h => hJ0Impl (by rw [hm, h, zero_mul]), ?_⟩
  have hfunImpl : (fun s : Fin _ => adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J s.succ) / adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J 0)) =
      fun s => (Matrix.of fun i t => ∑ l, V (J s.succ i) l * valuationStrictBound_6 t (z l)).det /
        (Matrix.of fun i t => ∑ l, V (J 0 i) l * valuationStrictBound_6 t (z l)).det := by
    funext s
    rw [hm, hm, mul_div_mul_right _ _ hP]
  rw [hfunImpl]
  exact hAlgebraicIndependentIdentity

end Corollaries.LogCotangent.GPointConditionCondition
