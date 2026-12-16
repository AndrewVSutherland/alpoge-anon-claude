module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

theorem renameLePow {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {s : ℕ} (h : ∀ a, |p.coeff a| ≤ s) (a : τ →₀ ℕ) :
    |(rename f p).coeff a| ≤ s := by
  classical
  by_cases ha : a ∈ (rename f p).support
  · rw [support_rename_of_injective hf] at ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    rw [coeff_rename_mapDomain f hf]
    exact h b
  · rw [mem_support_iff, not_not] at ha
    rw [ha]
    simp

namespace DependentEqnMvPolynomialDependent

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem dependentIff (V : DependentEqnMvPolynomialDependent α) (e : α ≃ β) (b : β) :
    b ∈ V.dependent.map e.toEmbedding ↔ e.symm b ∈ V.dependent :=
  Finset.mem_map_equiv

def dependentToEmbedding_3 (V : DependentEqnMvPolynomialDependent α) (e : α ≃ β) :
    V.dependent.map e.toEmbedding ≃ V.dependent where
  toFun i := ⟨e.symm i, (V.dependentIff e i).1 i.2⟩
  invFun j := ⟨e j, (V.dependentIff e _).2 (by simp)⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

def dependentToEmbedding_2 (V : DependentEqnMvPolynomialDependent α) (e : α ≃ β) : DependentEqnMvPolynomialDependent β where
  dependent := V.dependent.map e.toEmbedding
  eqn i := rename e (V.eqn (V.dependentToEmbedding_3 e i))
  Δ := rename e V.Δ
  hMatrixDivisibility := by
    have hM : (Matrix.of fun i j : V.dependent.map e.toEmbedding =>
        pderiv (j : β) (rename e (V.eqn (V.dependentToEmbedding_3 e i)))) =
        (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).mapMatrix
          ((Matrix.of fun i j : V.dependent => pderiv (j : α) (V.eqn i)).submatrix
            (V.dependentToEmbedding_3 e) (V.dependentToEmbedding_3 e)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      conv_lhs => rw [← e.apply_symm_apply (j : β)]
      exact pderiv_rename (R := ℤ) e.injective _ _
    rw [hM, ← AlgHom.map_det, Matrix.det_submatrix_equiv_self]
    exact map_dvd _ V.hMatrixDivisibility

theorem eqnEqRename (V : DependentEqnMvPolynomialDependent α) (e : α ≃ β) (x : V.dependent) :
    (V.dependentToEmbedding_2 e).eqn ⟨e x, (V.dependentIff e _).2 (by simp)⟩ =
      rename e (V.eqn x) := by
  change (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ) (V.eqn (V.dependentToEmbedding_3 e _)) = _
  congr 2
  ext
  simp [dependentToEmbedding_3]

theorem renameMemIdeal (V : DependentEqnMvPolynomialDependent α) (e : α ≃ β) {q : MvPolynomial α ℤ}
    (hq : q ∈ Ideal.span (Set.range V.eqn)) :
    rename e q ∈ Ideal.span (Set.range (V.dependentToEmbedding_2 e).eqn) := by
  have h := Ideal.mem_map_of_mem (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).toRingHom hq
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, V.eqnEqRename e x⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem vIdentity_63 (e : α ≃ β) {p : MvPolynomial α ℤ} {v : β}
    (hvImpl : v ∈ (rename e p).vars) : ∃ u ∈ p.vars, e u = v := by
  classical
  simpa using vars_rename (⇑e) p hvImpl

theorem dependentToEmbedding (V : DependentEqnMvPolynomialDependent α) (e : α ≃ β) (hV : V.DependentCondition) :
    (V.dependentToEmbedding_2 e).DependentCondition := by
  obtain ⟨d⟩ := hV
  have hDepPos_3 : ∀ u, e u ∈ (V.dependentToEmbedding_2 e).dependent ↔ u ∈ V.dependent := fun u => by
    change e u ∈ V.dependent.map e.toEmbedding ↔ _
    simp
  have htwImpl := V.eqnEqRename e ⟨d.towerImpl, d.zMembership_3⟩
  refine ⟨{
    towerImpl := e d.towerImpl
    zMembership_3 := (hDepPos_3 _).2 d.zMembership_3
    degree := d.degree
    degree_pos := d.degree_pos
    leading := rename e d.leading
    remainder := rename e d.remainder
    hEqnEqLeading := by
      rw [htwImpl, d.hEqnEqLeading]
      simp
    hRemainderLtDegree := by
      rw [degreeOf_rename_of_injective e.injective]
      exact d.hRemainderLtDegree
    hVarsEqTower := by
      intro v hvImpl
      rw [htwImpl] at hvImpl
      obtain ⟨u, hu, rfl⟩ := vIdentity_63 e hvImpl
      rcases d.hVarsEqTower u hu with h | h
      · exact Or.inl (by rwa [hDepPos_3])
      · exact Or.inr (by rw [h])
    hVNotMemDependent := by
      intro v hvImpl
      obtain ⟨u, hu, rfl⟩ := vIdentity_63 e hvImpl
      rw [hDepPos_3]
      exact d.hVNotMemDependent u hu
    denominator := rename e d.denominator
    hVNotMemDependent_2 := by
      intro v hvImpl
      obtain ⟨u, hu, rfl⟩ := vIdentity_63 e hvImpl
      rw [hDepPos_3]
      exact d.hVNotMemDependent_2 u hu
    aevalDistinct_3 := fun x => rename e (d.aevalDistinct_3 (e.symm x))
    dependentTower := by
      intro x hx hNeInProof v hvImpl
      obtain ⟨u, hu, rfl⟩ := vIdentity_63 e hvImpl
      have hx' : e.symm x ∈ V.dependent := by rwa [← hDepPos_3, e.apply_symm_apply]
      have hne' : e.symm x ≠ d.towerImpl := fun h => hNeInProof (by rw [← h, e.apply_symm_apply])
      rcases d.dependentTower _ hx' hne' u hu with h | h
      · exact Or.inl (by rwa [hDepPos_3])
      · exact Or.inr (by rw [h])
    hTowerDistinct := by
      intro x hNeInProof
      have hne' : ((V.dependentToEmbedding_3 e x : V.dependent) : α) ≠ d.towerImpl := fun h =>
        hNeInProof (by rw [← h]; simp [dependentToEmbedding_3])
      change rename e (V.eqn (V.dependentToEmbedding_3 e x)) = _
      rw [d.hTowerDistinct _ hne']
      simp [dependentToEmbedding_3]
    discriminant := rename e d.discriminant
    hVNotMemDependent_3 := by
      intro v hvImpl
      obtain ⟨u, hu, rfl⟩ := vIdentity_63 e hvImpl
      rw [hDepPos_3]
      exact d.hVNotMemDependent_3 u hu
    gcdAInProof := rename e d.gcdAInProof
    gcdBGcdA := rename e d.gcdBGcdA
    normIdentity_2 := by
      rw [htwImpl, pderiv_rename e.injective, ← map_mul, ← map_mul, ← map_add, d.normIdentity_2]
    hLeadingDivisibility := map_dvd _ d.hLeadingDivisibility
    hDenominatorDivisibility := map_dvd _ d.hDenominatorDivisibility
    hDiscriminantDivisibility := map_dvd _ d.hDiscriminantDivisibility }⟩

theorem cardCongrTotalDegreeRenameLe [Fintype α] [Fintype β] (V : DependentEqnMvPolynomialDependent α) (e : α ≃ β) {s : ℕ}
    (h : V.CardEqnCondition s) : (V.dependentToEmbedding_2 e).CardEqnCondition s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(Fintype.card_congr e).symm ▸ h1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans (h2 _).1
  · exact renameLePow e.injective (h2 _).2
  · exact (totalDegree_rename_le _ _).trans h3
  · exact renameLePow e.injective h4

end DependentEqnMvPolynomialDependent

def DependentEqnMvPolynomialDependent.dependentEqn (ι : Type) [DecidableEq ι] : DependentEqnMvPolynomialDependent (Option ι) where
  dependent := {none}
  eqn _ := X none
  Δ := 0
  hMatrixDivisibility := dvd_zero _

theorem DependentEqnMvPolynomialDependent.dependentEqn_4 (ι : Type) [DecidableEq ι] :
    (DependentEqnMvPolynomialDependent.dependentEqn ι).DependentCondition :=
  ⟨{towerImpl := none
    zMembership_3 := Finset.mem_singleton_self _
    degree := 1
    degree_pos := one_pos
    leading := 1
    remainder := 0
    hEqnEqLeading := by simp [DependentEqnMvPolynomialDependent.dependentEqn]
    hRemainderLtDegree := by simp
    hVarsEqTower := by
      intro v hvImpl
      right
      simpa [DependentEqnMvPolynomialDependent.dependentEqn, vars_X] using hvImpl
    hVNotMemDependent := by simp
    denominator := 1
    hVNotMemDependent_2 := by simp
    aevalDistinct_3 := fun _ => 0
    dependentTower := by
      intro x hx hNeInProof
      exact absurd (Finset.mem_singleton.1 hx) hNeInProof
    hTowerDistinct := by
      rintro ⟨x, hx⟩ hNeInProof
      exact absurd (Finset.mem_singleton.1 hx) hNeInProof
    discriminant := 1
    hVNotMemDependent_3 := by simp
    gcdAInProof := 0
    gcdBGcdA := 1
    normIdentity_2 := by simp [DependentEqnMvPolynomialDependent.dependentEqn]
    hLeadingDivisibility := dvd_zero _
    hDenominatorDivisibility := dvd_zero _
    hDiscriminantDivisibility := dvd_zero _ }⟩

theorem DependentEqnMvPolynomialDependent.dependentEqn_3 (ι : Type) [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι + 1 ≤ s) : (DependentEqnMvPolynomialDependent.dependentEqn ι).CardEqnCondition s := by
  classical
  refine ⟨by simpa using hcard, fun _ => ⟨?_, fun a => ?_⟩, by simp [DependentEqnMvPolynomialDependent.dependentEqn],
    fun a => by simp [DependentEqnMvPolynomialDependent.dependentEqn]⟩
  · simp only [DependentEqnMvPolynomialDependent.dependentEqn, totalDegree_X]
    omega
  · simp only [DependentEqnMvPolynomialDependent.dependentEqn, coeff_X]
    split_ifs
    · simp
      omega
    · simp

end Arithmetic.AbelianHeights
