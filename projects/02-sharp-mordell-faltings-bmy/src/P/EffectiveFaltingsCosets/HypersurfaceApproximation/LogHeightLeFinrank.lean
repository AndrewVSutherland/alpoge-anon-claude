module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_6
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem coeffLeSupport_4 {σ : Type} (μ : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (μ.coeff a).natAbs ≤ ∑ b ∈ μ.support, (μ.coeff b).natAbs := by
  by_cases h : a ∈ μ.support
  · exact Finset.single_le_sum (f := fun b => (μ.coeff b).natAbs) (fun _ _ => Nat.zero_le _) h
  · have h0 : μ.coeff a = 0 := by simpa [MvPolynomial.mem_support_iff] using h
    simp [h0]

private theorem boundedDegreeMvPolynomial_4 {σ : Type} {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded g (C m : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_C m).trans_le (Nat.zero_le g), ?_⟩
  rw [C_apply, support_monomial]
  split_ifs
  · simp
  · rw [Finset.sum_singleton, coeff_monomial, if_pos rfl]
    exact hm

private theorem uniqueAlgEquivLeTotalDegree (μ : MvPolynomial Unit ℤ) :
    (uniqueAlgEquiv ℤ Unit μ).natDegree ≤ μ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  have h' := le_totalDegree (mem_support_iff.mpr h)
  simp only [Finsupp.sum_single_index] at h'
  omega

theorem logHeightLeFinrank_5 {G : ℕ → ℕ} (hT : BallEtaleSizedIteratesData G) {g : ℕ} {k : Type} [Field k] {θ : k}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded g μ ∧ aeval (fun _ => θ) μ = 0)
    (F : Type) [Field F] [NumberField F] [Algebra k F] :
    logHeight₁ (algebraMap k F θ) ≤ finrank ℚ F * G g := by
  obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hμ
  obtain ⟨-, -, -, -, -, -, oneLeExpExp, -⟩ := hT
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℤ, uniqueAlgEquiv ℤ Unit μ = p := ⟨_, rfl⟩
  have hpb : ∀ n, (p.coeff n).natAbs ≤ 2 ^ g := fun n => by
    rw [← hp, coeff_uniqueAlgEquiv]
    exact (coeffLeSupport_4 μ _).trans arithmeticEffectiveForm_60.2
  have hR : NatDegreeBoundedDegreeCondition g (p.map (C : ℤ →+* MvPolynomial (Fin 0) ℤ)) :=
    ⟨Polynomial.natDegree_map_le.trans (hp ▸ (uniqueAlgEquivLeTotalDegree μ).trans arithmeticEffectiveForm_60.1),
      fun n => by rw [Polynomial.coeff_map]; exact boundedDegreeMvPolynomial_4 _ (hpb n)⟩
  have hp0 : p ≠ 0 := by
    rw [← hp]
    exact (EmbeddingLike.map_ne_zero_iff).mpr hμ0
  obtain ⟨n, hn⟩ : ∃ n, p.coeff n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp0 (Polynomial.ext fun n => by simpa using h n)
  have hNeInProof : ∃ n, aeval (finZeroElim : Fin 0 → F) ((p.map (C : ℤ →+* MvPolynomial (Fin 0) ℤ)).coeff n) ≠ 0 :=
    ⟨n, by simpa [Polynomial.coeff_map] using hn⟩
  have hzeroImpl : (p.map (C : ℤ →+* MvPolynomial (Fin 0) ℤ)).eval₂ (aeval (finZeroElim : Fin 0 → F)).toRingHom
      (algebraMap k F θ) = 0 := by
    rw [Polynomial.eval₂_map, RingHom.ext_int ((aeval (finZeroElim : Fin 0 → F)).toRingHom.comp C)
      (algebraMap ℤ F)]
    have h1 := eval₂_uniqueAlgEquiv (f := μ) (φ := algebraMap ℤ F) (a := fun _ : Unit => algebraMap k F θ)
    rw [hp] at h1
    have h2 := MvPolynomial.hom_eval₂ μ (algebraMap ℤ k) (algebraMap k F) (fun _ => θ)
    have hθ : MvPolynomial.eval₂ (algebraMap ℤ k) (fun _ => θ) μ = 0 := hHbasis_15
    rw [hθ, map_zero, RingHom.ext_int ((algebraMap k F).comp (algebraMap ℤ k)) (algebraMap ℤ F)] at h2
    exact h1.trans h2.symm
  have h := oneLeExpExp g F (Fin 0) finZeroElim (algebraMap k F θ) _ hR hNeInProof hzeroImpl
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one, AbcStatement.ht] at h
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hpos] at h
  linarith

end Corollaries.LogCotangent.GCondition_6
