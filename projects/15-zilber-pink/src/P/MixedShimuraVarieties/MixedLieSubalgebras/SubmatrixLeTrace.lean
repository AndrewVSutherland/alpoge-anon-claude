import P.MixedShimuraVarieties.MixedLieSubalgebras.Restrict

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem lieBound_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {𝔨 : Lie (g + r)} {p p' : Pt (g + r)}
    (h : SubSubmoduleCondition 𝔨 p) (hp' : p' ∈ detEqUniv g r) (h1 : submoduleSubmodule 𝔨 p ⊆ D.aevalIdentity_2 p') (h2 : minpolyIdentity (lieInProof_2 𝔲 p') p' = minpolyIdentity (lieInProof_2 𝔲 p) p) :
    evalEqCoeff 𝔨 p ≤ evalEqCoeff (lieInProof_2 𝔲 p) p := by
  have : Countable (matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have m := fun T hT => (((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  have t := fun γ : subgroupInProof_5 g r M => ((traceDivisibility G l (baseVarInProof_2 l γ.2) (derivationLie G l (baseVarInProof_2 l γ.2) 𝔲 hp')).2.2 p' hp').2
  obtain ⟨U, Φ, Ξ, ⟨⟨a1, a2, a3, -, a4Impl⟩, ackBound_2, -, -, -, -⟩⟩ := l.conjInProof_9 g r 𝔨 p h
  obtain ⟨_, ⟨γ, rfl⟩, b1Impl⟩ := l.extInProof_28 g r _ U Φ (Set.range fun γ : subgroupInProof_5 g r M => submoduleSubmodule (lieInProof_2 𝔲 (arithmeticActionImpl γ.1.1 p')) (arithmeticActionImpl γ.1.1 p')) a1
    (a2.isConnected ⟨0, a3⟩) ackBound_2 (Set.countable_range _) (Set.forall_mem_range.2 fun γ => ⟨_, _, ((t γ).1 (m _ hp')).inlEqMvPolynomial l, rfl⟩)
    (a4Impl.le.trans fun _ a => a.1) ⟨0, a3, eventually_of_mem (a1.mem_nhds a3) fun w hw =>
      (h1 (a4Impl.le ⟨w, hw, rfl⟩)).elim fun γ ⟨a, T, b, c⟩ => ⟨_, ⟨⟨γ, a⟩, rfl⟩, (t ⟨γ, a⟩).2.1.le ⟨T, b, c.symm⟩⟩⟩
  rw [a4Impl] at b1Impl
  have b2Impl := (t γ).1 (m _ hp')
  have b3Impl := b2Impl.submoduleSubmoduleIff.1 (b1Impl (yMemSubmoduleSubmodule _ h.1))
  have b4Impl := ((l.extInProof_12 g r _ _ (b3Impl.inlEqMvPolynomial l)).2.2.2.1 _ ((m _ h.1).inlEqMvPolynomial l)).2.2.2.1.2 (((b2Impl.minpolyIdentityIdentity l b3Impl).trans
    ((t γ).2.2.trans h2)).trans_le (minpolyIdentityBound (le_inf (sup_le (b3Impl.subDepLeU l) le_sup_right) le_rfl) p))
  exact (Submodule.eq_of_le_of_finrank_le (submoduleSpanMonoLe_2 inf_le_left p) (minpolyIdentityBound_3 l h ((m _ h.1).inlEqMvPolynomial l)
    (b1Impl.trans ((b2Impl.matrixIdentity_28 b3Impl).ge.trans b4Impl)))).ge.trans (submoduleSpanMonoLe_2 inf_le_right p)

theorem ballInProof_8 {n : ℕ} {T : ℂ → Pt n} (h : OpensDifferentiableAtToMulData (existsNeZeroInjective T)) {s : Pt n}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, ∃ γ : submoduleAddSubmonoid n, arithmeticActionImpl γ.1 s = T t) : ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht =>
  have : Countable (matrixSymplecticGroup n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Matrix.ext fun i j => (Set.countable_range fun γ : submoduleAddSubmonoid n => arithmeticActionImpl γ.1 s i j).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t ht => (h1 t ht).imp fun _ e => congrFun (congrFun e i) j)
    ((convex_ball _ _).isPreconnected.image _ (h (i, j)).continuousOn) ⟨t, ht, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩

theorem inrEqToC {n : ℕ} (L : matrixSymplecticGroup n ℤ) (Δ : Pt n) :
    ∑ j : AlgebraicNumbersCondition n, (L (.inr j.2) (.inl j.1) : ℂ) * padicIntIffValuation Δ j = (toC (derivationInProof L) * fromBlocks 0 Δ 0 0).trace := by
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, toC, derivationInProof, padicIntIffValuation]
theorem submatrixLeTrace {n : ℕ} {L : matrixSymplecticGroup n ℤ} {Y : matrixSymplecticGroup n ℂ} {a b : ℝ} (h : ∀ i j, |(L i j : ℝ)| ≤ a) (h' : ∀ i j, ‖Y i j‖ ≤ b) :
    ‖(toC (derivationInProof L) * Y).trace‖ ≤ (n + n) * ((n + n) * (a * b)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ (n := fun _ => a * b) fun j _ => ?_) (by simp)
  rw [norm_mul]
  exact mul_le_mul (by simpa [toC, derivationInProof] using h i j) (h' j i) (norm_nonneg _) ((abs_nonneg _).trans (h i j))

end N
end OptimalSubvarieties
