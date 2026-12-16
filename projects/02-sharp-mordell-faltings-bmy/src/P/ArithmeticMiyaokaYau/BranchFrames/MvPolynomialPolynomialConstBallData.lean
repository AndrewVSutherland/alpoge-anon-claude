import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.Box

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

structure MvPolynomialPolynomialConstBallData (g n : ℕ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : NumberField F]
  [i₃ : Algebra F AlgebraicClosureCarrier]
  [i₄ : Field K]
  [i₅ : Algebra AlgebraicClosureCarrier K]
  [i₆ : IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
  C : ComputableIrreducibleCondition F K n
  genusImpl : genusImpl AlgebraicClosureCarrier K = g

attribute [instance] MvPolynomialPolynomialConstBallData.i₁ MvPolynomialPolynomialConstBallData.i₂ MvPolynomialPolynomialConstBallData.i₃ MvPolynomialPolynomialConstBallData.i₄ MvPolynomialPolynomialConstBallData.i₅ MvPolynomialPolynomialConstBallData.i₆

theorem factorialEqOne_11 {v : AbsoluteValue AlgebraicClosureCarrier ℝ} (hvImpl : IsNonarchimedean v) {L N : ℕ} (h : L ≤ N)
    (h1 : v (N.factorial : AlgebraicClosureCarrier) = 1) : v (L.factorial : AlgebraicClosureCarrier) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have le (n : ℕ) : v (n : AlgebraicClosureCarrier) ≤ 1 := hvImpl.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp)
  rw [hc, Nat.cast_mul, map_mul] at h1
  nlinarith [le L.factorial, le c, v.nonneg (L.factorial : AlgebraicClosureCarrier), v.nonneg (c : AlgebraicClosureCarrier)]

theorem genusZeroLe : InterCondition := by
  intro hp tendstoGtCoeff sp singleMembership totalDegreeIffEval aevalMemSubmodule cl g n n₀ n₁ hg h₀ h₁
  suffices h : ∃ N : ℕ, ∀ c : MvPolynomialPolynomialConstBallData g n, ∃ (L : ℕ) (X : Frame AlgebraicClosureCarrier c.K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier)
      (e : ∀ w, Fin (dim g w) → c.K), DistCondition g n₀ n₁ N L c.C.z X b e ∧ MatrixDerivationCondition c.C g n₀ n₁ N X b e N by
    obtain ⟨N, h⟩ := h
    exact ⟨N, N, N.cast_nonneg, fun F K _ _ _ _ _ _ C hC => h ⟨F, K, C, hC⟩⟩
  by_contra hc
  rw [not_exists] at hc
  choose c hc using fun N => not_forall.mp (hc N)
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, hz₀, hz, halg⟩ := sp.cardInProof_4 ℕ (hyperfilter ℕ) AlgebraicClosureCarrier (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (Fin (n + 1) × Fin (n + 1)) (fun t i => (c i).C.G.coeff (box t))
    (fun i => (c i).C.finsuppEqAdd) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := boxEqM μ h0 h1
      exact ⟨t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IrreducibleSubmoduleCondition.isAlgClosedInProof F₀
  obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog ℕ _ k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl
  obtain ⟨N, L, X₀, s, b, e, hex, hf⟩ := singleMembership k₀ F₀ z₀ g n₀ n₁ hz₀ (fun X₀ => by
    obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl X₀
    obtain ⟨i, hi⟩ := (sp.canon ℕ _ k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl X₀ X σ hX hσ).2.2.exists
    exact hi.symm.trans (c i).genusImpl) hg h₀ h₁
  obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl X₀
  obtain ⟨C₁, hC₁⟩ := cl ℕ _ k₀ φ _ a₀ hl.const halg _ F₀ _ Φ X₀ X g n₀ n₁ N L z₀ s b e rfl hl hX hf
  obtain ⟨C₂, hC₂⟩ := tendstoGtCoeff.isAlgebraicHaveI ℕ _ k₀ φ _ a₀ hl.const halg _ b
  obtain ⟨i, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := (hz.and <| hC₁.and <| hC₂.and <|
    (totalDegreeIffEval ℕ _ k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z₀ s b e hf).and <|
    ((sp.leadingInProof_3 ℕ _ k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl X₀ X σ hX hσ s b).2 hex).and <|
    (cLeI C₁).and <| (cLeI C₂).and (cLeI N)).exists
  rw [funext h1.1] at h4
  rw [funext h1.2] at h2 h3
  have hN : N ≤ i := by exact_mod_cast h8Impl
  have h4Impl := h4.mono hN
  obtain ⟨r1, r2⟩ := aevalMemSubmodule n _ _ (c i).C g n₀ n₁ N L _ s _ _ h4 h5
  obtain ⟨t1, t2⟩ := coeffNonneg hp (c i).C (box (n := n))
  have le (C : ℝ) (hC : C ≤ i) : C * (ht (fun t => (c i).C.G.coeff (box (n := n) t)) + 1) ≤ i * ((c i).C.H + 1) :=
    mul_le_mul hC (by linarith) (by linarith) (by positivity)
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap⟩ := h2 (c i).F fun t => (h1.2 t).symm ▸ (c i).C.rat _
  exact hc i ⟨L, _, s, _, _, h4Impl, h4.branch, h4Impl.card, h4.ne, r1, r2, h3.trans (le _ h7), M, m1,
    prodEqMul.trans (mul_le_mul_of_nonneg_left (le _ h6Impl) (by positivity)),
    fun v hvImpl h => maxLeMaxRightMap v hvImpl (factorialEqOne_11 hvImpl h4Impl.valuationBound_2.2 h)⟩

end Arithmetic.Parshin.DataImpl
