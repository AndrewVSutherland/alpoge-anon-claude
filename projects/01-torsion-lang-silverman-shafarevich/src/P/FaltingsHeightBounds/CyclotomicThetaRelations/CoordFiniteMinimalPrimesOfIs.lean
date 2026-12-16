module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition13

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

private def polynomialMvPolynomial_58 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (i : ι) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  F.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (some i)))

private def mvPolynomialInProof_910 (d : ℕ) (p : ι → ℂ) (i₀ : ι) : MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  X (Sum.inr (some i₀)) - C (p i₀)

private def mvPolynomialInProof_704 [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (j : Fin d) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  -(∑ i, C (b j i) * (X (Sum.inr (some i)) - C (p i))) * X (Sum.inr none)

private def idealMvPolynomial_71 (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ)
    (p : ι → ℂ) (i₀ : ι) : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ) :=
  Ideal.span (Set.range (fun i => polynomialMvPolynomial_58 (E i) i) ∪
    {rename Sum.inl N, X (Sum.inr none) * mvPolynomialInProof_910 d p i₀ - 1})

private def inlEval (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    Fin d ⊕ Option ι → ℂ
  | Sum.inl j => eval x (coord j)
  | Sum.inr (some i) => x i
  | Sum.inr none => (x i₀ - p i₀)⁻¹

private lemma ringHomBound_10 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) (p : ι → ℂ)
    (i₀ : ι) {x : ι → ℂ} (hx : x ∈ mvPolynomialEval_21 coord E N) (hNeInProof : x i₀ ≠ p i₀) :
    idealMvPolynomial_71 E N p i₀ ≤ RingHom.ker (eval (inlEval coord p i₀ x)) := by
  have hcomp : (eval (inlEval coord p i₀ x)).comp
      (rename (R := ℂ) (Sum.inl (β := Option ι))).toRingHom = eval (fun j => eval x (coord j)) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [inlEval]
  rw [idealMvPolynomial_71, Ideal.span_le]
  rintro f (⟨i, rfl⟩ | hf)
  · have h := hx.1 i
    rw [SetLike.mem_coe, RingHom.mem_ker]
    dsimp only [polynomialMvPolynomial_58]
    rw [Polynomial.hom_eval₂, hcomp]
    simpa [mvPolynomialInProof_21, Polynomial.eval_map, inlEval] using h
  · rcases hf with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker, eval_rename]
      exact hx.2
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [mvPolynomialInProof_910, inlEval, inv_mul_cancel₀ (sub_ne_zero.mpr hNeInProof)]

private lemma evalIdentity_350 [Fintype ι] (coord : Fin d → MvPolynomial ι ℂ)
    (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    (fun j => eval (inlEval coord p i₀ x) (mvPolynomialInProof_704 b p j)) = arithmeticAbelianHeights_141 b p i₀ x := by
  funext j
  simp [mvPolynomialInProof_704, arithmeticAbelianHeights_141, inlEval, div_eq_mul_inv]

private lemma rNeAeval_2 [Fintype ι] (E : ι → Polynomial (MvPolynomial (Fin d) ℂ))
    (N : MvPolynomial (Fin d) ℂ) (hE : ∀ i, (E i).Monic) (hN : N ≠ 0) (p : ι → ℂ) (i₀ : ι)
    (b : Fin d → ι → ℂ) (Q : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ)) (hQp : Q.IsPrime)
    (hQ : idealMvPolynomial_71 E N p i₀ ≤ Q) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧ aeval (mvPolynomialInProof_704 b p) R ∈ Q := by
  by_contra hcon
  push Not at hcon
  let D := MvPolynomial (Fin d ⊕ Option ι) ℂ ⧸ Q
  let π : MvPolynomial (Fin d ⊕ Option ι) ℂ →ₐ[ℂ] D := Ideal.Quotient.mkₐ ℂ Q
  have hπ : ∀ f ∈ idealMvPolynomial_71 E N p i₀, π f = 0 := fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hf)
  have hMvPolynomial_3 : ∀ {κ : Type} (v : κ → MvPolynomial (Fin d ⊕ Option ι) ℂ)
      (R : MvPolynomial κ ℂ), π (aeval v R) = aeval (fun j => π (v j)) R := fun v R => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let g : Fin d ⊕ Option ι → D := fun s => π (X s)
  let y : Fin d → D := fun j => g (Sum.inl j)
  have hind : AlgebraicIndependent ℂ (fun j => π (mvPolynomialInProof_704 b p j)) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R hR
    by_contra hR0Impl
    apply hcon R hR0Impl
    rw [← hMvPolynomial_3] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.mp hR
  let T := Algebra.adjoin ℂ (Set.range y)
  let dualNumberModel : MvPolynomial (Fin d) ℂ →+* T :=
    (aeval fun j => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : T)).toRingHom
  have hgT : (algebraMap T D).comp dualNumberModel = π.toRingHom.comp (rename Sum.inl).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [dualNumberModel, y, g]
  have hX : ∀ i, IsIntegral T (g (Sum.inr (some i))) := fun i => by
    refine ⟨(E i).map dualNumberModel, (hE i).map dualNumberModel, ?_⟩
    rw [Polynomial.eval₂_map, hgT]
    exact (Polynomial.hom_eval₂ (E i) (rename Sum.inl).toRingHom π.toRingHom
      (X (Sum.inr (some i)))).symm.trans (hπ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
  set u := π (mvPolynomialInProof_910 d p i₀) with hu
  have hui : IsIntegral T u := by
    rw [hu, mvPolynomialInProof_910, map_sub, MvPolynomial.algHom_C,
      IsScalarTower.algebraMap_apply ℂ T D]
    exact (hX i₀).sub isIntegral_algebraMap
  have hW : g (Sum.inr none) * u = 1 := by
    have h := hπ _ (Ideal.subset_span (Or.inr (Or.inr rfl)))
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at h
  have hu0 : u ≠ 0 := fun h => by
    rw [h, mul_zero] at hW
    exact zero_ne_one hW
  have hWa : IsAlgebraic T (g (Sum.inr none)) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu0) hui.isAlgebraic
      (by rw [mul_comm, hW]; exact isAlgebraic_one)
  have hAevalEqMvPolynomial : aeval g = π := MvPolynomial.algHom_ext fun s => by simp [g]
  have htop : Algebra.adjoin ℂ (Set.range g) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top, hAevalEqMvPolynomial]
    exact Ideal.Quotient.mkₐ_surjective ℂ Q
  have halg : Algebra.IsAlgebraic T D := ⟨fun a => by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range g) ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      rcases s with j | _ | i
      · exact absurd ⟨j, rfl⟩ hs
      · exact hWa
      · exact (hX i).isAlgebraic
    · exact isAlgebraic_algebraMap (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin ℂ (Set.range g))⟩
  have hle : Cardinal.mk (Fin d) ≤ Algebra.trdeg ℂ D := hind.cardinalMk_le_trdeg
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ y hle
  apply hN
  apply hbasis.1
  rw [map_zero]
  have h := hπ _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
  rw [← h, ← hAevalEqMvPolynomial, aeval_rename]
  rfl

theorem coordFiniteMinimalPrimesOfIs : CoordMvPolynomialCondition := by
  intro ι _ d coord E N hE hN p i₀ b
  classical
  have hfin := (idealMvPolynomial_71 E N p i₀).finite_minimalPrimes_of_isNoetherianRing
  have hex : ∀ Q ∈ (idealMvPolynomial_71 E N p i₀).minimalPrimes, ∃ R : MvPolynomial (Fin d) ℂ,
      R ≠ 0 ∧ aeval (mvPolynomialInProof_704 b p) R ∈ Q := fun Q hQ =>
    rNeAeval_2 E N hE hN p i₀ b Q hQ.1.1 hQ.1.2
  choose! R hR0Impl extInProof_16 using hex
  refine ⟨∏ Q ∈ hfin.toFinset, R Q, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    exact fun Q hQ => hR0Impl Q (hfin.mem_toFinset.mp hQ)
  intro x hx hNeInProof
  have hmem : aeval (mvPolynomialInProof_704 b p) (∏ Q ∈ hfin.toFinset, R Q) ∈
      (idealMvPolynomial_71 E N p i₀).radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    rw [map_prod, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.mpr hQ)]
    exact Q.mul_mem_right _ (extInProof_16 Q hQ)
  obtain ⟨k, hk⟩ := hmem
  have h := ringHomBound_10 coord E N p i₀ hx hNeInProof hk
  rw [RingHom.mem_ker, map_pow] at h
  have key : ∀ f : MvPolynomial (Fin d) ℂ, eval (inlEval coord p i₀ x)
      (aeval (mvPolynomialInProof_704 b p) f) =
        eval (fun j => eval (inlEval coord p i₀ x) (mvPolynomialInProof_704 b p j)) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f j hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
  rw [← evalIdentity_350 coord b p i₀ x, ← key]
  exact (pow_eq_zero_iff'.mp h).1

end Arithmetic.AbelianHeights
