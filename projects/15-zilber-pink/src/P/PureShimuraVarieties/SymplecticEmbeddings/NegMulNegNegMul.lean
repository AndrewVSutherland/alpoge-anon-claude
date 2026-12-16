import P.PureShimuraVarieties.SymplecticEmbeddings.IMemRules

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.hMap_21
open Matrix Complex BinaryPolynomialImpl PureShimura.L
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
open Lie (colIdentity)

variable {D : Dt} {g g' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}

theorem memOrInvMemElim {t : ℂ} (h : t * t = -1) : ValuationSubringIdealCondition 2 t := fun q O σ p n v b => by
  have o : t ∈ O := (O.mem_or_inv_mem t).elim id fun o => by
    rw [inv_eq_of_mul_eq_one_right (b := -t) (by rw [mul_neg, h, neg_neg])] at o
    simpa using neg_mem o
  have e : σ t * σ t = t * t := by rw [← map_mul, h, map_neg, map_one]
  refine (mul_self_eq_mul_self_iff.1 e).resolve_right fun e => ?_
  have v2 := comapIffValuation_9 (O.valuation_le_one ⟨t, o⟩) (b t o (IsAlgebraic.of_pow two_pos (by rw [pow_two, h]; exact isAlgebraic_one.neg)))
  obtain ⟨k, rfl⟩ := p.odd_of_ne_two fun e => n (e ▸ dvd_rfl)
  have v3 := comapIffValuation_9 (O.valuation_le_one ⟨k, natCast_mem O k⟩) v2
  rw [← map_mul, ← map_mul] at v3
  have := O.valuation.map_sub_lt v v3
  rw [show ((2 * k + 1 : ℕ) : ℂ) - k * (t * (σ t - t)) = 1 by rw [e]; push_cast; linear_combination 2 * k * h, map_one] at this
  exact lt_irrefl _ this
theorem aMemSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {v : ι → ℂ} {a : ℂ} (v0 : v ≠ 0) (e : A *ᵥ v = a • v) :
    a ∈ spectrum ℂ A := spectrum.mem_iff.2 fun u => v0 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero (by
  rw [sub_mulVec, e, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]))
theorem mulEqSubring (j : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) : ∀ a ∈ subalgebraInProof_20 U ρ i,
    ∃ p ∈ Algebra.adjoin ℚ (ρ '' U), ∃ q ∈ Algebra.adjoin ℚ (ρ '' U), a = p + i * q := fun a m => by
  have k : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), p * i = i * p := fun p m =>
    mulIdentity_34 m (by rintro _ ⟨x, a, rfl⟩; exact (c x a).symm)
  induction m using Algebra.adjoin_induction with
  | mem s m =>
    rcases m with rfl | m
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
    · exact ⟨s, Algebra.subset_adjoin m, 0, zero_mem _, by simp⟩
  | algebraMap r => exact ⟨_, algebraMap_mem _ r, 0, zero_mem _, by simp⟩
  | add s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, add_mem a b, _, add_mem a' b', by noncomm_ring⟩
  | mul s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, sub_mem (mul_mem a b) (mul_mem a' b'), _, add_mem (mul_mem a b') (mul_mem a' b), by
      linear_combination (norm := noncomm_ring) k p a * q' + i * k q a' * q' + j * (q * q')⟩

theorem negMulNegNegMul (al : IsOfFinOrderExpCondition) : SubfieldCardCondition := fun D g => ⟨0, fun y U ρ τ i h r t a m z s => by
  obtain ⟨j, -, c⟩ := h.im
  obtain ⟨_, al⟩ := al D g
  obtain ⟨α, hOneBound_38, hOutIdentity_2, hArbitrary, hArbitrary_2⟩ := al y U ρ τ i h ρ τ (-i) h.re (by rw [neg_mul_neg, j]) fun x a => by rw [neg_mul, mul_neg, c x a]
  have le : Algebra.adjoin ℚ (ρ '' U) ≤ subalgebraInProof_20 U ρ i := Algebra.adjoin_mono (Set.subset_insert _ _)
  have iA : i ∈ subalgebraInProof_20 U ρ i := Algebra.subset_adjoin (.inl rfl)
  have f : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), α p = p := fun p m => by
    induction m using Algebra.adjoin_induction with
    | mem s m => obtain ⟨x, a, rfl⟩ := m; exact hArbitrary x a
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, hOneBound_38]
    | add s t _ _ a b => rw [map_add, a, b]
    | mul s t u v a b => rw [hArbitrary_2 _ (le u) _ (le v), a, b]
  obtain ⟨p, p1, q, q1Impl, rfl⟩ := mulEqSubring j c a m.1
  have k : ∀ x ∈ U, p * ρ x = ρ x * p ∧ q * ρ x = ρ x * q := fun x a => by
    have xA : ρ x ∈ subalgebraInProof_20 U ρ i := Algebra.subset_adjoin (.inr ⟨x, a, rfl⟩)
    have e : ρ x * (p + i * q) = (p + i * q) * ρ x := m.2 _ xA
    have e' := congrArg α e
    rw [hArbitrary_2 _ xA _ m.1, hArbitrary_2 _ m.1 _ xA, map_add, hArbitrary_2 _ iA _ (le q1Impl), f p p1, f q q1Impl, hOutIdentity_2, hArbitrary x a] at e'
    have e1 : p * ρ x = ρ x * p := smul_right_injective _ (two_ne_zero (α := ℚ)) (by
      simp only [two_smul]; linear_combination (norm := noncomm_ring) -e - e')
    exact ⟨e1, by linear_combination (norm := noncomm_ring) i * e + i * e1 + i * c x a * q + j * (q * ρ x) - j * (ρ x * q)⟩
  have ce : ∀ w ∈ subalgebraInProof_20 U ρ i, (∀ x ∈ U, w * ρ x = ρ x * w) → w ∈ subalgebraMatrix (subalgebraInProof_20 U ρ i) := fun w n e => ⟨n, fun b o => mulIdentity_34 o (by
    rintro _ (rfl | ⟨x, a, rfl⟩)
    exacts [(mulIdentity_34 n (iMemRules_2 h)).symm, (e x a).symm])⟩
  obtain ⟨v, v0, v1, v2⟩ := evalGt_6 (Z := matrixInProof_10 ℂ '' subalgebraMatrix (subalgebraInProof_20 U ρ i)) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
    rw [← map_mul, ← map_mul, b.2 A a.1]) ⟨_, m, rfl⟩ s
  obtain ⟨a, e1⟩ := v2 _ ⟨p, ce p (le p1) fun x a => (k x a).1, rfl⟩
  obtain ⟨b, e2⟩ := v2 _ ⟨q, ce q (le q1Impl) fun x a => (k x a).2, rfl⟩
  obtain ⟨w, e3Impl⟩ := v2 _ ⟨i, ce i iA c, rfl⟩
  have w1Impl : w * w = -1 := smul_left_injective ℂ v0 (by
    show (w * w) • v = (-1 : ℂ) • v
    rw [mul_smul, ← e3Impl, ← mulVec_smul, ← e3Impl, mulVec_mulVec, ← map_mul, j, map_neg, map_one, neg_mulVec, one_mulVec, neg_one_smul])
  have z1Impl : z = a + b * w := smul_left_injective ℂ v0 (by
    show z • v = (a + b * w) • v
    rw [← v1, map_add, map_mul, add_mulVec, ← mulVec_mulVec, e1, e2, mulVec_smul, e3Impl, add_smul, mul_smul])
  intro l O σ l1 l2Impl expLeNorm logLeMul
  have n : ¬l ∣ r := fun o => l2Impl (o.mul_left 2)
  rw [z1Impl, map_add, map_mul, t.2 p p1 (fun x a => (k x a).1) a (aMemSpectrum v0 e1) l O σ l1 n expLeNorm logLeMul,
    t.2 q q1Impl (fun x a => (k x a).2) b (aMemSpectrum v0 e2) l O σ l1 n expLeNorm logLeMul, memOrInvMemElim w1Impl l O σ l1 (fun o => l2Impl (o.mul_right r)) expLeNorm logLeMul]⟩

end PureShimura.SymplecticEmbeddings.hMap_21
