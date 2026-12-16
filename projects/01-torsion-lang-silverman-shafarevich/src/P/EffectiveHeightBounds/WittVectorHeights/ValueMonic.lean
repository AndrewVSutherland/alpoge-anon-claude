module

public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Module

private theorem aevalIdentity_138 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

private theorem aevalEqZero_33 {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aevalIdentity_138 (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem mvPolynomialIdentity_7 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem finrankLeProd {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

private theorem computableGtPow_14 : Computable fun N : ℕ => (N + 1) ^ N :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.succ Primrec.id).to_comp

theorem valueMonic : ComputableCondition_75 := by
  refine ⟨fun N => (N + 1) ^ N, computableGtPow_14, ?_⟩
  intro 𝒞 g M N hT hS
  obtain ⟨-, hConeEquiv, hConeEquivFrame, value, c, hc, H⟩ := hT
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := hS
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have evalRenameInProof : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  have hNatDegreeStrictBound : ∀ j, (q j).natDegree ≤ N := fun j => (hq j).2.2.1
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨aevalDef, hPowEqPowBound_7⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : expInProof M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have hValueNonneg_22 : aevalDef ≠ 0 := by
    rintro rfl
    exact hθ (by rw [hPowEqPowBound_7, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [hPowEqPowBound_7]
    ext
    simp
  obtain ⟨logDetEqMax, hzs⟩ : ∃ logDetEqMax : 𝒞.θ ⊕ 𝒞.η → ℂ, logDetEqMax = fun u =>
      aevalDef⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.elimValue hConeEquiv (fun j => value j τ) τ u := ⟨_, rfl⟩
  have hInlIdentity_23 : logDetEqMax ∘ Sum.inl = i ∘ (y ∘ hConeEquiv) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.elimValue, hPowEqPowBound_7, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ hValueNonneg_22 _
  have hSymbolIdentity : ∀ G ∈ 𝒞.I, aeval logDetEqMax G = 0 := fun G hG => by
    rw [hzs]
    exact aevalEqZero_33 _ 𝒞.I 𝒞.submoduleIdentity _ hrel _ hG
  have hSBound_10 : aeval logDetEqMax (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.hIsWeightedHomogeneousGt_2 α
    rw [hzs, aevalIdentity_138 hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hValueNonneg_22)) hα
  have hBallMembership_2 : ∀ f, aeval logDetEqMax (𝒞.W f) = aevalDef⁻¹ ^ 𝒞.k₁ * (c * genFinsuppMembership M τ (hConeEquivFrame f)) := fun f => by
    rw [hzs, aevalIdentity_138 (𝒞.hIsWeightedHomogeneousGt f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have hcoefImpl : (aeval (R := ℤ) logDetEqMax).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ hConeEquiv)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval logDetEqMax (rename Sum.inl P) = i (aeval (y ∘ hConeEquiv) P)
    rw [aeval_rename, mvPolynomialIdentity_7, hInlIdentity_23]
  have oneLeExpExp : ∀ j, Polynomial.aeval (logDetEqMax (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ hConeEquiv)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) logDetEqMax).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hSymbolIdentity _ (evalRenameInProof j)
    rw [Polynomial.hom_eval₂, hcoefImpl] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => logDetEqMax (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact oneLeExpExp j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨logDetEqMax (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have hptImpl : i' ∘ 𝒞.elimAlgebraMap (y ∘ hConeEquiv) y' = logDetEqMax := by
    funext u
    rcases u with a | j
    · exact (congrFun hInlIdentity_23 a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', hConeEquiv, hConeEquivFrame, y', c * aevalDef⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero hValueNonneg_22)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have hL := finrankLeProd (K := L) (fun j => logDetEqMax (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, oneLeExpExp j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (N + 1)
      fun j _ => (hNatDegreeStrictBound j).trans N.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right N.succ_pos hη
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [mvPolynomialIdentity_7, hptImpl]
    exact hSymbolIdentity G hG
  · intro h
    apply hSBound_10
    rw [← hptImpl, ← mvPolynomialIdentity_7, h, map_zero]
  · intro f
    rw [mvPolynomialIdentity_7, hptImpl, hBallMembership_2 f]
    ring

end Arithmetic.AbelianHeights
