module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.SubringPadicAlgCl

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace LargeGaloisImage.A
noncomputable section
variable {O : ValuationSubring ℂ} {a b : ℂ} {θ c F G : frameInProof → ℂ} {P Q : frameInProof}

theorem dNotMemAdjoin (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [O.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans_lt hb
theorem mulNotMemNonunits (ha : a ∉ O.nonunits) (hb : b ∉ O.nonunits) : a * b ∉ O.nonunits := by
  rw [O.mem_nonunits_iff, not_lt] at ha hb ⊢
  rw [map_mul]; exact one_le_mul ha hb
theorem primrecGtUnpair_3 : (1 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff]
theorem lamGt (ha : a ∉ O.nonunits) : a ≠ 0 ∧ a⁻¹ ∈ O := by rwa [O.mem_nonunits_iff_or, not_or, not_not] at ha
theorem submoduleInProof_54 (ha : a ∉ O.nonunits) (hb : b - a ∈ O.nonunits) : b ∉ O.nonunits :=
  fun h => ha (by simpa using sub_mem h hb)
theorem matrixInProof_8 (ha : a ∈ O) (hb : b - a ∈ O.nonunits) : b ∈ O := by simpa using add_mem (O.nonunits_subset hb) ha

theorem specIdentity {ι κ : Type} [Finite ι] [Fintype κ] (d : ι → κ → ℂ) (h1 : ∀ i a, d i a ∈ O)
    (h2 : ∀ i, ∃ a, d i a ∉ O.nonunits) : ∃ u : κ → ℂ, (∀ a, u a ∈ O) ∧ ∀ i, ∑ a, u a * d i a ∉ O.nonunits := by
  have algebraMapEqSingle : ∀ x : O, IsLocalRing.residue O x = 0 ↔ (x : ℂ) ∈ O.nonunits := fun x =>
    (IsLocalRing.residue_eq_zero_iff x).trans O.coe_mem_nonunits_iff.symm
  have : Infinite (IsLocalRing.ResidueField O) := ⟨fun fin => by
    have := Fintype.ofFinite (IsLocalRing.ResidueField O)
    have l : 1 < Fintype.card (IsLocalRing.ResidueField O) := Fintype.one_lt_card
    have e := FiniteField.pow_card (K := IsLocalRing.ResidueField O)
    generalize Fintype.card (IsLocalRing.ResidueField O) = n at l e
    have dg : (X + C 1 : ℂ[X]).degree < n := by rw [degree_X_add_C]; exact_mod_cast l
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ n - (X + C 1) : ℂ[X]) (by
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]; exact_mod_cast (by omega))
    have m := zMemO_4 (O := O) (monic_X_pow_sub dg) (fun i => by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C]
      refine sub_mem ?_ (add_mem ?_ ?_) <;> split_ifs <;> simp) hz
    have q : (⟨z, m⟩ : O) ^ n = ⟨z, m⟩ + 1 := Subtype.ext (by simpa [sub_eq_zero] using hz)
    have := congrArg (IsLocalRing.residue O) q
    rw [map_pow, e, map_add, map_one] at this
    simp at this⟩
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => Fintype.linearCombination (IsLocalRing.ResidueField O) fun a => IsLocalRing.residue O ⟨_, h1 i a⟩)
    fun i => let ⟨a, h⟩ := h2 i; ⟨Pi.single a 1, by simpa using mt (algebraMapEqSingle ⟨_, h1 i a⟩).1 h⟩
  choose u hu using fun a => IsLocalRing.residue_surjective (x a)
  refine ⟨fun a => u a, fun a => (u a).2, fun i h => hx i ?_⟩
  have := (algebraMapEqSingle (∑ a, u a * ⟨_, h1 i a⟩)).2 (by simpa using h)
  simpa [hu, Fintype.linearCombination_apply] using this

theorem oMembership_19 (h : F ∈ subringPadicAlgCl O θ) (h4 : P.c₄ ∈ O) (ht : θ P ∈ O) : F P ∈ O := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [h, h4, zMemO two_ne_zero (by rw [← subEqPow, powIdentity_7]; exact sub_mem (pow_mem h4 3) (ofNat_mem O 1728)), ht]
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a
  | mul _ _ _ _ a b => exact mul_mem a b

variable (O θ c P Q) in
def Dv (F : frameInProof → ℂ) : Prop := ∃ G ∈ subringPadicAlgCl O θ, ∃ F' ∈ subringPadicAlgCl O θ, G P ∉ O.nonunits ∧ ∀ R, TwoFamGenSymData R → G R * F R = (c R - c Q) * F' R
theorem Dv.gramEqDet {F₁ F₂ A₁ A₂ : frameInProof → ℂ} (h₁ : Dv O θ c P Q F₁) (h₂ : Dv O θ c P Q F₂) (a₁ : A₁ ∈ subringPadicAlgCl O θ)
    (a₂ : A₂ ∈ subringPadicAlgCl O θ) (g : G ∈ subringPadicAlgCl O θ) (u : G P ∉ O.nonunits)
    (e : ∀ R, TwoFamGenSymData R → G R * F R = A₁ R * F₁ R + A₂ R * F₂ R) : Dv O θ c P Q F := by
  obtain ⟨G₁, p1, H₁, p2, p3Impl, primrecGtPair⟩ := h₁
  obtain ⟨G₂, q1Impl, H₂, q2Impl, q3Impl, q4Impl⟩ := h₂
  refine ⟨G₁ * G₂ * G, mul_mem (mul_mem p1 q1Impl) g, A₁ * G₂ * H₁ + A₂ * G₁ * H₂,
    add_mem (mul_mem (mul_mem a₁ q1Impl) p2) (mul_mem (mul_mem a₂ p1) q2Impl), mulNotMemNonunits (mulNotMemNonunits p3Impl q3Impl) u, fun R r => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply]
  linear_combination G₁ R * G₂ R * e R r + A₁ R * G₂ R * primrecGtPair R r + A₂ R * G₁ R * q4Impl R r
theorem valueEqZero_133 (e : ∀ R, F R = 0) : Dv O θ c P Q F := ⟨1, one_mem _, 0, zero_mem _, primrecGtUnpair_3, by simp [e]⟩
theorem subGt_31 {θ' : frameInProof → ℂ} (l : subringPadicAlgCl O θ' ≤ subringPadicAlgCl O θ) (gLePow : Q.c₄ ∈ O) (wittVector_6 : θ Q ∈ O)
    (h4 : Dv O θ c P Q fun R => R.c₄ - Q.c₄) (h6Impl : Dv O θ c P Q fun R => R.c₆ - Q.c₆)
    (ht : Dv O θ c P Q fun R => θ' R - θ' Q) (h : F ∈ subringPadicAlgCl O θ') : Dv O θ c P Q fun R => F R - F Q := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [valueEqZero_133 (by simp), h4, h6Impl, ht]
  | zero => exact valueEqZero_133 (by simp)
  | one => exact valueEqZero_133 (by simp)
  | add _ _ _ _ a b => exact a.gramEqDet b (one_mem _) (one_mem _) (one_mem _) primrecGtUnpair_3 fun R _ => by simp; ring
  | neg _ _ a => exact a.gramEqDet a (neg_mem (one_mem _)) (zero_mem _) (one_mem _) primrecGtUnpair_3 fun R _ => by simp; ring
  | mul _ _ p q a b => exact a.gramEqDet b (subringSubsetClosureMem_2 (oMembership_19 (l q) gLePow wittVector_6)) (l p) (one_mem _) primrecGtUnpair_3 fun R _ => by simp; ring

theorem mvPolynomialEqTotalDegree (T : Finset frameInProof) (l : frameInProof → Filter frameInProof) (ne : ∀ Q, (l Q).NeBot) (hc : c ∈ subringPadicAlgCl O θ)
    (addBound_2 : ∀ F ∈ subringPadicAlgCl O θ, ∀ Q, Tendsto F (l Q) (𝓝 (F Q))) (ev : ∀ Q ∈ T, ∀ᶠ R in l Q, TwoFamGenSymData R ∧ c R ≠ c Q)
    (inj : Set.InjOn c T) (natDegreeBound : ∀ Q ∈ T, ∀ F ∈ subringPadicAlgCl O θ, Dv O θ c P Q fun R => F R - F Q) (k : ℕ) :
    ∀ n : frameInProof → ℕ, ∑ Q ∈ T, n Q = k → ∀ F ∈ subringPadicAlgCl O θ, (∀ Q ∈ T, F =O[l Q] fun R => (c R - c Q) ^ n Q) →
      ∃ G ∈ subringPadicAlgCl O θ, ∃ F' ∈ subringPadicAlgCl O θ, G P ∉ O.nonunits ∧
        ∀ R, TwoFamGenSymData R → G R * F R = (∏ Q ∈ T, (c R - c Q) ^ n Q) * F' R := by
  induction k with
  | zero =>
    refine fun n h F m _ => ⟨1, one_mem _, F, m, primrecGtUnpair_3, fun R _ => ?_⟩
    rw [Finset.prod_eq_one fun Q q => by rw [Finset.sum_eq_zero_iff.1 h Q q, pow_zero]]; rfl
  | succ k ih =>
    intro n h F m o
    obtain ⟨Q, q, n0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne k.succ_ne_zero)
    obtain ⟨n, rfl⟩ : ∃ n' : frameInProof → ℕ, n = fun R => n' R + if R = Q then 1 else 0 :=
      ⟨fun R => n R - if R = Q then 1 else 0, funext fun R => by beta_reduce; split_ifs with e <;> subst_vars <;> omega⟩
    have := ne Q
    have z : F Q = 0 := tendsto_nhds_unique (addBound_2 F m Q) ((o Q q).trans_tendsto (by
      simpa using ((addBound_2 c hc Q).sub_const (c Q)).pow (n Q + 1)))
    obtain ⟨G, g1, H, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := natDegreeBound Q q F m
    simp only [z, sub_zero] at subgroupInProof_2
    obtain ⟨G', p1, H', p2, p3Impl, primrecGtPair⟩ := ih n (by simpa [Finset.sum_add_distrib, q] using h) H g2 fun Q' q' => by
      have b := (((addBound_2 G g1 Q').isBigO_one ℂ).mul (o Q' q'))
      by_cases e : Q' = Q
      · subst e
        refine (b.mul (isBigO_refl (fun R => (c R - c Q')⁻¹) _)).congr' ?_ ?_ <;> filter_upwards [ev Q' q'] with R r <;>
          have := sub_ne_zero.2 r.2
        · rw [subgroupInProof_2 R r.1]; field_simp
        · rw [if_pos rfl]; field_simp; ring
      · have n1 : c Q' - c Q ≠ 0 := sub_ne_zero.2 fun k => e (inj q' q k)
        have t := (addBound_2 c hc Q').sub_const (c Q)
        refine (b.mul ((t.inv₀ n1).isBigO_one ℂ)).congr' ?_ (.of_forall fun R => by simp [e])
        filter_upwards [ev Q' q', t.eventually_ne n1] with R r k
        rw [subgroupInProof_2 R r.1]; field_simp
    refine ⟨G' * G, mul_mem p1 g1, H', p2, mulNotMemNonunits p3Impl continuousLinearMapInProof, fun R r => ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', if_pos q, Pi.mul_apply]
    linear_combination G' R * subgroupInProof_2 R r + (c R - c Q) * primrecGtPair R r

def chartImpl (Q : frameInProof) (τ : ℍ) : frameInProof := ⟨τ, Q.u * (periodPair_5 τ / periodPair_5 Q.τ) ^ ((6 : ℕ) : ℂ)⁻¹, by
  rw [mul_pow, Complex.cpow_nat_inv_pow _ (by norm_num), Q.metricStrictBound, mul_div_cancel₀ _ (periodPairNeZero _)]⟩
theorem tendstoDistinct_5 {N k : ℕ} [Fact (1 < N)] (h : Hom O N k F) (Q : frameInProof) :
    Tendsto F (map (chartImpl Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  obtain ⟨_, ⟨f, A, φ, a, b⟩, rfl⟩ := h
  have d : Continuous periodPair_5 := by
    rw [funext periodPairEqModularForm]; exact continuous_const.mul CuspForm.discriminant.holo'.continuous
  have e : Tendsto (fun τ => (chartImpl Q τ).u) (𝓝 Q.τ) (𝓝 Q.u) := by
    have := (((d.tendsto Q.τ).div_const (periodPair_5 Q.τ)).cpow (tendsto_const_nhds (x := ((6 : ℕ) : ℂ)⁻¹))
      (by simp [periodPairNeZero])).const_mul Q.u
    rwa [div_self (periodPairNeZero _), Complex.one_cpow, mul_one] at this
  rw [tendsto_map'_iff]
  simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, b, valuationInProof_2]
  exact (((a.mDiff (zero_lt_one.trans Fact.out)).continuous.tendsto _).mul
    ((tendsto_const_nhds.div e (valueNeZero_26 Q)).pow k)).mono_left nhdsWithin_le_nhds
theorem tendstoDistinct_3 {N k : ℕ} [Fact (1 < N)] (t : Hom O N k θ) (h : F ∈ subringPadicAlgCl O θ) (Q : frameInProof) :
    Tendsto F (map (chartImpl Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [tendsto_const_nhds, tendstoDistinct_5 (O := O) (N := N) frameInProof_65 Q, tendstoDistinct_5 (O := O) (N := N) frameInProof_62 Q, tendstoDistinct_5 t Q]
  | zero => exact tendsto_const_nhds
  | one => exact tendsto_const_nhds
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => exact a.neg
  | mul _ _ _ _ a b => exact a.mul b

theorem exceptionalInl (h : WithoutComplexMultiplicationImpl Q.τ) : TwoFamGenSymData Q := by
  have k : Nat.card {g : SL(2, ℤ) // g • Q.τ = Q.τ} ≤ Nat.card ({1, -1} : Set SL(2, ℤ)) := by
    refine Nat.card_mono (s := {g : SL(2, ℤ) | g • Q.τ = Q.τ}) (Set.toFinite _) fun g e => ?_
    obtain ⟨k, hk⟩ := h g.1 ⟨by simp, by
      have := congrArg UpperHalfPlane.coe (show g • Q.τ = Q.τ from e)
      have a := valueNeZero_229 g Q
      rw [coe_specialLinearGroup_apply, div_eq_iff (by simpa [GenElimCondition.corollariesInProof_15] using a)] at this
      simpa [mul_comm] using this⟩
    have d := g.2
    rw [hk, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at d
    rcases d with rfl | rfl
    exacts [.inl (Subtype.ext (by simpa using hk)), .inr (Subtype.ext (by simpa using hk))]
  rw [cardCondition_2.2.2.2.2.2, Nat.card_coe_set_eq] at k
  have := k.trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at this
  split_ifs at this with a b
  · omega
  · omega
  exact ⟨fun e => a (by rw [powIdentity_7, e]; simp), fun e => b (sub_eq_zero.1 (by rw [subEqPow, e]; simp))⟩

theorem fEqPow_3 {f : ℍ → ℂ} (hf : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f) (g : TwoFamGenSymData Q) :
    (∀ᶠ τ in 𝓝[≠] Q.τ, modularFormDiscriminant τ ≠ modularFormDiscriminant Q.τ) ∧
      ∀ m : ℕ, m ≤ valuationIdentity f Q.τ → f =O[𝓝[≠] Q.τ] fun τ => (modularFormDiscriminant τ - modularFormDiscriminant Q.τ) ^ m := by
  have analyticAtGtPolynomial : ∀ f : ℍ → ℂ, MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f →
      AnalyticAt ℂ (fun z => f (ofComplex z)) Q.τ := fun f h =>
    (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds Q.τ.2)
  have t : Tendsto UpperHalfPlane.coe (𝓝[≠] Q.τ) (𝓝 Q.τ) :=
    (UpperHalfPlane.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  have o := cardCondition_2.2.1 Q.τ
  rw [if_neg (by rw [powIdentity_7]; exact pow_ne_zero _ g.1), if_neg fun e => pow_ne_zero 2 g.2 (by rw [← subEqPow, e, sub_self])] at o
  obtain ⟨h, h1, h2, h3⟩ := (((analyticAtGtPolynomial _ cardCondition_2.2.2.2.2.1.choose_spec.2.1).sub analyticAt_const).analyticOrderAt_eq_natCast
    (n := 1)).1 o
  replace h3 := t.eventually h3
  simp only [Pi.sub_apply, ofComplex_apply, pow_one, smul_eq_mul] at h3
  have h4 := h1.continuousAt.tendsto.comp t
  refine ⟨?_, fun m l => ?_⟩
  · filter_upwards [h3, h4.eventually_ne h2, self_mem_nhdsWithin] with τ a b c
    exact sub_ne_zero.1 (a ▸ mul_ne_zero (sub_ne_zero.2 (mt UpperHalfPlane.ext c)) b)
  obtain ⟨k, k1Impl, k2Impl⟩ := (natCast_le_analyticOrderAt (analyticAtGtPolynomial f hf)).1 l
  replace k2Impl := t.eventually k2Impl
  simp only [ofComplex_apply, smul_eq_mul] at k2Impl
  refine ((isBigO_refl (fun τ => (modularFormDiscriminant τ - modularFormDiscriminant Q.τ) ^ m) _).mul
    (((k1Impl.continuousAt.tendsto.comp t).div (h4.pow m) (pow_ne_zero _ h2)).isBigO_one ℂ)).congr' ?_ (by simp)
  filter_upwards [h3, h4.eventually_ne h2, k2Impl] with τ a b c
  simp only [Function.comp, Pi.div_apply] at b ⊢
  rw [a, c, mul_pow]; field_simp
end
end LargeGaloisImage.A
