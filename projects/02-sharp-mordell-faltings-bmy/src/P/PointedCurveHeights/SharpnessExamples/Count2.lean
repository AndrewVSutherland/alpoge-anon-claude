import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl


namespace charZeroRingHom_3
section subringInProof_10
variable {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)

def eMembership_3 (c : K) (hc : ValuationSubringAlgebraMapCondition j c) : regularOff j := ⟨j c, Algebra.subset_adjoin ⟨c, hc, rfl⟩⟩

lemma addMem_2 {a b : K} (ha : ValuationSubringAlgebraMapCondition j a) (hb : ValuationSubringAlgebraMapCondition j b) : ValuationSubringAlgebraMapCondition j (a + b) :=
  fun P h1 h2 => add_mem (ha P h1 h2) (hb P h1 h2)

lemma mulMem {a b : K} (ha : ValuationSubringAlgebraMapCondition j a) (hb : ValuationSubringAlgebraMapCondition j b) : ValuationSubringAlgebraMapCondition j (a * b) :=
  fun P h1 h2 => mul_mem (ha P h1 h2) (hb P h1 h2)

lemma algebraMapInProof_76 (a : k) : ValuationSubringAlgebraMapCondition j (algebraMap k K a) := fun _ h1 _ => h1 a

lemma algebraMapInProof_111 : ValuationSubringAlgebraMapCondition j 1 := by simpa using algebraMapInProof_76 j (1 : k)

lemma negMem {a : K} (ha : ValuationSubringAlgebraMapCondition j a) : ValuationSubringAlgebraMapCondition j (-a) := fun P h1 h2 => neg_mem (ha P h1 h2)

lemma eMembershipIdentity_3 {a b : K} (ha : ValuationSubringAlgebraMapCondition j a) (hb : ValuationSubringAlgebraMapCondition j b) :
    eMembership_3 j (a * b) (mulMem j ha hb) = eMembership_3 j a ha * eMembership_3 j b hb := Subtype.ext (map_mul j a b)

lemma eMembershipIdentity {a b : K} (ha : ValuationSubringAlgebraMapCondition j a) (hb : ValuationSubringAlgebraMapCondition j b) :
    eMembership_3 j (a + b) (addMem_2 j ha hb) = eMembership_3 j a ha + eMembership_3 j b hb := Subtype.ext (map_add j a b)

lemma eMembershipEqAlgebraMap (a : k) : eMembership_3 j (algebraMap k K a) (algebraMapInProof_76 j a) = algebraMap k (regularOff j)
    a :=
  Subtype.ext (j.commutes a)

lemma eMembershipIdentity_2 {a b : K} (h : a = b) (ha : ValuationSubringAlgebraMapCondition j a) (hb : ValuationSubringAlgebraMapCondition j b) : eMembership_3 j a ha = eMembership_3 j b hb
    := by
  subst h; rfl

def Val (χ : regularOff j →+* ℂ) (f : K) (w : ℂ) : Prop :=
  ∃ (c : K) (hc : ValuationSubringAlgebraMapCondition j c) (hcf : ValuationSubringAlgebraMapCondition j (c * f)), χ (eMembership_3 j c hc) ≠ 0 ∧
    χ (eMembership_3 j (c * f) hcf) = w * χ (eMembership_3 j c hc)

variable {j} {χ : regularOff j →+* ℂ} {σ : k →+* ℂ}

lemma Val.isomorphicImpl {f : K} {w w' : ℂ} (h : Val j χ f w) (h' : Val j χ f w') : w = w' := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := h
  obtain ⟨c', hc', hAddIdentity_91, hCoeffEqPosOfNeZero, hw'⟩ := h'
  have e1 := eMembershipIdentity_3 j hcf hc'
  have e2 := eMembershipIdentity_3 j hAddIdentity_91 hc
  have e3Impl : eMembership_3 j (c * f * c') (mulMem j hcf hc') = eMembership_3 j (c' * f * c) (mulMem j hAddIdentity_91 hc) :=
    eMembershipIdentity_2 j (by ring) _ _
  rw [e1, e2] at e3Impl
  have e4 := congrArg χ e3Impl
  rw [map_mul, map_mul, hw, hw'] at e4
  have : (w - w') * (χ (eMembership_3 j c hc) * χ (eMembership_3 j c' hc')) = 0 := by linear_combination e4
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hc0 hCoeffEqPosOfNeZero)

lemma Val.valEMembership {f : K} (hf : ValuationSubringAlgebraMapCondition j f) : Val j χ f (χ (eMembership_3 j f hf)) := by
  refine ⟨1, algebraMapInProof_111 j, by simpa using hf, ?_, ?_⟩
  · rw [eMembershipIdentity_2 j (map_one (algebraMap k K)).symm (algebraMapInProof_111 j) (algebraMapInProof_76 j 1), eMembershipEqAlgebraMap];
      simp
  · rw [eMembershipIdentity_2 j (map_one (algebraMap k K)).symm (algebraMapInProof_111 j) (algebraMapInProof_76 j 1), eMembershipEqAlgebraMap]
    simp only [map_one, mul_one]; exact congrArg χ (eMembershipIdentity_2 j (one_mul f) _ _)

lemma Val.add {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f + g) (w + v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, hCoeffEqPosOfNeZero, hvImpl⟩ := hg
  have h1 : ValuationSubringAlgebraMapCondition j (c * c' * (f + g)) := by
    convert addMem_2 j (mulMem j hcf hc') (mulMem j hcg hc) using 1; ring
  refine ⟨c * c', mulMem j hc hc', h1,
    by rw [eMembershipIdentity_3 j hc hc', map_mul]; exact mul_ne_zero hc0 hCoeffEqPosOfNeZero, ?_⟩
  rw [eMembershipIdentity_2 j (show c * c' * (f + g) = c * f * c' + c' * g * c by ring) h1
    (addMem_2 j (mulMem j hcf hc') (mulMem j hcg hc)), eMembershipIdentity j (mulMem j hcf hc')
        (mulMem j hcg hc),
    eMembershipIdentity_3 j hcf hc', eMembershipIdentity_3 j hcg hc, eMembershipIdentity_3 j hc hc']
  simp only [map_add, map_mul, hw, hvImpl]; ring

lemma Val.mul {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f * g) (w * v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, hCoeffEqPosOfNeZero, hvImpl⟩ := hg
  have h1 : ValuationSubringAlgebraMapCondition j (c * c' * (f * g)) := by
    convert mulMem j hcf hcg using 1; ring
  refine ⟨c * c', mulMem j hc hc', h1,
    by rw [eMembershipIdentity_3 j hc hc', map_mul]; exact mul_ne_zero hc0 hCoeffEqPosOfNeZero, ?_⟩
  rw [eMembershipIdentity_2 j (show c * c' * (f * g) = c * f * (c' * g) by ring) h1 (mulMem j hcf hcg),
      eMembershipIdentity_3 j hcf hcg,
    eMembershipIdentity_3 j hc hc']
  simp only [map_mul, hw, hvImpl]; ring

lemma Val.const (hχ : χ.comp (algebraMap k (regularOff j)) = σ) (a : k) :
    Val j χ (algebraMap k K a) (σ a) := by
  have := Val.valEMembership (χ := χ) (algebraMapInProof_76 j a)
  rwa [eMembershipEqAlgebraMap, ← RingHom.comp_apply, hχ] at this

end subringInProof_10
end charZeroRingHom_3

namespace charZeroRingHom_3
section evalEvalInProof_18
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {χ : regularOff j →+* ℂ} {σ : k →+* ℂ}

lemma Val.ackMembership (hχ : χ.comp (algebraMap k (regularOff j)) = σ) : Val j χ 1 1 := by
  simpa using Val.const hχ 1

lemma Val.aevalIff (hχ : χ.comp (algebraMap k (regularOff j)) = σ) : Val j χ 0 0 := by
  simpa using Val.const hχ 0

lemma Val.existsCharZeroIsAlgClosed (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {f : K} {w : ℂ} (h : Val j χ f w) :
    Val j χ (-f) (-w) := by
  simpa using (Val.const hχ (-1)).mul h

lemma Val.pow {f : K} {w : ℂ} (hχ : χ.comp (algebraMap k (regularOff j)) = σ) (h : Val j χ f w) (n
    : ℕ) :
    Val j χ (f ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using Val.ackMembership hχ
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Val.fderivIdentity {f : K} {w : ℂ} (hf : f ≠ 0) (h : Val j χ f w) (hw : w ≠ 0) : Val j χ f⁻¹ w⁻¹ := by
  obtain ⟨c, hc, hcf, hc0, hw'⟩ := h
  have hb : ValuationSubringAlgebraMapCondition j (c * f * f⁻¹) := by rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one]
  refine ⟨c * f, hcf, hb, by rw [hw']; exact mul_ne_zero hw hc0, ?_⟩
  rw [eMembershipIdentity_2 j (show c * f * f⁻¹ = c by rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]) hb hc, hw']
  field_simp

lemma Val.wNeZero_2 (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {f : K} {w v : ℂ} (hf : f
    ≠ 0)
    (h : Val j χ f w) (h' : Val j χ f⁻¹ v) : w ≠ 0 := by
  have := h.mul h'
  rw [mul_inv_cancel₀ hf] at this
  have e := this.isomorphicImpl (Val.ackMembership hχ)
  intro hw; rw [hw, zero_mul] at e; exact zero_ne_one e

lemma Val.starRingEndEqPadicAlgCl (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {x : K} {z : ℂ} (hx : Val j χ x z)
    (P : k[X]) : Val j χ (aeval x P) ((P.map σ).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (Val.const hχ a).mul (hx.pow hχ n)

lemma Val.valEval (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {x φ : K} {z T : ℂ} (hx : Val j χ
    x z)
    (hφ : Val j χ φ T) (Q : k[X][X]) :
    Val j χ (Q.eval₂ (aeval x).toRingHom φ) ((Q.map (mapRingHom σ)).evalEval z T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add] using hp.add hq
  | monomial n a =>
    have := (Val.starRingEndEqPadicAlgCl hχ hx a).mul (hφ.pow hχ n)
    simpa [← C_mul_X_pow_eq_monomial, evalEval] using this

end evalEvalInProof_18
end charZeroRingHom_3

namespace charZeroRingHom_3
section Int
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {φ : K}

lemma uMemO (P : ValuationSubring K) (h1 : ∀ a, algebraMap k K a ∈ P) (hφ : φ ∈ P) {f : K}
    (hf : IsIntegral (Algebra.adjoin k {φ}) f) : f ∈ P := by
  let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := h1 }
  have hle : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
  obtain ⟨p, hm, hp⟩ := hf
  let ι : Algebra.adjoin k {φ} →+* P :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' :=
        rfl,
      map_add' := fun _ _ => rfl }
  have : IsIntegral P f := ⟨p.map ι, hm.map ι, by rw [eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P) (K := K)).1 this
  rw [← hy]; exact y.2

lemma evalEvalInProof_12 (hφ : ValuationSubringAlgebraMapCondition j φ) {f : K} (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    ValuationSubringAlgebraMapCondition j f :=
  fun P h1 h2 => uMemO P h1 (hφ P h1 h2) hf

lemma isIntegralAdjoin_38 (hordImpl : (j φ).order < 0) {f : K} (hf : ValuationSubringAlgebraMapCondition j f) :
    IsIntegral (Algebra.adjoin k {φ}) f := by
  by_contra h
  have hR : f ∉ (integralClosure (Algebra.adjoin k {φ}) K).toSubring := h
  obtain ⟨V, hVarsSubsetV, hfVImpl⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine hfVImpl (hf V (fun a => hVarsSubsetV ?_) ⟨φ, hVarsSubsetV ?_, hordImpl⟩)
  · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k {φ}) K a]
    exact Subalgebra.algebraMap_mem _ _
  · exact (isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ})))

lemma pNeAeval_2 (hφ : ValuationSubringAlgebraMapCondition j φ)
    (hclImpl : ∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f))
    {c : K} (hc0 : c ≠ 0) : ∃ P : k[X], P ≠ 0 ∧ ∃ c', ValuationSubringAlgebraMapCondition j c' ∧ c * c' = aeval φ P := by
  obtain ⟨d, hd, hd0Impl, hint⟩ := hclImpl c⁻¹
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  refine ⟨P, fun h => hd0Impl (by simp [h]), _, evalEvalInProof_12 hφ hint, ?_⟩
  field_simp
  rfl

lemma existsSubalgebraAlgebraMap {σ : k →+* ℂ} (hφ : ValuationSubringAlgebraMapCondition j φ)
    (hMatrixBound : ∀ f : K, ∃ c, c ≠ 0 ∧ ValuationSubringAlgebraMapCondition j c ∧ ValuationSubringAlgebraMapCondition j (c * f))
    (hdivImpl : ∀ c : K, c ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c', ValuationSubringAlgebraMapCondition j c' ∧ c * c' = aeval φ P) (f : K) :
    ∃ E : Finset ℂ, ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ →
      χ (eMembership_3 j φ hφ) ∉ E → ∃ w, Val j χ f w := by
  obtain ⟨c, hc0, hc, hcf⟩ := hMatrixBound f
  obtain ⟨P, hP, c', hc', hcc⟩ := hdivImpl c hc0
  classical
  refine ⟨(P.map σ).roots.toFinset, fun χ hχ hT => ?_⟩
  have hAevalEqMulMem : ValuationSubringAlgebraMapCondition j (aeval φ P) := hcc ▸ mulMem j hc hc'
  have e1 := (Val.valEMembership (χ := χ) hAevalEqMulMem).isomorphicImpl (Val.starRingEndEqPadicAlgCl hχ (Val.valEMembership hφ) P)
  have e2 : χ (eMembership_3 j c hc) * χ (eMembership_3 j c' hc') = χ (eMembership_3 j (aeval φ P) hAevalEqMulMem) := by
    rw [← map_mul, ← eMembershipIdentity_3]; exact congrArg χ (eMembershipIdentity_2 j hcc _ _)
  have hNeInProof : χ (eMembership_3 j (aeval φ P) hAevalEqMulMem) ≠ 0 := by
    rw [e1]; intro h0
    apply hT
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero_iff σ.injective |>.2 hP)]
    exact h0
  refine ⟨χ (eMembership_3 j (c * f) hcf) / χ (eMembership_3 j c hc), c, hc, hcf, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at e2; exact hNeInProof e2.symm
  · have : χ (eMembership_3 j c hc) ≠ 0 := by intro h0; rw [h0, zero_mul] at e2; exact hNeInProof e2.symm
    field_simp

end Int
end charZeroRingHom_3


namespace charZeroRingHom_3
section Chain
variable {k : Type} [Field k]

def derivationRatFunc_2 (Q : k[X][X]) : k[X][X] := ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

lemma coeffEqDerivative_11 (Q : k[X][X]) (i : ℕ) : (derivationRatFunc_2 Q).coeff i = derivative (Q.coeff i) := by
  classical
  simp only [derivationRatFunc_2, finsetSum_coeff, coeff_monomial]
  by_cases h : i ∈ Q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h' => absurd h h'), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = i) => h (e ▸ hb))),
      notMem_support_iff.1 h,
      derivative_zero]

lemma addIdentity_903 (p q : k[X][X]) : derivationRatFunc_2 (p + q) = derivationRatFunc_2 p + derivationRatFunc_2 q := by ext1 i; simp [coeffEqDerivative_11]

lemma monomialIdentity_76 (n : ℕ) (a : k[X]) : derivationRatFunc_2 (monomial n a) = monomial n (derivative a) := by
  ext1 i; simp only [coeffEqDerivative_11, coeff_monomial]; split_ifs <;> simp

lemma differentialEqAevalAeval (D : Derivation k k⸨X⸩ k⸨X⸩) (u v : k⸨X⸩) (Q : k[X][X]) :
    D (Q.eval₂ (aeval u).toRingHom v) = (derivationRatFunc_2 Q).eval₂ (aeval u).toRingHom v * D u +
      (derivative Q).eval₂ (aeval u).toRingHom v * D v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, addIdentity_903, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eval₂_monomial, monomialIdentity_76, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, smul_eq_mul, map_mul,
      map_natCast, nsmul_eq_mul]
    ring

lemma map_eval₂ {L : Type} [CommRing L] [Algebra k L] {K : Type} [Field K] [Algebra k K] (j : K
    →ₐ[k] L) (x φ : K) (Q : k[X][X]) :
    j (Q.eval₂ (aeval x).toRingHom φ) = Q.eval₂ (aeval (j x)).toRingHom (j φ) := by
  have h : (j : K →+* L).comp (aeval x).toRingHom = (aeval (j x)).toRingHom :=
    RingHom.ext fun p : k[X] => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (aeval_algHom_apply j x p).symm
  calc j (Q.eval₂ (aeval x).toRingHom φ) = (j : K →+* L) (Q.eval₂ (aeval x).toRingHom φ) := rfl
    _ = Q.eval₂ ((j : K →+* L).comp (aeval x).toRingHom) (j φ) := hom_eval₂ _ _ _ _
    _ = _ := by rw [h]

end Chain

section Rel
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev optionEquivLeftEqAeval_2 (x ψ : K) (Q : k[X][X]) : K := Q.eval₂ (aeval x).toRingHom ψ

lemma pNePolynomial (x ψ : K) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ optionEquivLeftEqAeval_2 x ψ Q = 0 := by
  set d := finrank k⟮x⟯ K
  have hli : ¬ LinearIndependent k⟮x⟯ (fun i : Fin (d + 1) => ψ ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [d] at this
  obtain ⟨g, hg, i0, hi0Impl⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (g i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g i : K)).1 (g i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  let c : Fin (d + 1) → k[X] := fun i => r i * ∏ l ∈ Finset.univ.erase i, s l
  let Q : k[X][X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
  have hS : ∏ l, aeval x (s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs l
  have hc : ∀ i, aeval x (c i) = (g i : K) * ∏ l, aeval x (s l) := by
    intro i
    simp only [c, map_mul, map_prod, hrs i, ← Finset.mul_prod_erase Finset.univ (fun l => aeval x
        (s l))
      (Finset.mem_univ i)]
    field_simp [hs i]
  have hcoeff : Q.coeff i0 = c i0 := by
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i0 (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp), if_pos
        rfl]
  refine ⟨Q, fun h0 => ?_, ?_, ?_⟩
  · have : aeval x (c i0) = 0 := by rw [← hcoeff, h0, coeff_zero, map_zero]
    rw [hc] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hi0Impl (by exact_mod_cast h)
    · exact hS h
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · simp only [optionEquivLeftEqAeval_2, Q, eval₂_finsetSum, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hc]
    have h2 : ∑ i, (g i : K) * ψ ^ (i : ℕ) = 0 := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hg; exact hg
    calc ∑ i, ((g i : K) * ∏ l, aeval x (s l)) * ψ ^ (i : ℕ)
        = (∑ i, (g i : K) * ψ ^ (i : ℕ)) * ∏ l, aeval x (s l) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2, zero_mul]

lemma qNeNatDegree_4 [CharZero k] (x ψ : K) (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ optionEquivLeftEqAeval_2 x ψ Q = 0 ∧
      optionEquivLeftEqAeval_2 x ψ (derivative Q) ≠ 0 := by
  classical
  have hex : ∃ m, ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ optionEquivLeftEqAeval_2 x ψ Q = 0 := by
    obtain ⟨Q, hQ, -, he⟩ := pNePolynomial (k := k) x ψ
    exact ⟨_, Q, hQ, rfl, he⟩
  obtain ⟨Q, hQ, hdegImpl, he⟩ := Nat.find_spec hex
  obtain ⟨Q', hQ', coeffInProof_54, heImpl⟩ := pNePolynomial (k := k) x ψ
  refine ⟨Q, hQ, ?_, he, fun hd => ?_⟩
  · rw [hdegImpl]; exact (Nat.find_min' hex ⟨Q', hQ', rfl, heImpl⟩).trans coeffInProof_54
  · have hn : Q.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at he hQ
      simp only [optionEquivLeftEqAeval_2, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
      have := (transcendental_iff_injective.1 hx) (he.trans (map_zero (aeval x)).symm)
      exact hQ (by rw [this, C_0])
    have hD : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
    have := natDegree_derivative_lt hn
    rw [hdegImpl] at this
    exact absurd (Nat.find_min hex this) (not_not.2 ⟨_, hD, rfl, hd⟩)

end Rel
end charZeroRingHom_3

namespace charZeroRingHom_3
section Deriv
variable {k : Type} [Field k]

lemma laurentSeriesEqOne : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

lemma derivativeNeZero [CharZero k] (f : k⸨X⸩) (h : f.order < 0) : LaurentSeries.derivative k f
    ≠ 0 := by
  intro h0
  have hf : f ≠ 0 := by intro e; rw [e, HahnSeries.order_zero] at h; exact lt_irrefl _ h
  have hc : f.coeff f.order ≠ 0 := fun e => hf (HahnSeries.coeff_order_eq_zero.1 e)
  have := congrArg (fun g : k⸨X⸩ => g.coeff (f.order - 1)) h0
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    Nat.cast_one, sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (Int.cast_eq_zero.1 h1) (ne_of_lt h)
  · exact hc h1

variable {K : Type} [Field K] [Algebra k K]

lemma derivativeDistinct_3 [CharZero k] (D : Derivation k k⸨X⸩ k⸨X⸩) (hD : ∀ f, D f = LaurentSeries.derivative
    k f)
    (j : K →ₐ[k] k⸨X⸩) (x φ : K) (a : k) (hAlgebraMapIdentity_12 : j x = algebraMap k _ a + HahnSeries.single 1 1)
    (hφ : (j φ).order < 0) (Φ : k[X][X]) (h0 : optionEquivLeftEqAeval_2 x φ Φ = 0) (hT : optionEquivLeftEqAeval_2 x φ (derivative Φ) ≠ 0) :
    optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ) ≠ 0 ∧ j (-(optionEquivLeftEqAeval_2 x φ (derivative Φ)) / optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ)) * D (j φ) = 1 := by
  have hc := differentialEqAevalAeval D (j x) (j φ) Φ
  rw [← map_eval₂, ← map_eval₂, ← map_eval₂] at hc
  simp only [optionEquivLeftEqAeval_2] at h0 hT
  rw [h0, map_zero, map_zero, hAlgebraMapIdentity_12, map_add, D.map_algebraMap, zero_add, hD, laurentSeriesEqOne,
      mul_one] at hc
  have hAevalIdentity_23 : D (j φ) ≠ 0 := by rw [hD]; exact derivativeNeZero _ hφ
  have hjT : j (optionEquivLeftEqAeval_2 x φ (derivative Φ)) ≠ 0 := by
    intro e; exact hT ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  have hdx : optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ) ≠ 0 := by
    intro e
    simp only [optionEquivLeftEqAeval_2] at e
    rw [e, map_zero, zero_add] at hc
    exact mul_ne_zero hjT hAevalIdentity_23 hc.symm
  refine ⟨hdx, ?_⟩
  have hEvalEval_2 : j (optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ)) ≠ 0 := by
    intro e; exact hdx ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  rw [map_div₀, map_neg]
  simp only [optionEquivLeftEqAeval_2] at hEvalEval_2 hjT ⊢
  field_simp
  linear_combination hc

end Deriv
end charZeroRingHom_3

namespace charZeroRingHom_3
section Count
open scoped ENNReal

lemma countImpl {ι S : Type} (F : ι → ℝ≥0∞) (h : S → ℝ≥0∞) (pr : ι → S) (ρ : ι → ℂ) (q : S → ℂ[X]) (d
    : ℕ)
    (hq : ∀ s, q s ≠ 0 ∧ (q s).natDegree ≤ d) (oneLeExpExp : ∀ i, (q (pr i)).IsRoot (ρ i))
    (hinj : ∀ i i', pr i = pr i' → ρ i = ρ i' → i = i') (hF : ∀ i, F i ≤ h (pr i)) :
    ∑' i, F i ≤ d * ∑' s, h s := by
  classical
  let e : ι → Σ s : S, (q s).roots.toFinset := fun i =>
    ⟨pr i, ρ i, by rw [Multiset.mem_toFinset, mem_roots (hq _).1]; exact oneLeExpExp i⟩
  have he : Function.Injective e := by
    intro i i' hii'
    exact hinj i i' (congrArg Sigma.fst hii')
      (congrArg (fun p : Σ s : S, (q s).roots.toFinset => (p.2 : ℂ)) hii')
  calc ∑' i, F i ≤ ∑' i, h (pr i) := ENNReal.tsum_le_tsum hF
    _ = ∑' i, (fun p : Σ s : S, (q s).roots.toFinset => h p.1) (e i) := rfl
    _ ≤ ∑' p : Σ s : S, (q s).roots.toFinset, h p.1 :=
      ENNReal.tsum_comp_le_tsum_of_injective he (fun p => h p.1)
    _ = ∑' s, ∑' _ : (q s).roots.toFinset, h s := ENNReal.tsum_sigma' _
    _ ≤ ∑' s, (d : ℝ≥0∞) * h s := by
      refine ENNReal.tsum_le_tsum fun s => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      rw [Fintype.card_coe]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq s).2)
    _ = d * ∑' s, h s := ENNReal.tsum_mul_left

lemma valuationIdentity_69 (P w G A B : ℂ) (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖P / w * (-A / B)‖ₑ ^ (2 : ℝ) = ‖P‖ₑ ^ 2 / ‖G‖ₑ * ‖A / B‖ₑ ^ 2 := by
  rw [ENNReal.rpow_two, ← hw, enorm_pow, neg_div, mul_neg, enorm_neg, enorm_mul, div_eq_mul_inv P,
    enorm_mul, enorm_inv hw0, mul_pow, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv (‖P‖ₑ ^ 2)]

end Count
end charZeroRingHom_3

namespace charZeroRingHom_3
section Rep
variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma rep (x α : K) [FiniteDimensional k⟮x⟯ K] (hα : k⟮x⟯⟮α⟯ = ⊤) (g : K) :
    ∃ (Q : k[X][X]) (B : k[X]), aeval x B ≠ 0 ∧ g * aeval x B = optionEquivLeftEqAeval_2 x α Q := by
  have hint : IsIntegral k⟮x⟯ α := .of_finite _ _
  have hg : g ∈ Algebra.adjoin k⟮x⟯ {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (P.coeff i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (P.coeff i : K)).1 (P.coeff
        i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  set N := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range N, monomial i (r i * ∏ l ∈ (Finset.range N).erase i, s l),
    ∏ l ∈ Finset.range N, s l, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => hs l,
        ?_⟩
  have h1 : (aeval α P : K) = ∑ i ∈ Finset.range N, (P.coeff i : K) * α ^ i := by
    rw [aeval_eq_sum_range]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, N]
  simp only [AlgHom.toRingHom_eq_coe, optionEquivLeftEqAeval_2, eval₂_finsetSum, eval₂_monomial, RingHom.coe_coe,
    map_mul, map_prod, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hrs i, ← Finset.mul_prod_erase (Finset.range N) (fun l => aeval x (s l)) hi]
  field_simp [hs i]

end Rep
end charZeroRingHom_3

namespace charZeroRingHom_3
section ImpCongrRightData
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {σ : k →+* ℂ} {φ : K}

lemma Val.mprInProof {χ : regularOff j →+* ℂ} (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {ι : Type}
    (s : Finset ι) (f : ι → K) (w : ι → ℂ) (h : ∀ i ∈ s, Val j χ (f i) (w i)) :
    Val j χ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Val.aevalIff hχ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma rangeEqTop (hφ : ValuationSubringAlgebraMapCondition j φ) (hordImpl : (j φ).order < 0)
    (hfin : Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)) :
    ∃ (n : ℕ) (gen : Fin n → K), (∀ l, ValuationSubringAlgebraMapCondition j (gen l)) ∧
      ∀ f, ValuationSubringAlgebraMapCondition j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k {φ})
    (M := integralClosure (Algebra.adjoin k {φ}) K)
  refine ⟨n, fun l => (s l : K), fun l => evalEvalInProof_12 hφ (s l).2, fun f hf => ?_⟩
  have hm : (⟨f, isIntegralAdjoin_38 hordImpl hf⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
      Submodule.span (Algebra.adjoin k {φ}) (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  have hc' : ∀ l, ∃ P : k[X], ((c l : Algebra.adjoin k {φ}) : K) = aeval φ P := by
    intro l
    have : ((c l : Algebra.adjoin k {φ}) : K) ∈ (aeval (R := k) φ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (c l).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  choose P hP using hc'
  refine ⟨P, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hP l, Algebra.smul_def]
  rfl

lemma existsToAlgebraOut (hφ : ValuationSubringAlgebraMapCondition j φ) {n : ℕ} (gen : Fin n → K)
    (hgen : ∀ f, ValuationSubringAlgebraMapCondition j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l)
    (hPL : ∀ y, y ∈ regularOff j ↔ ∃ f, ValuationSubringAlgebraMapCondition j f ∧ j f = y)
    {χ₁ χ₂ : regularOff j →+* ℂ} (h₁ : χ₁.comp (algebraMap k (regularOff j)) = σ)
    (h₂ : χ₂.comp (algebraMap k (regularOff j)) = σ) (hT : χ₁ (eMembership_3 j φ hφ) = χ₂ (eMembership_3 j φ hφ))
    (v : Fin n → ℂ) (hv₁ : ∀ l, Val j χ₁ (gen l) (v l)) (hv₂ : ∀ l, Val j χ₂ (gen l) (v l)) : χ₁ =
        χ₂ := by
  ext ⟨y, hy⟩
  obtain ⟨f, hf, rfl⟩ := (hPL y).1 hy
  obtain ⟨P, hPf⟩ := hgen f hf
  have key : ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ →
      (∀ l, Val j χ (gen l) (v l)) →
      χ (eMembership_3 j f hf) = ∑ l, ((P l).map σ).eval (χ (eMembership_3 j φ hφ)) * v l := by
    intro χ hχ hvImpl
    have h := Val.mprInProof hχ Finset.univ (fun l => aeval φ (P l) * gen l) _
      (fun l _ => (Val.starRingEndEqPadicAlgCl hχ (Val.valEMembership hφ) (P l)).mul (hvImpl l))
    rw [← hPf] at h
    exact (Val.valEMembership hf).isomorphicImpl h
  show χ₁ (eMembership_3 j f hf) = χ₂ (eMembership_3 j f hf)
  rw [key χ₁ h₁ hv₁, key χ₂ h₂ hv₂, hT]

end ImpCongrRightData
end charZeroRingHom_3

namespace charZeroRingHom_3
section Point
open scoped ENNReal
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {σ : k →+* ℂ}

lemma polynomialIdentity_18 (z r : ℂ) (P : ℂ[X][X]) : P.evalEval z r = (P.map (evalRingHom z)).eval
    r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval]

variable (j σ) in
def ValuationCondition (φ : K) (hφ : ValuationSubringAlgebraMapCondition j φ) (T : ℂ) (g : K) : Prop :=
  ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ → χ (eMembership_3 j φ hφ) = T → ∃ w,
      Val j χ g w

lemma evalLeRoots (x y φ c f α : K) (hφ : ValuationSubringAlgebraMapCondition j φ) (hc : ValuationSubringAlgebraMapCondition j c) (hcf : ValuationSubringAlgebraMapCondition j (c * f))
    (G p : k[X]) (Φ genInProof_30 : k[X][X]) (i0 D0Impl : ℕ) {n : ℕ} (gen : Fin n → K) (finiteIndexInProof_54 : Fin n → k[X][X])
    (KerIsOfFinAddOrderRangeKerData : Fin n → k[X]) (hPowEqAeval : y ^ 2 = aeval x G) (hy0 : y ≠ 0) (hT0Impl : optionEquivLeftEqAeval_2 x φ (derivative Φ) ≠ 0)
    (evalEvalInProof_16 : optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ) ≠ 0) (hc0 : c ≠ 0)
    (hf : f = aeval x p / y * (-(optionEquivLeftEqAeval_2 x φ (derivative Φ)) / optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ)))
    (hΦ : optionEquivLeftEqAeval_2 x φ Φ = 0) (hValueEqZero_29 : optionEquivLeftEqAeval_2 x α genInProof_30 = 0) (hNatDegreeLeN_2 : genInProof_30.natDegree ≤ D0Impl)
    (hi0Impl : aeval x (genInProof_30.coeff i0) ≠ 0) (hB0 : ∀ l, aeval x (KerIsOfFinAddOrderRangeKerData l) ≠ 0)
    (hrep : ∀ l, gen l * aeval x (KerIsOfFinAddOrderRangeKerData l) = optionEquivLeftEqAeval_2 x α (finiteIndexInProof_54 l))
    (hgen : ∀ f, ValuationSubringAlgebraMapCondition j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l) (evalEvalInProof_15 : ∀ l, ValuationSubringAlgebraMapCondition
        j (gen l))
    (hPL : ∀ y, y ∈ regularOff j ↔ ∃ f, ValuationSubringAlgebraMapCondition j f ∧ j f = y) (T : ℂ)
    (mvPolynomialInProof_10 : ValuationCondition j σ φ hφ T x) (gy : ValuationCondition j σ φ hφ T y) (valuationCondition_101 : ValuationCondition j σ φ hφ T y⁻¹)
    (dualNumberModel : ValuationCondition j σ φ hφ T (optionEquivLeftEqAeval_2 x φ (derivative Φ))⁻¹) (belowIdentity : ValuationCondition j σ φ hφ T (optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ))⁻¹)
    (gc : ValuationCondition j σ φ hφ T c⁻¹) (valuationCondition_96 : ValuationCondition j σ φ hφ T α) (algebraMapIffMul : ValuationCondition j σ φ hφ T (aeval x (genInProof_30.coeff
        i0))⁻¹)
    (gBImpl : ∀ l, ValuationCondition j σ φ hφ T (aeval x (KerIsOfFinAddOrderRangeKerData l))⁻¹) :
    ∑' χ : {χ : regularOff j →+* ℂ // χ.comp (algebraMap k (regularOff j)) = σ ∧ χ (eMembership_3 j φ hφ) =
        T},
      ‖χ.1 (eMembership_3 j (c * f) hcf) / χ.1 (eMembership_3 j c hc)‖ₑ ^ (2 : ℝ) ≤
    D0Impl * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
        (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((derivationRatFunc_2 Φ).map (mapRingHom
            σ)).evalEval z T ≠ 0},
      ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
        ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
          ((derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
  classical
  let ι := {χ : regularOff j →+* ℂ // χ.comp (algebraMap k (regularOff j)) = σ ∧ χ (eMembership_3 j φ hφ) = T}
  choose valuationSubringValuation hz using fun χ : ι => mvPolynomialInProof_10 χ.1 χ.2.1 χ.2.2
  choose wyImpl hwy using fun χ : ι => gy χ.1 χ.2.1 χ.2.2
  choose evalEvalInProof_19 evalEvalInProof_20 using fun χ : ι => valuationCondition_101 χ.1 χ.2.1 χ.2.2
  choose hTMembership_2 hwTImpl using fun χ : ι => dualNumberModel χ.1 χ.2.1 χ.2.2
  choose belowIdentity_3 belowIdentity_2 using fun χ : ι => belowIdentity χ.1 χ.2.1 χ.2.2
  choose analyticAtEqDet hwc using fun χ : ι => gc χ.1 χ.2.1 χ.2.2
  choose rα hEvalEqZero_3 using fun χ : ι => valuationCondition_96 χ.1 χ.2.1 χ.2.2
  choose mvPolynomialEqEval_3 hwq using fun χ : ι => algebraMapIffMul χ.1 χ.2.1 χ.2.2
  choose hToOverEqSpecIdentity_2 hwB using fun (χ : ι) l => gBImpl l χ.1 χ.2.1 χ.2.2
  have hSubmoduleIdentity_7 : ∀ χ : ι, Val j χ.1 φ T := fun χ => by
    have := Val.valEMembership (χ := χ.1) hφ; rwa [χ.2.2] at this
  have hHahnSeriesIdentity_6 : ∀ χ : ι, (Φ.map (mapRingHom σ)).evalEval (valuationSubringValuation χ) T = 0 := fun χ => by
    have h := Val.valEval χ.2.1 (hz χ) (hSubmoduleIdentity_7 χ) Φ
    rw [show Φ.eval₂ (aeval x).toRingHom φ = 0 from hΦ] at h
    exact h.isomorphicImpl (Val.aevalIff χ.2.1)
  have submoduleMatrix_216 : ∀ χ : ι, (derivative (Φ.map (mapRingHom σ))).evalEval (valuationSubringValuation χ) T ≠ 0 := fun χ => by
    rw [derivative_map]
    exact Val.wNeZero_2 χ.2.1 hT0Impl (Val.valEval χ.2.1 (hz χ) (hSubmoduleIdentity_7 χ) _) (hwTImpl χ)
  have hEvalEqPolynomial : ∀ χ : ι, ((derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval (valuationSubringValuation χ) T ≠ 0 := fun χ =>
    Val.wNeZero_2 χ.2.1 evalEvalInProof_16 (Val.valEval χ.2.1 (hz χ) (hSubmoduleIdentity_7 χ) _) (belowIdentity_2 χ)
  have hw0 : ∀ χ : ι, wyImpl χ ≠ 0 := fun χ => Val.wNeZero_2 χ.2.1 hy0 (hwy χ) (evalEvalInProof_20 χ)
  have hwG : ∀ χ : ι, wyImpl χ ^ 2 = (G.map σ).eval (valuationSubringValuation χ) := fun χ => by
    have h := (hwy χ).pow χ.2.1 2
    rw [hPowEqAeval] at h
    exact h.isomorphicImpl (Val.starRingEndEqPadicAlgCl χ.2.1 (hz χ) G)
  have hvf : ∀ χ : ι, Val j χ.1 f ((p.map σ).eval (valuationSubringValuation χ) / wyImpl χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (valuationSubringValuation χ) T) /
        ((derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval (valuationSubringValuation χ) T)) := fun χ => by
    have h1 := Val.valEval χ.2.1 (hz χ) (hSubmoduleIdentity_7 χ) (derivative Φ)
    have h2 := Val.valEval χ.2.1 (hz χ) (hSubmoduleIdentity_7 χ) (derivationRatFunc_2 Φ)
    have h3 := (Val.starRingEndEqPadicAlgCl χ.2.1 (hz χ) p).mul ((hwy χ).fderivIdentity hy0 (hw0 χ))
    have h4 := (h1.existsCharZeroIsAlgClosed χ.2.1).mul (h2.fderivIdentity evalEvalInProof_16 (hEvalEqPolynomial χ))
    rw [hf, derivative_map, div_eq_mul_inv, div_eq_mul_inv _ (optionEquivLeftEqAeval_2 x φ (derivationRatFunc_2 Φ)), div_eq_mul_inv,
      div_eq_mul_inv (-_)]
    exact h3.mul h4
  have infinitePlaceInProof_41 : ∀ χ : ι, χ.1 (eMembership_3 j (c * f) hcf) / χ.1 (eMembership_3 j c hc) = (p.map σ).eval (valuationSubringValuation χ) / wyImpl χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (valuationSubringValuation χ) T) /
        ((derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval (valuationSubringValuation χ) T) := fun χ => by
    have hc1 := Val.wNeZero_2 χ.2.1 hc0 (Val.valEMembership hc) (hwc χ)
    have e := (Val.valEMembership (χ := χ.1) hcf).isomorphicImpl ((Val.valEMembership hc).mul (hvf χ))
    rw [e]; field_simp
  let S := {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
    (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval z
        T ≠ 0}
  let MatrixRootCondition : ℂ → ℂ[X] := fun z => (genInProof_30.map (mapRingHom σ)).map (evalRingHom z)
  have hPz : ∀ χ : ι, MatrixRootCondition (valuationSubringValuation χ) ≠ 0 := fun χ => by
    intro h0
    have h := congrArg (fun P : ℂ[X] => P.coeff i0) h0
    simp only [MatrixRootCondition, coeff_map, coeff_zero, coe_evalRingHom, coe_mapRingHom] at h
    exact Val.wNeZero_2 χ.2.1 hi0Impl (Val.starRingEndEqPadicAlgCl χ.2.1 (hz χ) _) (hwq χ) h
  refine countImpl (ι := ι) (S := S) _ _ (fun χ => ⟨valuationSubringValuation χ, hHahnSeriesIdentity_6 χ, submoduleMatrix_216 χ, hEvalEqPolynomial χ⟩) rα
    (fun z => if MatrixRootCondition z.1 ≠ 0 then MatrixRootCondition z.1 else 1) D0Impl (fun z => ?_) (fun χ => ?_) (fun χ χ' h1 h2 =>
        ?_)
    (fun χ => ?_)
  · split_ifs with h
    · exact ⟨h, (natDegree_map_le).trans ((natDegree_map_le).trans hNatDegreeLeN_2)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · simp only [if_pos (hPz χ)]
    have h := Val.valEval χ.2.1 (hz χ) (hEvalEqZero_3 χ) genInProof_30
    rw [show genInProof_30.eval₂ (aeval x).toRingHom α = 0 from hValueEqZero_29] at h
    have := h.isomorphicImpl (Val.aevalIff χ.2.1)
    show ((genInProof_30.map (mapRingHom σ)).map (evalRingHom (valuationSubringValuation χ))).eval (rα χ) = 0
    rw [← polynomialIdentity_18]
    exact this
  · have hz' : valuationSubringValuation χ = valuationSubringValuation χ' := congrArg Subtype.val h1
    have hvImpl : ∀ (ξ : ι), valuationSubringValuation ξ = valuationSubringValuation χ → rα ξ = rα χ → ∀ l, Val j ξ.1 (gen l)
        (((finiteIndexInProof_54 l).map (mapRingHom σ)).evalEval (valuationSubringValuation χ) (rα χ) / ((KerIsOfFinAddOrderRangeKerData l).map σ).eval (valuationSubringValuation χ)) := by
      intro ξ e1 e2 l
      have hb := Val.wNeZero_2 ξ.2.1 (hB0 l) (Val.starRingEndEqPadicAlgCl ξ.2.1 (hz ξ) (KerIsOfFinAddOrderRangeKerData l)) (hwB ξ l)
      have h := (Val.valEMembership (χ := ξ.1) (evalEvalInProof_15 l)).mul (Val.starRingEndEqPadicAlgCl ξ.2.1 (hz ξ) (KerIsOfFinAddOrderRangeKerData l))
      rw [hrep l] at h
      have e := h.isomorphicImpl (Val.valEval ξ.2.1 (hz ξ) (hEvalEqZero_3 ξ) (finiteIndexInProof_54 l))
      rw [← e1, ← e2, ← e]
      field_simp
      exact Val.valEMembership (evalEvalInProof_15 l)
    exact Subtype.ext (existsToAlgebraOut hφ gen hgen hPL χ.2.1 χ'.2.1 (χ.2.2.trans χ'.2.2.symm) _
      (hvImpl χ rfl rfl) (hvImpl χ' hz'.symm h2.symm))
  · rw [infinitePlaceInProof_41 χ, valuationIdentity_69 _ _ _ _ _ (hwG χ) (hw0 χ)]

end Point
end charZeroRingHom_3

theorem charZeroRingHom_3 : ArithmeticCondition_492 := by
  intro orderTopInProof caImpl k K _ _ _ g G p x y a b j σ hgen hat hy hENNRealGt
  have : CharZero k := RingHom.charZero σ
  have hAlgebraMapIdentity_12 := hat.1
  have hInjectiveEqToRingHom : Function.Injective j := (j : K →+* k⸨X⸩).injective
  have hAlgebraMapEqBy_24 : x ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    have h1 := congrArg (fun s : k⸨X⸩ => s.coeff 1) hAlgebraMapIdentity_12
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h1
  obtain ⟨hEvalEval_9, hSingle_5, -⟩ := hgen.2 x hAlgebraMapEqBy_24
  have := hSingle_5
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, hAlgebraMapIdentity_12, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  by_cases hη : aeval x p / y = 0
  · refine ⟨0, 0, 1, one_ne_zero, by simp [hη], ?_⟩
    simp
  have hy0 : y ≠ 0 := fun h => hη (by simp [h])
  obtain ⟨φ, hφ, hordImpl⟩ := orderTopInProof.dimensionInProof_3 k K g j hgen ht
  obtain ⟨D, hD⟩ := orderTopInProof.leibniz k
  obtain ⟨Φ, -, hNatDegreeLeG, hΦ, hGetIdentity⟩ := charZeroRingHom_3.qNeNatDegree_4 x φ hEvalEval_9
  obtain ⟨polynomialAeval_27, hform⟩ := charZeroRingHom_3.derivativeDistinct_3 D hD j x φ a hAlgebraMapIdentity_12 hordImpl Φ hΦ hGetIdentity
  obtain ⟨-, -, hMatrixBound⟩ := orderTopInProof.cardLeDistBound k K g j hgen ht
  have hMatrixBound_10 : ∀ f : K, ∃ c, c ≠ 0 ∧ ValuationSubringAlgebraMapCondition j c ∧ ValuationSubringAlgebraMapCondition j (c * f) := fun f => by
    obtain ⟨c, h1, h2, h3⟩ := hMatrixBound f; exact ⟨c, h1, h2, h3⟩
  set f := aeval x p / y * (-(charZeroRingHom_3.optionEquivLeftEqAeval_2 x φ (derivative Φ)) /
    charZeroRingHom_3.optionEquivLeftEqAeval_2 x φ (charZeroRingHom_3.derivationRatFunc_2 Φ)) with hf
  obtain ⟨c, hc0, hc, hcf⟩ := hMatrixBound_10 f
  have hAlgebraMapEqBy_22 : φ ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hordImpl
    exact lt_irrefl 0 hordImpl
  obtain ⟨hHBmemField, hSupportEqBy_11, -⟩ := hgen.2 φ hAlgebraMapEqBy_22
  obtain ⟨hOrderTopClosure, -, hclImpl, -, -⟩ := orderTopInProof.closure k K φ hHBmemField hSupportEqBy_11
  have hdivImpl : ∀ c' : K, c' ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c'', ValuationSubringAlgebraMapCondition j c'' ∧ c' * c'' = aeval φ P :=
    fun c' h => charZeroRingHom_3.pNeAeval_2 hφ hclImpl h
  obtain ⟨n, gen, evalEvalInProof_15, hgen'⟩ := charZeroRingHom_3.rangeEqTop hφ hordImpl hOrderTopClosure
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k⟮x⟯ K
  choose finiteIndexInProof_54 KerIsOfFinAddOrderRangeKerData hB0 hrep using fun l => charZeroRingHom_3.rep x α hα (gen l)
  obtain ⟨genInProof_30, hEvalEval_11, hEvalEval_12, hValueEqZero_29⟩ := charZeroRingHom_3.pNePolynomial (k := k) x α
  obtain ⟨i0, hi0Impl⟩ : ∃ i, genInProof_30.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact hEvalEval_11 (Polynomial.ext fun i => by simp [h i])
  have hMvPolynomialIdentity_9 : aeval x (genInProof_30.coeff i0) ≠ 0 := fun h =>
    hi0Impl ((transcendental_iff_injective.1 hEvalEval_9) (h.trans (map_zero (aeval x)).symm))
  have hPL := (orderTopInProof.haveIPrime k K g j hgen ht).1
  choose E hE using fun g' : K => charZeroRingHom_3.existsSubalgebraAlgebraMap (σ := σ) hφ hMatrixBound_10 hdivImpl g'
  have good : ∀ g' T, T ∉ E g' → charZeroRingHom_3.ValuationCondition j σ φ hφ T g' :=
    fun g' T hT χ hχ hNormIdentity_6 => hE g' χ hχ (hNormIdentity_6 ▸ hT)
  classical
  let setInProof_16 : Finset ℂ := E x ∪ E y ∪ E y⁻¹ ∪ E (charZeroRingHom_3.optionEquivLeftEqAeval_2 x φ (derivative Φ))⁻¹ ∪
    E (charZeroRingHom_3.optionEquivLeftEqAeval_2 x φ (charZeroRingHom_3.derivationRatFunc_2 Φ))⁻¹ ∪ E c⁻¹ ∪ E α ∪ E (aeval x (genInProof_30.coeff i0))⁻¹ ∪
    Finset.univ.biUnion (fun l => E (aeval x (KerIsOfFinAddOrderRangeKerData l))⁻¹)
  refine ⟨charZeroRingHom_3.eMembership_3 j φ hφ, charZeroRingHom_3.eMembership_3 j (c * f) hcf, charZeroRingHom_3.eMembership_3 j c hc, ?_,
      ?_, ?_⟩
  · intro h; apply hc0; apply hInjectiveEqToRingHom; rw [map_zero]; exact congrArg Subtype.val h
  · show j c * j (aeval x p / y) = j (c * f) * LaurentSeries.derivative k (j φ) ^ 1
    rw [pow_one, ← hD, map_mul, hf, map_mul, mul_assoc, mul_assoc, hform, mul_one]
  · simp only [Nat.cast_one, div_one]
    set d := finrank k⟮x⟯ K
    have hΨ : ∀ i, ((charZeroRingHom_3.derivationRatFunc_2 Φ).map (mapRingHom σ)).coeff i =
        derivative ((Φ.map (mapRingHom σ)).coeff i) := fun i => by
      simp [coeff_map, charZeroRingHom_3.coeffEqDerivative_11, derivative_map]
    have hmeas : Measurable fun z : ℂ => ‖(p.map σ).eval z‖ₑ ^ 2 / ‖(G.map σ).eval z‖ₑ := by
        fun_prop
    have hCA := caImpl (Φ.map (mapRingHom σ)) ((charZeroRingHom_3.derivationRatFunc_2 Φ).map (mapRingHom σ)) _ hΨ hmeas
    have mvPolynomialInProof_1019 : MeasureTheory.volume (setInProof_16 : Set ℂ) = 0 := setInProof_16.finite_toSet.measure_zero _
    calc _ ≤ ∫⁻ T, (d : ℝ≥0∞) * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((charZeroRingHom_3.derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((charZeroRingHom_3.derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 mvPolynomialInProof_1019] with T hT
          simp only [setInProof_16, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
            Finset.coe_univ, Set.mem_univ, Finset.mem_coe, not_or, not_exists] at hT
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6Impl⟩, h7⟩, h8Impl⟩, h9Impl⟩ := hT
          exact charZeroRingHom_3.evalLeRoots x y φ c f α hφ hc hcf G p Φ genInProof_30 i0 d gen finiteIndexInProof_54 KerIsOfFinAddOrderRangeKerData hy hy0 hGetIdentity
              polynomialAeval_27 hc0
            hf hΦ hValueEqZero_29 hEvalEval_12 hMvPolynomialIdentity_9 hB0 hrep hgen' evalEvalInProof_15 hPL T (good _ _ h1) (good _ _ h2) (good _ _ h3)
            (good _ _ h4) (good _ _ h5) (good _ _ h6Impl) (good _ _ h7) (good _ _ h8Impl)
            (fun l => good _ _ (h9Impl l trivial))
      _ = d * ∫⁻ T, ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((charZeroRingHom_3.derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((charZeroRingHom_3.derivationRatFunc_2 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 :=
          MeasureTheory.lintegral_const_mul' _ _ (by simp)
      _ ≤ d * ((Φ.map (mapRingHom σ)).natDegree * eNNRealLeMetric (p.map σ) (G.map σ)) := by
          gcongr; exact hCA
      _ ≤ d * (d * eNNRealLeMetric (p.map σ) (G.map σ)) := by
          gcongr; exact_mod_cast (natDegree_map_le).trans hNatDegreeLeG
      _ = (d : ℝ≥0∞) ^ 2 * eNNRealLeMetric (p.map σ) (G.map σ) := by ring
      _ ≤ 1 := hENNRealGt

end Arithmetic.MilnorWood.SharpnessExamples
