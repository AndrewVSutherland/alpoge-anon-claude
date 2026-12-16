import P.TranscendenceValuations.CurveOrbitPoints.FractionRingTranscendentalAlgebraMapIff
import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev subfieldInProof (K : Type) [Field K] : Type := AlgebraicClosure K
def up {ι : Type} (x : ι → K) : ι → subfieldInProof K := fun i => algebraMap K _ (x i)
def subgroupInProof (P : Pt (subfieldInProof K) 2) (σ : subfieldInProof K ≃ₐ[K] subfieldInProof K) (τ : P.Φ →+* P.Φ) : Prop :=
  (∀ a, τ (algebraMap (subfieldInProof K) P.Φ a) = algebraMap (subfieldInProof K) P.Φ (σ a)) ∧ ∀ j, τ (P.y j) = P.y j
def logDet (P : Pt (subfieldInProof K) 2) : Prop := ∀ σ, ∃ τ, subgroupInProof P σ τ
def submoduleMatrix_2 (P : Pt (subfieldInProof K) 2) (v : PlaceImpl (subfieldInProof K) P.Φ) : Prop := ∀ σ τ, subgroupInProof P σ τ → ∀ u, v.valuationIdentity (τ u) = v.valuationIdentity u
def LstSubgroupCondition (P : Pt (subfieldInProof K) 2) (O : PlaceImpl (subfieldInProof K) P.Φ) (x : P.Φ) : Prop := Lst O x ∧ ∀ σ τ, subgroupInProof P σ τ → τ x = x
def Val (P : Pt (subfieldInProof K) 2) (x : P.Φ) (v : PlaceImpl (subfieldInProof K) P.Φ) (c : K) : Prop :=
  v.WithTopCondition (x - algebraMap (subfieldInProof K) P.Φ (algebraMap K _ c)) 1
variable {P P' : Pt (subfieldInProof K) 2} {σ : subfieldInProof K ≃ₐ[K] subfieldInProof K} {τ : P.Φ →+* P.Φ} {v O : PlaceImpl (subfieldInProof K) P.Φ} {x : P.Φ}

section
omit [CharZero K]
theorem uMemS (S : Subfield P.Φ) (h1 : ∀ a, algebraMap (subfieldInProof K) P.Φ a ∈ S) (h2 : ∀ j, P.y j ∈ S) (u : P.Φ) : u ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField h1)).2 (Set.range_subset_iff.2 h2) (P.gen.ge trivial)
theorem subgroupInProof.surjectiveMvPolynomial (h : subgroupInProof P σ τ) : Function.Surjective τ :=
  uMemS τ.fieldRange (fun a => ⟨_, (h.1 _).trans (congrArg _ (σ.apply_symm_apply a))⟩) fun j => ⟨_, h.2 j⟩
def subgroupInProof.natDegreeNeEval_2 (h : subgroupInProof P σ τ) (v : PlaceImpl (subfieldInProof K) P.Φ) : PlaceImpl (subfieldInProof K) P.Φ :=
  ⟨v.val.comap τ, v.surj.comp h.surjectiveMvPolynomial, fun c hc => (congrArg v.val (h.1 c)).trans (v.const _ ((map_ne_zero σ).2 hc))⟩
theorem submoduleMatrix_2.oneLeFinrank (h : submoduleMatrix_2 P v) (t : subgroupInProof P σ τ) (u : P.Φ) (n : ℤ) : v.WithTopCondition (τ u) n ↔ v.WithTopCondition u n := by
  rw [v.valuationIdentityIff_4, v.valuationIdentityIff_4, h σ τ t, map_eq_zero]
theorem subgroupInProof.aeval (h : subgroupInProof P σ τ) (F : MvPolynomial (Fin 3) K) :
    τ (aeval P.y (map (algebraMap K (subfieldInProof K)) F)) = aeval P.y (map (algebraMap K (subfieldInProof K)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, h.1, σ.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h.2]
theorem submoduleMatrix_37 {p : Fin 3 → K} (h : v.AlgebraMapCondition_3 P.y (up p)) (u : ∀ w : PlaceImpl (subfieldInProof K) P.Φ, w.AlgebraMapCondition_3 P.y (up p) → w = v) :
    submoduleMatrix_2 P v := fun σ τ t a => by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := t.surjectiveMvPolynomial c
  refine congrArg (PlaceImpl.valuationIdentity · a) (u (t.natDegreeNeEval_2 v) ⟨h0, c, fun i => ?_⟩)
  change v.WithTopCondition (τ _) 1
  rw [map_sub, map_mul, t.1, t.2, up, σ.commutes]
  exact hc i
theorem isLocalRingIffValuation_2 {c c' : subfieldInProof K} (h : v.WithTopCondition (x - algebraMap _ P.Φ c) 1) (h' : v.WithTopCondition (x - algebraMap _ P.Φ c') 1) : c = c' := by
  have h1 := h'.intermediateFieldGt h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.algebraMapIff_6, sub_eq_zero] at h1
end

theorem logDet_4 {ι : Type} (t : Finset ι) (p : ι → Fin 3 → K) (ht : P.e * P.e < t.card)
    (hx : ∀ i j, ∀ c : subfieldInProof K, up (p i) = c • up (p j) → i = j)
    (h : ∀ j ∈ t, ∃ v : PlaceImpl (subfieldInProof K) P.Φ, v.AlgebraMapCondition_3 P.y (up (p j))) : logDet P := fun σ => by
  obtain ⟨τ, a, b⟩ := hom P ((algebraMap _ P.Φ).comp (σ : subfieldInProof K →+* subfieldInProof K)) P.y (by
    rw [← eval₂_map]
    refine aevalEqZero_43 P (P.idealMembershipPrime.2.map _) t _ ht hx fun j hj => ⟨?_, h j hj⟩
    obtain ⟨v, hvImpl⟩ := h j hj
    have h1 := (hvImpl.aevalIff_9 P.idealMembershipPrime.2).1 ((PlaceImpl.aevalIff_9 P.idealMembershipPrime.2).2 (by
      rw [(P.mvPolynomialIffPowerSeries P.idealMembershipPrime.2).2 dvd_rfl]; exact v.genInProof_2 _))
    have h2 := MvPolynomial.map_eval (σ : subfieldInProof K →+* subfieldInProof K) (up (p j)) P.H
    rw [h1, map_zero, show (σ : subfieldInProof K →+* subfieldInProof K) ∘ up (p j) = up (p j) from funext fun i => σ.commutes _] at h2
    exact h2.symm) fun c x => yNotMemAlgebraMap P c fun j => σ (x j)
  exact ⟨τ, a, fun j => by rw [b, P.one, inv_one, one_mul]⟩

theorem existsCommuteStab (hO : submoduleMatrix_2 P O) (h : Lst O x) {m : ℕ} (hm : -(m : ℤ) ≤ O.valuationIdentity x) (S : Finset (PlaceImpl (subfieldInProof K) P.Φ))
    (hS : O ∉ S) (hn : m * 1 < S.card) (hF : ∀ v ∈ S, submoduleMatrix_2 P v) : ∃ x', LstSubgroupCondition P O x' ∧ -(m : ℤ) ≤ O.valuationIdentity x' := by
  obtain ⟨V, h1, h2⟩ := h.lNeCard hm S hS hn
  obtain ⟨c₀, a₀, c₁, a₁, ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨v₀, b₀, e₀⟩ := h2 c₀ a₀
  obtain ⟨v₁, b₁, e₁⟩ := h2 c₁ a₁
  have d := sub_ne_zero.2 ne.symm
  obtain ⟨h3, h4⟩ := h.existsDifferentiableOnMetric (inv_ne_zero d) (-((c₁ - c₀)⁻¹ * c₀))
  have ev : ∀ {v : PlaceImpl (subfieldInProof K) P.Φ} {x : P.Φ} {c : subfieldInProof K} (α β : subfieldInProof K), v.WithTopCondition (x - algebraMap _ P.Φ c) 1 →
      v.WithTopCondition (α • x + algebraMap _ P.Φ β - algebraMap _ P.Φ (α * c + β)) 1 := fun α β e => by
    convert e.smul α using 1
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have f₀ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₀
  have f₁ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₁
  rw [add_neg_cancel] at f₀
  rw [← sub_eq_add_neg (_ * c₁), ← mul_sub, inv_mul_cancel₀ d] at f₁
  refine ⟨_, ⟨h3, fun σ τ t => ?_⟩, h4.symm ▸ hm⟩
  generalize (c₁ - c₀)⁻¹ • x + algebraMap _ P.Φ (-((c₁ - c₀)⁻¹ * c₀)) = y at h3 f₀ f₁
  obtain ⟨α, β, e⟩ := h3.natDegreeNeEval (a := τ y) (fun v hvImpl => h3.reg (t.natDegreeNeEval_2 v) fun e => hvImpl (PlaceImpl.sIdentity_3 fun u hu => by
    obtain ⟨u, rfl⟩ := t.surjectiveMvPolynomial u
    rw [hO.oneLeFinrank t, ← e]
    exact hu)) (hO σ τ t y).ge
  have g₀ := ((hF _ b₀).oneLeFinrank t _ _).2 f₀
  have g₁ := ((hF _ b₁).oneLeFinrank t _ _).2 f₁
  rw [map_sub, t.1, e] at g₀ g₁
  have k₀ := isLocalRingIffValuation_2 g₀ (ev α β f₀)
  have k₁ := isLocalRingIffValuation_2 g₁ (ev α β f₁)
  rw [map_zero, mul_zero, zero_add] at k₀
  rw [map_one, mul_one, ← k₀, add_zero] at k₁
  rw [e, ← k₀, ← k₁, one_smul, map_zero, add_zero]

theorem LstSubgroupCondition.val (h : LstSubgroupCondition P O x) (d : logDet P) (hvImpl : submoduleMatrix_2 P v) {c : subfieldInProof K} (e : v.WithTopCondition (x - algebraMap _ P.Φ c) 1) :
    ∃ a, algebraMap K _ a = c := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ => by
  obtain ⟨τ, t⟩ := d σ
  have h1 := (hvImpl.oneLeFinrank t _ _).2 e
  rw [map_sub, t.1, h.2 σ τ t] at h1
  exact isLocalRingIffValuation_2 h1 e

variable {f : FunctionFieldHeights.EncPrimrecCondition (subfieldInProof K) 2} (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (subfieldInProof K)) F) (o : Over f P' P)
include hf
omit [CharZero K] in
theorem specIdentity_2 {τ' : P'.Φ →+* P'.Φ} (t' : subgroupInProof P' σ τ') (t : subgroupInProof P σ τ) (u : P.Φ) : τ' (o.φ u) = o.φ (τ u) := by
  have h1 : ∀ i, τ' (f.eNNRealIdentity P'.y i) = f.eNNRealIdentity P'.y i := fun i => by
    obtain ⟨F, e⟩ := hf i
    rw [FunctionFieldHeights.EncPrimrecCondition.eNNRealIdentity, e]
    exact t'.aeval F
  have h2 := eq_inv_of_mul_eq_one_left ((o.eq P.b).symm.trans (by rw [P.one, map_one]))
  refine uMemS (RingHom.eqLocusField (τ'.comp o.φ) ((o.φ : P.Φ →+* P'.Φ).comp τ)) (fun a => ?_) (fun j => ?_) u
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.1, o.φ.commutes, o.φ.commutes, t'.1]
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.2, o.eq, h2, map_mul, map_inv₀, h1, h1]
theorem submoduleMatrix_2.finrankBound (d : logDet P') {w : PlaceImpl (subfieldInProof K) P'.Φ} (h : submoduleMatrix_2 P' w) : submoduleMatrix_2 P (finrankBound o.φ w) := fun σ τ t u => by
  obtain ⟨τ', t'⟩ := d σ
  have h1 := h σ τ' t' (o.φ u)
  rw [specIdentity_2 hf o t' t, valuationIdentityEqComapDistinct, valuationIdentityEqComapDistinct] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (comapDistinctPos _ _).ne') h1

theorem maxLeRange (d' : logDet P') (d : logDet P) {O : PlaceImpl (subfieldInProof K) P'.Φ} {x : P'.Φ} {z : P.Φ} (h : LstSubgroupCondition P' O x)
    (h' : LstSubgroupCondition P (finrankBound o.φ O) z) (le : (finrankBound o.φ O).valuationIdentity z ≤ O.valuationIdentity x) : ∃ (m : ℕ) (ψ : EncPrimrecCondition K 1 m), 0 < m ∧ m ≤ finrankLeMinpoly o.φ ∧
      (m = 1 → finrankLeMinpoly o.φ = 1) ∧ aeval ![x, 1] (map (algebraMap K (subfieldInProof K)) (ψ.F 0)) =
        aeval ![x, 1] (map (algebraMap K (subfieldInProof K)) (ψ.F 1)) * o.φ z ∧ ∀ w (c c' : K), Val P' x w c → Val P z (finrankBound o.φ w) c' →
        ∃ a : K, a ≠ 0 ∧ a • ψ.arithmeticActionImpl ![c, 1] = ![c', 1] := by
  obtain ⟨m, α, β, m0, m1, prodEqMul, rel, aevalEqZero, isRelPrimeBind⟩ := (polynomialIdentity_2 o.φ h.1 h'.1).2 le
  have fx : ∀ σ : subfieldInProof K ≃ₐ[K] subfieldInProof K, ∀ i < m, σ (α i) - α i = 0 ∧ σ (β i) - β i = 0 := fun σ => by
    obtain ⟨τ', t'⟩ := d' σ
    obtain ⟨τ, t⟩ := d σ
    have h1 := congrArg τ' rel
    simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, t'.1, h.2 σ τ' t', specIdentity_2 hf o t' t,
      h'.2 σ τ t] at h1 rel
    refine aevalEqZero _ _ (Eq.trans ?_ (sub_eq_zero.2 (h1.trans rel.symm)))
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, map_sub]; ring
  choose! a ha using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).1
  choose! b hb using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (β i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).2
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → K) → ModelEmbZetaZetaData K 1, ∀ a, G a = ∑ i ∈ Finset.range m, C (a i) * (X 0 ^ i * X 1 ^ (m - i)) :=
    ⟨_, fun _ => rfl⟩
  have g1 : ∀ a, (G a).IsHomogeneous m := fun a => by
    rw [hG]
    refine IsHomogeneous.sum _ _ _ fun i hi => IsHomogeneous.C_mul ?_ _
    simpa only [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] using
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 (m - i))
  have g2 : ∀ {a : ℕ → K} {α : ℕ → subfieldInProof K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) → ∀ c : subfieldInProof K,
      aeval ![c, 1] (G a) = ∑ i ∈ Finset.range m, α i * c ^ i := fun e c => by
    rw [hG, map_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
  have continuousLinearMapInProof : (-(X 0 ^ m + G b)).IsHomogeneous m := ((isHomogeneous_X_pow 0 m).add (g1 b)).neg
  have subgroupInProof_2 : ∀ c : subfieldInProof K, aeval ![c, 1] (-(X 0 ^ m + G b)) = -(c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i) := fun c => by
    rw [map_neg, map_add, g2 hb]; simp
  refine ⟨m, ⟨![-(X 0 ^ m + G b), G a], Fin.forall_fin_two.2 ⟨continuousLinearMapInProof, g1 a⟩, fun y hy => ?_⟩, m0, m1, prodEqMul, ?_,
    fun w c c' e e' => ?_⟩
  · have y0Impl : aeval y (-(X 0 ^ m + G b)) = 0 := hy 0
    have y1Impl : aeval y (G a) = 0 := hy 1
    have y2 : y 1 = 0 := by_contra fun n => by
      have e : (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] := funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩)
      refine isRelPrimeBind ((y 1)⁻¹ * y 0) (neg_eq_zero.1 ?_) ?_
      · rw [← subgroupInProof_2, ← e, mvPolynomialIdentity_14 continuousLinearMapInProof, y0Impl, mul_zero]
      · rw [← g2 ha, ← e, mvPolynomialIdentity_14 (g1 a), y1Impl, mul_zero]
    rw [hG, map_neg, map_add, map_sum, Finset.sum_eq_zero fun i hi => by
      simp [y2, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]] at y0Impl
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [m0.ne'] using y0Impl, y2⟩)
  · have decayLog : ∀ {a : ℕ → K} {α : ℕ → subfieldInProof K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) →
        aeval ![x, 1] (map (algebraMap K (subfieldInProof K)) (G a)) = ∑ i ∈ Finset.range m, algebraMap _ _ (α i) * x ^ i := fun e => by
      rw [hG, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
    change aeval _ (map _ (-(X 0 ^ m + G b))) = aeval _ (map _ (G a)) * _
    rw [map_neg, map_neg, map_add, map_add, decayLog ha, decayLog hb, neg_eq_iff_add_eq_zero, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact Eq.trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring)) rel
  have mvPolynomialInProof : ∀ A : ModelEmbZetaZetaData K 1, algebraMap K (subfieldInProof K) (eval ![c, 1] A) = aeval ![algebraMap K (subfieldInProof K) c, 1] A := fun A =>
    (aevalIdentity_91 (Algebra.ofId K (subfieldInProof K)) _ A).trans
      (congrArg (aeval · A) (funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)))
  have k1Impl := (finrankBoundIff_3 o.φ w _).2 e'
  rw [map_sub, o.φ.commutes] at k1Impl
  have k2Impl := PlaceImpl.aevalAlgebraMap (v := w) (y := ![x, o.φ z]) (x := ![algebraMap K _ c, algebraMap K _ c'])
    (Fin.forall_fin_two.2 ⟨e, k1Impl⟩) (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i)
  rw [show aeval ![x, o.φ z] (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i) = 0 by
    simpa [Algebra.smul_def] using rel, zero_sub, ← map_neg, w.algebraMapIff_6, neg_eq_zero] at k2Impl
  have k3 : eval ![c, 1] (-(X 0 ^ m + G b)) = eval ![c, 1] (G a) * c' := (algebraMap K (subfieldInProof K)).injective (by
    rw [map_mul, mvPolynomialInProof, mvPolynomialInProof, subgroupInProof_2, g2 ha, neg_eq_iff_add_eq_zero, ← k2Impl, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      map_add, map_sum]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by simp; ring))
  have k4 : eval ![c, 1] (G a) ≠ 0 := fun n => isRelPrimeBind (algebraMap K _ c)
    (neg_eq_zero.1 (by rw [← subgroupInProof_2, ← mvPolynomialInProof, k3, n, zero_mul, map_zero])) (by rw [← g2 ha, ← mvPolynomialInProof, n, map_zero])
  exact ⟨_, inv_ne_zero k4, funext (Fin.forall_fin_two.2
    ⟨(congrArg (_ * ·) k3).trans (inv_mul_cancel_left₀ k4 c'), inv_mul_cancel₀ k4⟩)⟩

end
end ProjectiveDynamics.C
