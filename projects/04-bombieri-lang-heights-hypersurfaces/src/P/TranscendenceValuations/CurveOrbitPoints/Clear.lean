import P.TranscendenceValuations.CurveOrbitPoints.Split
import P.TranscendenceValuations.CurveOrbitPoints.RegMinpoly
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights IntermediateField
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IrreducibleSubmoduleCondition k Φ]
  [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E] [Field L] [Algebra k L] [IrreducibleSubmoduleCondition k L]

theorem valuationIdentityDistinct_12 [Algebra E L] [IsScalarTower k E L] : ∃ T : L →ₗ[E] E, ∀ (v : PlaceImpl k L) (w : L), w ≠ 0 → v.valuationIdentity w = 0 →
    (∀ v', v' ≠ v → finrankBound (IsScalarTower.toAlgHom k E L) v' = finrankBound (IsScalarTower.toAlgHom k E L) v → v'.WithTopCondition w 1) →
      T w ≠ 0 ∧ v.valuationIdentity (algebraMap E L (T w)) = 0 := by
  classical
  have e0 : Module.finrank E L = finrankLeMinpoly (IsScalarTower.toAlgHom k E L) := Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom k E L).equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ valuePos_67 _)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  haveI : IsGalois E M := {}
  haveI : IrreducibleSubmoduleCondition k M := by
    obtain ⟨t, h1, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := E)
    have := (essFiniteTypeLeOne (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, finiteDimensionalInProof_5 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact essFiniteTypeLeOne.2
  let ψ : (M ≃ₐ[E] M) → (L →ₐ[k] M) := fun σ =>
    ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k
  have p2 : ∀ σ, (ψ σ).comp (IsScalarTower.toAlgHom k E L) = IsScalarTower.toAlgHom k E M := fun σ =>
    AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes
  refine ⟨Algebra.trace E M ∘ₗ (IsScalarTower.toAlgHom E L M).toLinearMap, fun v w finsuppStrictBound h0 h => ?_⟩
  obtain ⟨c, hc⟩ := v.bNeMvPolynomial ((valuationIdentityIff_5 v le_rfl).2 h0.ge)
  have c0 : c ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, v.valuationIff_3 finsuppStrictBound] at hc
    omega
  obtain ⟨W, rfl⟩ := surjectiveFinrankBound (ψ 1) v
  have h1 := PlaceImpl.WithTopCondition.mprInProof (v := W) (s := Finset.univ) (n := 1) (u := fun σ => ψ σ (w - algebraMap k L
      (if finrankBound (ψ σ) W = finrankBound (ψ 1) W then c else 0))) fun σ _ => (finrankBoundIff_3 _ _ _).2 (by
    split_ifs with e
    · rwa [e]
    · rw [map_zero, sub_zero]
      exact h _ e (by rw [← finrankBoundIdentity_7, ← finrankBoundIdentity_7, p2, p2]))
  have h2 : ∑ σ, ψ σ w = ψ 1 (algebraMap E L (Algebra.trace E M (algebraMap L M w))) :=
    (trace_eq_sum_automorphisms (K := E) (algebraMap L M w)).symm.trans (AlgHom.congr_fun (p2 1) _).symm
  simp only [map_sub, AlgHom.commutes, Finset.sum_sub_distrib] at h1
  rw [h2, ← map_sum, ← (ψ 1).commutes, ← map_sub, finrankBoundIff_3, ← Finset.sum_filter, Finset.sum_const] at h1
  have h3 : (Finset.univ.filter fun σ => finrankBound (ψ σ) W = finrankBound (ψ 1) W).card • c ≠ 0 :=
    smul_ne_zero (Finset.card_ne_zero.2 ⟨1, by simp⟩) c0
  change Algebra.trace E M (algebraMap L M w) ≠ 0 ∧ PlaceImpl.valuationIdentity _ (algebraMap E L (Algebra.trace E M (algebraMap L M w))) = 0
  generalize Algebra.trace E M (algebraMap L M w) = t at h1
  have h4 : ¬ (finrankBound (ψ 1) W).WithTopCondition (algebraMap E L t) 1 := fun e => 
    h3 ((finrankBound (ψ 1) W).algebraMapIff_6.1 (by simpa only [sub_sub_cancel] using e.intermediateFieldGt h1))
  have h5 := (valuationIdentityIff_5 _ le_rfl).1 (KerIdealSqIsAlgebraicRingHomIffOfTheory.monoZeroLeOne h1)
  rw [PlaceImpl.valuationIdentityIff_4, not_or] at h4
  exact ⟨fun e => h4.1 (by rw [e, map_zero]), by omega⟩

variable {O : PlaceImpl k Φ} {a b x : Φ}
theorem polynomialIdentity (hb : b ≠ 0) (h : O.WithTopCondition a (O.valuationIdentity b)) : ∃ c : k, O.WithTopCondition (a - c • b) (O.valuationIdentity b + 1) := by
  obtain ⟨α, hα⟩ := O.bNeMvPolynomial (u := a * b⁻¹) (by simpa using h.mul (O.valuationIdentity_16 b⁻¹))
  have h2 := hα.mul (O.valuationIdentity_16 b)
  rw [sub_mul, inv_mul_cancel_right₀ hb, ← Algebra.smul_def, add_comm] at h2
  exact ⟨α, h2⟩
theorem CoeffEvalCondition.le (h : CoeffEvalCondition O a) : O.valuationIdentity a ≤ 0 := by_contra fun n => by
  obtain ⟨c, rfl⟩ := h.const (not_le.1 n).le
  simp at n
omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem CoeffEvalCondition.mul (h : CoeffEvalCondition O a) (h' : CoeffEvalCondition O b) : CoeffEvalCondition O (a * b) := fun v hvImpl => (h v hvImpl).mul (h' v hvImpl)
omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem CoeffEvalCondition.pow (h : CoeffEvalCondition O a) (n : ℕ) : CoeffEvalCondition O (a ^ n) := fun v hvImpl => by simpa using (h v hvImpl).pow n
omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem Lst.intermediateFieldGt (h : Lst O x) (c : k) : Lst O (x - algebraMap k Φ c) ∧ O.valuationIdentity (x - algebraMap k Φ c) = O.valuationIdentity x ∧
    x - algebraMap k Φ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.existsDifferentiableOnMetric one_ne_zero (-c)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2, fun e => by simpa [e] using h1.neg⟩
theorem Lst.clear (h : Lst O x) (u : Φ) : ∃ p, p ≠ 0 ∧ CoeffEvalCondition O p ∧ CoeffEvalCondition O (p * u) ∧ O.valuationIdentity x ∣ O.valuationIdentity p := by
  classical
  choose! c hc using fun v (hvImpl : v ≠ O) => v.bNeMvPolynomial (h.reg v hvImpl)
  have mvPolynomialInProof := fun v => pow_ne_zero (-v.valuationIdentity u).toNat (h.intermediateFieldGt (c v)).2.2
  have k1Impl : ∀ (s : Finset (PlaceImpl k Φ)), CoeffEvalCondition O (∏ v ∈ s, (x - algebraMap k Φ (c v)) ^ (-v.valuationIdentity u).toNat) := fun s v hvImpl => by
    simpa using PlaceImpl.WithTopCondition.inlMemInr (s := s) (n := fun _ => 0) fun w _ => (h.intermediateFieldGt (c w)).1.reg.pow _ v hvImpl
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun v _ => mvPolynomialInProof v, k1Impl (placeDistinct_2 u).toFinset, fun v hvImpl => ?_, ?_⟩
  · by_cases e : v.valuationIdentity u = 0
    · exact (k1Impl _ v hvImpl).mul ((valuationIdentityIff_5 v le_rfl).2 e.ge)
    rw [← Finset.mul_prod_erase _ _ ((placeDistinct_2 u).mem_toFinset.2 e)]
    exact ((((hc v hvImpl).pow _).mul (k1Impl _ v hvImpl)).mul (v.valuationIdentity_16 u)).mono (by omega)
  · rw [O.cardGt_6 _ _ fun v _ => mvPolynomialInProof v]
    exact Finset.dvd_sum fun v _ => by rw [O.orderIdentity_3, (h.intermediateFieldGt _).2.1]; exact dvd_mul_left _ _
theorem Lst.mvPolynomialEqEval (h : Lst O x) {v : PlaceImpl k Φ} (hvImpl : v ≠ O) {u : Φ} (hu : v.WithTopCondition u 0) :
    ∃ s, s ≠ 0 ∧ v.valuationIdentity s = 0 ∧ CoeffEvalCondition O s ∧ CoeffEvalCondition O (u * s) := by
  obtain ⟨b, s, h1, h2, h3, rfl⟩ := v.isHomogeneousNeAeval (O.transcendentalInProof_10 h.neg.ne) (h.reg v hvImpl) hu
  have h4 : CoeffEvalCondition O s := fun w hw => w.valuationSubringInProof_31 (h.reg w hw) h2
  have h5 : ¬ v.WithTopCondition s 1 := fun e => by simpa [PlaceImpl.valuationIdentityIff_4] using e.intermediateFieldGt h3
  have h6Impl := (valuationIdentityIff_5 v le_rfl).1 (h4 v hvImpl)
  rw [PlaceImpl.valuationIdentityIff_4, not_or] at h5
  exact ⟨s, h5.1, by omega, h4, fun w hw => w.valuationSubringInProof_31 (h.reg w hw) h1⟩
theorem Lst.degreeEqPow (h : Lst O x) {v : PlaceImpl k Φ} (hvImpl : v ≠ O) (n : ℕ) (u : Φ) (s : Finset (PlaceImpl k Φ)) :
    ∃ b, b ≠ 0 ∧ CoeffEvalCondition O b ∧ v.valuationIdentity b = n ∧ ∀ w ∈ s, w ≠ O → w ≠ v → w.WithTopCondition (u * b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨s, a1, a2, -, a3⟩ := h.mvPolynomialEqEval hvImpl ((v.valuationIdentity_16 v.valuationIdentity_2).mono (by simp))
    exact ⟨_, pow_ne_zero n (mul_ne_zero v.valuationIdentityNeZero_2 a1), a3.pow n,
      by simp [v.orderIdentity_2 v.valuationIdentityNeZero_2 a1, a2], by simp⟩
  | insert w s _ ih =>
    obtain ⟨b, b0Impl, b1Impl, b2Impl, b3Impl⟩ := ih
    by_cases e : w ≠ O ∧ w ≠ v
    swap
    · exact ⟨b, b0Impl, b1Impl, b2Impl, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun p q => absurd ⟨p, q⟩ e, b3Impl⟩⟩
    obtain ⟨t, t1, t2⟩ : ∃ t, v.WithTopCondition t 0 ∧ ¬ w.WithTopCondition t 0 := by_contra fun n =>
      e.2 (PlaceImpl.sIdentity_3 fun t a => by_contra fun b => n ⟨t, a, b⟩).symm
    obtain ⟨r, a1, a2, a3, a4Impl⟩ := h.mvPolynomialEqEval hvImpl t1
    have ackBound_2 : w.WithTopCondition r 1 := PlaceImpl.WithTopCondition.aInProof (m := -1) (a4Impl w e.1) t2
    refine ⟨_, mul_ne_zero b0Impl (pow_ne_zero (-w.valuationIdentity (u * b)).toNat a1), b1Impl.mul (a3.pow _),
      by rw [v.orderIdentity_2 b0Impl (pow_ne_zero _ a1), v.orderIdentity_3, a2, b2Impl, mul_zero, add_zero], fun z hz p q => ?_⟩
    rw [← mul_assoc]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ((z.valuationIdentity_16 _).mul (ackBound_2.pow _)).mono (by omega)
    · exact (b3Impl z hz p q).mul (a3.pow _ z p)

theorem Lst.valuationIdentityIdentity_17 (h : Lst O x) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ O.valuationIdentityIdentity_17 D = 1 - O.valuationIdentity x ∧
    ∀ (v : PlaceImpl k Φ) (c : k), v.WithTopCondition (x - algebraMap k Φ c) 1 → v.valuationIdentityIdentity_17 D = 1 - v.valuationIdentity (x - algebraMap k Φ c) := by
  obtain ⟨D, d0, d1⟩ := KerIdealSqIsAlgebraicRingHomIffOfTheory.qMemV (O.transcendentalInProof_10 h.neg.ne)
  refine ⟨D, d0, ?_, fun v c e => ?_⟩
  · have := (O.valuationIdentityDistinct_4 d0 h.neg.ne).2
    rw [d1, O.valuationIdentityIffExp] at this
    omega
  · rw [v.valuationIff_3 (h.intermediateFieldGt c).2.2] at e
    have := (v.valuationIdentityDistinct_4 d0 (u := x - algebraMap k Φ c) (by omega)).2
    rw [map_sub, d1, D.map_algebraMap, sub_zero, v.valuationIdentityIffExp] at this
    omega

theorem completionIdentity (h : Lst O x) {l : ℕ} (hl : ∀ a, a ≠ 0 → CoeffEvalCondition O a → O.valuationIdentity a ≠ -l) : aevalIdentity_3 k Φ ≤ 1 - l := by
  classical
  have matrixAddBoundGt := O.transcendentalInProof_10 h.neg.ne
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  haveI := finiteDimensionalInProof_2 matrixAddBoundGt
  haveI : IrreducibleSubmoduleCondition k k⟮x⟯ := finiteOfFinrankEqSuccIntermediate (t := AdjoinSimple.gen k x)
    ((transcendental_algebraMap_iff (algebraMap k⟮x⟯ Φ).injective).1 matrixAddBoundGt) (lift_injective _ (by
      rw [lift_adjoin_simple, lift_top]; rfl))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, O.valuationIdentity x = -m := ⟨(-O.valuationIdentity x).toNat, by have := h.neg; omega⟩
  have m0 : 0 < m := by have := h.neg; omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have fr : Module.finrank k⟮x⟯ Φ = m := by
    have := h.reg.finsuppIdentity_4
    unfold asIdealEqP at this
    omega
  obtain ⟨T, hT⟩ := valuationIdentityDistinct_12 (k := k) (E := k⟮x⟯) (L := Φ)
  obtain ⟨g, hg⟩ : ∃ g : k⟮x⟯, algebraMap _ Φ g = x := ⟨AdjoinSimple.gen k x, rfl⟩
  generalize k⟮x⟯ = F at *
  have ap : ∀ j : ZMod m, ∃ ω, (ω ≠ 0 ∧ CoeffEvalCondition O ω ∧ ((O.valuationIdentity ω : ℤ) : ZMod m) = j) ∧
      ∀ a, a ≠ 0 ∧ CoeffEvalCondition O a ∧ ((O.valuationIdentity a : ℤ) : ZMod m) = j → O.valuationIdentity a ≤ O.valuationIdentity ω := fun j => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨p, p0, -, p1, q, p2⟩ := h.clear (O.valuationIdentity_2 ^ n)
    have u0 := zpow_ne_zero n O.valuationIdentityNeZero_2
    obtain ⟨_, ⟨ω, a, rfl⟩, b⟩ := Int.exists_greatest_of_bdd
      (P := fun r => ∃ a, (a ≠ 0 ∧ CoeffEvalCondition O a ∧ ((O.valuationIdentity a : ℤ) : ZMod m) = n) ∧ O.valuationIdentity a = r)
      ⟨0, fun _ ⟨_, a, e⟩ => e ▸ a.2.1.le⟩ ⟨_, _, ⟨mul_ne_zero p0 u0, p1, by simp [O.orderIdentity_2 p0 u0, p2, hm]⟩, rfl⟩
    exact ⟨ω, a, fun c d => b _ ⟨c, d, rfl⟩⟩
  choose ω w1Impl w2Impl using ap
  have sh : ∀ (n : ℤ) j, (n : ZMod m) = j → n ≤ O.valuationIdentity (ω j) → ∃ r : ℕ, O.valuationIdentity (x ^ r * ω j) = n := fun n j e le => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (e.trans (w1Impl j).2.2.symm)
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (hq ▸ sub_nonneg.2 le) (Nat.cast_pos.2 m0))
    exact ⟨r, by rw [O.orderIdentity_2 (pow_ne_zero _ x0) (w1Impl j).1, O.orderIdentity_3, hm]; linarith⟩
  have t1 : ∀ w, w ≠ 0 → ((O.valuationIdentity w : ℤ) : ZMod m) = 0 → T w ≠ 0 ∧ O.valuationIdentity (algebraMap F Φ (T w)) = O.valuationIdentity w := by
    intro w finsuppStrictBound e
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have z0 := zpow_ne_zero r x0
    obtain ⟨a1, a2⟩ := hT O (g ^ r • w) (by rw [Algebra.smul_def, map_zpow₀, hg]; exact mul_ne_zero z0 finsuppStrictBound)
      (by rw [Algebra.smul_def, map_zpow₀, hg, O.orderIdentity_2 z0 finsuppStrictBound, O.valuationIdentityIdentity, hm, hr]; ring) fun v hvImpl e => by
        have a := (finrankBoundIff_4 (IsScalarTower.toAlgHom k F Φ) v g).1 (hg.symm ▸ h.reg v hvImpl :  v.WithTopCondition (algebraMap F Φ g) 0)
        rw [e, ← finrankBoundIff_4, valuationIdentityIff_5 _ le_rfl] at a
        exact absurd (hg ▸ a : 0 ≤ O.valuationIdentity x) h.neg.not_ge
    rw [map_smul, smul_eq_mul] at a1 a2
    have a3 := right_ne_zero_of_mul a1
    rw [map_mul, map_zpow₀, hg, O.orderIdentity_2 z0 ((map_ne_zero _).2 a3), O.valuationIdentityIdentity, hm] at a2
    exact ⟨a3, by linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ((-l : ℤ) : ZMod m) := ⟨_, rfl⟩
  have key : ∀ u, u ≠ 0 → (∀ j, j ≠ i → T (u * ω j) = 0) →
      T (u * ω i) ≠ 0 ∧ O.valuationIdentity (algebraMap F Φ (T (u * ω i))) = O.valuationIdentity u + O.valuationIdentity (ω i) := fun u u0 e => by
    have a := t1 (u * ω (-(O.valuationIdentity u : ℤ))) (mul_ne_zero u0 (w1Impl _).1) (by simp [O.orderIdentity_2 u0 (w1Impl _).1, (w1Impl _).2.2])
    rwa [O.orderIdentity_2 u0 (w1Impl _).1, show -((O.valuationIdentity u : ℤ) : ZMod m) = i from by_contra fun n => a.1 (e _ n)] at a
  obtain ⟨u, u0, u1, primrecGtUnpair⟩ : ∃ u, u ≠ 0 ∧ (∀ j, j ≠ i → T (u * ω j) = 0) ∧ T (u * ω i) = 1 := by
    obtain ⟨u, a, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j : {j // j ≠ i} => T ∘ₗ LinearMap.mulRight F (ω j)) (by simp [fr, m0]))
    have b : ∀ j, j ≠ i → T (u * ω j) = 0 := fun j n => congrFun a ⟨j, n⟩
    have c := (key u u0 b).1
    exact ⟨(T (u * ω i))⁻¹ • u, smul_ne_zero (inv_ne_zero c) u0, fun j n => by rw [smul_mul_assoc, map_smul, b j n, smul_zero],
      by rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_cancel₀ c]⟩
  have wittVector := (key u u0 u1).2
  rw [primrecGtUnpair, map_one, O.valuationIdentityIffExp] at wittVector
  have u4 : O.valuationIdentity (ω i) ≤ -l - m := by
    have a : O.valuationIdentity (ω i) < -l := by_contra fun n =>
      let ⟨r, e⟩ := sh _ i hi.symm (not_lt.1 n)
      hl _ (mul_ne_zero (pow_ne_zero r x0) (w1Impl i).1) ((h.reg.pow r).mul (w1Impl i).2.1) e
    have := Int.le_of_dvd (sub_pos.2 a) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 ((w1Impl i).2.2.trans hi))
    omega
  have sp : ∀ (N : ℕ) b, CoeffEvalCondition O b → O.WithTopCondition b (1 - N) → CoeffEvalCondition O (algebraMap F Φ (T (u * b))) := by
    intro N
    induction N with
    | zero =>
      intro b r e
      rw [(O.valuationIdentityIff_4.1 e).resolve_right (by have := r.le; omega), mul_zero, map_zero, map_zero]
      exact fun v _ => v.genInProof_2 _
    | succ N ih =>
      intro b r e
      by_cases e' : O.WithTopCondition b (1 - N)
      · exact ih b r e'
      rw [PlaceImpl.valuationIdentityIff_4, not_or] at e'
      obtain ⟨n, hn⟩ := sh _ _ rfl (w2Impl _ b ⟨e'.1, r, rfl⟩)
      generalize ((O.valuationIdentity b : ℤ) : ZMod m) = j at hn
      obtain ⟨c, hc⟩ := polynomialIdentity (mul_ne_zero (pow_ne_zero n x0) (w1Impl j).1) (hn ▸ O.valuationIdentity_16 b)
      have a := ih _ (fun v hvImpl => (r v hvImpl).intermediateFieldGt (((h.reg.pow n).mul (w1Impl j).2.1 v hvImpl).smul c))
        (hc.mono (by rw [O.valuationIff_3 e'.1] at e; omega))
      have q : u * b = u * (b - c • (x ^ n * ω j)) + (algebraMap k F c * g ^ n) • (u * ω j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg, ← IsScalarTower.algebraMap_apply]; ring
      rw [q, map_add, map_smul, map_add, smul_eq_mul, map_mul (algebraMap F Φ), map_mul (algebraMap F Φ), map_pow, hg,
        ← IsScalarTower.algebraMap_apply]
      refine fun v hvImpl => (a v hvImpl).add (((v.algebraMapInProof_4 c).mul (h.reg.pow n v hvImpl)).mul (n := 0) ?_)
      by_cases mulIdentity_23 : j = i
      · rw [mulIdentity_23, primrecGtUnpair, map_one]; exact v.nonunitsIff
      · rw [u1 j mulIdentity_23, map_zero]; exact v.genInProof_2 _
  obtain ⟨D, d0, d1, d2⟩ := h.valuationIdentityIdentity_17
  have loc : ∀ v, v ≠ O → v.valuationIdentityIdentity_17 D ≤ v.valuationIdentity u := fun v hvImpl => by_contra fun n => by
    obtain ⟨c, hc⟩ := v.bNeMvPolynomial (h.reg v hvImpl)
    have p0 := (h.intermediateFieldGt c).2.2
    have e : algebraMap F Φ (g - algebraMap k F c) = x - algebraMap k Φ c := by
      rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
    obtain ⟨b, b0Impl, b1Impl, b2Impl, b3Impl⟩ := h.degreeEqPow hvImpl (-v.valuationIdentity (x - algebraMap k Φ c) - v.valuationIdentity u).toNat u (placeDistinct_2 u).toFinset
    rw [d2 v c hc] at n
    obtain ⟨a1, a2⟩ := hT v ((g - algebraMap k F c) • (u * b))
      (by rw [Algebra.smul_def, e]; exact mul_ne_zero p0 (mul_ne_zero u0 b0Impl))
      (by rw [Algebra.smul_def, e, v.orderIdentity_2 p0 (mul_ne_zero u0 b0Impl), v.orderIdentity_2 u0 b0Impl, b2Impl]; omega) fun w hw q => by
        have a := (finrankBoundIff_3 (IsScalarTower.toAlgHom k F Φ) v _).1 (e.symm ▸ hc : v.WithTopCondition (algebraMap F Φ _) 1)
        rw [← q, ← finrankBoundIff_3] at a
        have a' : w.WithTopCondition (x - algebraMap k Φ c) 1 := e ▸ a
        have hOMembership_4 : w ≠ O := fun z => by
          rw [z, O.valuationIff_3 p0, (h.intermediateFieldGt c).2.1] at a'
          omega
        rw [Algebra.smul_def, e]
        refine a'.mul (n := 0) ?_
        by_cases z : w.valuationIdentity u = 0
        · exact ((valuationIdentityIff_5 w le_rfl).2 z.ge).mul (b1Impl w hOMembership_4)
        · exact b3Impl w ((placeDistinct_2 u).mem_toFinset.2 z) hOMembership_4 hw
    have a3 := hc.mul (sp (1 - O.valuationIdentity b).toNat b b1Impl ((O.valuationIdentity_16 b).mono (by omega)) v hvImpl)
    rw [← e, ← map_mul, ← smul_eq_mul, ← map_smul T, v.valuationIff_3 ((map_ne_zero _).2 a1)] at a3
    omega
  have f1 : Function.HasFiniteSupport fun v : PlaceImpl k Φ => v.valuationIdentity u := placeDistinct_2 u
  have f2 : Function.HasFiniteSupport fun v : PlaceImpl k Φ => if v = O then 1 - (l : ℤ) else 0 :=
    (Set.finite_singleton O).subset fun v hvImpl => by_contra fun n => hvImpl (if_neg n)
  rw [aevalIdentityEqCard d0]
  refine (finsum_le_finsum' (placeDistinct_3 D) (f1.add f2) fun v => ?_).trans (le_of_eq ?_)
  · change _ ≤ v.valuationIdentity u + ite _ _ _
    split_ifs with e
    · rw [e]; omega
    · simpa using loc v e
  · exact (finsum_add_distrib f1 f2).trans (by rw [placeEqZero, zero_add, finsum_eq_single _ O fun v hvImpl => if_neg hvImpl, if_pos rfl])

theorem aevalIdentityIdentity_94 (h : Lst O x) (h1 : O.valuationIdentity x = -1) : aevalIdentity_3 k Φ = 2 := by
  obtain ⟨D, d0, d1, d2⟩ := h.valuationIdentityIdentity_17
  rw [aevalIdentityEqCard d0, finsum_eq_single _ O fun v hvImpl => ?_, d1, h1]
  · rfl
  obtain ⟨c, hc⟩ := v.bNeMvPolynomial (h.reg v hvImpl)
  obtain ⟨T, t1, t2⟩ := xMemZ (k := k) (x - algebraMap k Φ c)
  rw [(h.intermediateFieldGt c).1.reg.finsuppIdentity_4, (h.intermediateFieldGt c).2.1, h1] at t2
  rw [d2 v c hc]
  rw [v.valuationIff_3 (h.intermediateFieldGt c).2.2] at hc
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 hc)
  omega

end
end ProjectiveDynamics.C
