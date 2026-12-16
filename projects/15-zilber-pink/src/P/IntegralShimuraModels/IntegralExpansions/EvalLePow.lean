import P.IntegralShimuraModels.IntegralExpansions.RIsIntegralElem
import P.IntegralShimuraModels.IntegralExpansions.ComapSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions.IsPrimeTrdegCondition
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.distLeAdd.T

theorem algebraicIndependentEqZero {G B : Type} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsPrime]
    (n : (Nat.card G : B) ∉ Q) (t : B) (h : ∀ g : G, (∀ b, g • b ∈ Q ↔ b ∈ Q) → g • t - t ∈ Q) :
    ∃ a c : B, (∀ g : G, g • a = a) ∧ (∀ g : G, g • c = c) ∧ c ∉ Q ∧ c * t - a ∈ Q := by
  classical
  let D : Subgroup G :=
    { carrier := {g | ∀ b, g • b ∈ Q ↔ b ∈ Q}
      mul_mem' := fun {g g'} a a' b => by rw [mul_smul, a, a']
      one_mem' := fun b => by rw [one_smul]
      inv_mem' := fun {g} a b => by rw [← a, smul_inv_smul] }
  have ex : ∀ g : G, ∃ u, u ∉ Q ∧ (g ∉ D → g • u ∈ Q) := fun g => by
    by_cases k : g ∈ D
    · exact ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, fun k' => (k' k).elim⟩
    by_contra z
    have z1Impl : ∀ b, g • b ∈ Q → b ∈ Q := fun b a => by_contra fun a' => z ⟨b, a', fun _ => a⟩
    have z2Impl : ∀ (j : ℕ) b, g ^ j • b ∈ Q → b ∈ Q := fun j => by
      induction j with
      | zero => intro b a; rwa [pow_zero, one_smul] at a
      | succ j ih => intro b a; rw [pow_succ', mul_smul] at a; exact ih b (z1Impl _ a)
    refine k fun b => ⟨z1Impl b, fun a => z2Impl (orderOf g - 1) _ ?_⟩
    rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, one_smul]
  choose u u1 primrecGtUnpair using ex
  have valuationIdentity_7 : ∀ {ι : Type} [Fintype ι] (f : ι → B), (∀ i, f i ∉ Q) → ∏ i, f i ∉ Q := fun f k a =>
    let ⟨i, _, b⟩ := Ideal.IsPrime.prod_mem_iff.1 a; k i b
  let v : B := ∏ δ : D, δ.1 • ∏ g, u g
  have v0 : v ∉ Q := valuationIdentity_7 _ fun δ k => valuationIdentity_7 u u1 ((δ.2 _).1 k)
  have v1 : ∀ g ∈ D, g • v = v := fun g k => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, k⟩ : D)) _ _ fun δ => (mul_smul _ _ _).symm
  have v2 : ∀ g, g ∉ D → g • v ∈ Q := fun g k => by
    rw [Finset.smul_prod']
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Finset.smul_prod']
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨g, Finset.mem_univ _, primrecGtUnpair g k⟩
  have lieLeNorm : ∀ (b : B) (g : G), g • ∑ g' : G, g' • b = ∑ g' : G, g' • b := fun b g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun δ => (mul_smul _ _ _).symm
  refine ⟨∑ g : G, g • (v * t), ∑ g : G, g • v, lieLeNorm _, lieLeNorm _, fun k => ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D),
      Q.add_mem_iff_left (sum_mem fun g a => v2 g (Finset.mem_filter.1 a).2),
      Finset.sum_congr rfl fun g a => v1 g (Finset.mem_filter.1 a).2, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at k
    obtain ⟨j, e⟩ := D.card_subgroup_dvd_card
    exact n (by rw [e, Nat.cast_mul]; exact Q.mul_mem_right _ ((hQ.mem_or_mem k).resolve_right v0))
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [smul_mul', ← mul_sub]
    by_cases k : g ∈ D
    · exact Q.mul_mem_left _ (by rw [← neg_sub]; exact neg_mem (h g k))
    · exact Q.mul_mem_right _ (v2 g k)

variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {A : Subgroup T.G}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem algebraMapIdentity (h : m.ValuationCondition V K π s p) (hp : p.Prime) (u : m.valuationInProof V w) (l : m.subringInProof A) (n : ¬ p ∣ A.relIndex m.Γ) (t : m.B V A)
    {f f' : T.R} (a : f ∈ T.aevalEqU m.Γ) (a' : f' ∈ T.aevalEqU m.Γ) (pairIdentity : f' ≠ 0) (k : w.valuation (T.ι t.1 ^ p - T.ι f / T.ι f') < 1) :
    ∃ b ∈ T.aevalEqU m.Γ, ∃ c ∈ T.aevalEqU m.Γ, w.valuation (T.ι t.1 - T.ι b / T.ι c) < 1 := by
  obtain ⟨G, _, _, _, q, qs, -, cd, ac⟩ := l.valuationIdentity_6 V
  obtain ⟨Q, hQ, mQ⟩ := u.cenImpl A
  have hToOverEqSpecIdentity_2 : ∀ b : m.B V A, T.ι b.1 ∈ w := fun b => u.int (m.valuationBound_12.1 b.2).2
  have hPowEqDvdPowSelf : (p : m.B V A) ∈ Q := (mQ _).2 (by simpa using (u.valuationIff_11 (p : AlgebraicNumbersImpl)).2 (by simpa using h.existsMvPolynomialTotalDegree.1))
  have hMulLeQ : (Nat.card G : m.B V A) ∉ Q := fun z => by
    obtain ⟨x, y, e⟩ := Nat.Coprime.cast (R := m.B V A) ((hp.coprime_iff_not_dvd (n := Nat.card G)).2 (cd ▸ n))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e ▸ add_mem (Q.mul_mem_left _ hPowEqDvdPowSelf) (Q.mul_mem_left _ z)))
  obtain ⟨c, hc, r, hr, c1, e⟩ := h.detLog le_rfl u a a' pairIdentity (by
    have := sub_mem (pow_mem (hToOverEqSpecIdentity_2 t) p) ((w.valuation_le_one_iff _).1 k.le)
    rwa [sub_sub_cancel] at this)
  have up : ∀ y ∈ m.B V m.Γ, ∃ y' : m.B V A, y'.1 = y ∧ ∀ g : G, g • y' = y' := fun y z =>
    ⟨⟨y, m.valuationBound_12.2 ⟨fun g x => (m.valuationBound_12.1 z).1 g (l.le x), (m.valuationBound_12.1 z).2⟩⟩, rfl, fun g => by
      obtain ⟨g, rfl⟩ := qs g
      rw [ac]; exact Subtype.ext ((m.valuationBound_12.1 z).1 g g.2)⟩
  obtain ⟨c, rfl, c2⟩ := up c hc
  obtain ⟨r, rfl, r2⟩ := up r hr
  have i0 : T.ι f' ≠ 0 := (map_ne_zero_iff _ injectiveInProof_4).2 pairIdentity
  have k1Impl : c * t ^ p - r ∈ Q := (mQ _).2 (by
    have e' := congrArg T.ι e
    rw [map_mul, map_mul] at e'
    have : T.ι (c * t ^ p - r).1 = T.ι c.1 * (T.ι t.1 ^ p - T.ι f / T.ι f') := by
      rw [mul_sub, ← mul_div_assoc, e', mul_div_cancel_right₀ _ i0]; simp
    rwa [this, map_mul, c1, one_mul])
  obtain ⟨b, d, b2Impl, d2, d0, k2Impl⟩ := algebraicIndependentEqZero Q hMulLeQ t fun g z => by
    have k2Impl := (z _).2 k1Impl
    rw [smul_sub, smul_mul', smul_pow', c2, r2] at k2Impl
    have k3 := sub_mem k2Impl k1Impl
    rw [sub_sub_sub_cancel_right, ← mul_sub] at k3
    have k4 := (hQ.mem_or_mem k3).resolve_left fun y => ((mQ _).1 y).ne c1
    have k5 : (p : m.B V A) ∣ (g • t - t + t) ^ p - (g • t - t) ^ p - t ^ p := by
      obtain ⟨y, e⟩ := exists_add_pow_prime_eq hp (g • t - t) t
      rw [e, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
      simp only [mul_assoc, dvd_mul_right]
    rw [sub_add_cancel] at k5
    have k6 := sub_mem k4 (Q.mem_of_dvd k5 hPowEqDvdPowSelf)
    exact hQ.mem_of_pow_mem p (by convert k6 using 1; ring)
  have totalDegreeIffEval : ∀ y : m.B V A, (∀ g : G, g • y = y) → y.1 ∈ T.aevalEqU m.Γ := fun y z g x =>
    congrArg Subtype.val ((ac ⟨g, x⟩ y).symm.trans (z _))
  have d1 : w.valuation (T.ι d.1) = 1 := (valuationIffCoeff w (hToOverEqSpecIdentity_2 d)).2 (mt (mQ d).2 d0)
  have d3 : T.ι d.1 ≠ 0 := fun z => by simp [z] at d1
  refine ⟨_, totalDegreeIffEval b b2Impl, _, totalDegreeIffEval d d2, ?_⟩
  have : T.ι t.1 - T.ι b.1 / T.ι d.1 = T.ι (d * t - b).1 / T.ι d.1 := by
    rw [eq_div_iff d3, sub_mul, div_mul_cancel₀ _ d3, mul_comm]; simp
  rw [this, map_div₀, d1, div_one]
  exact (mQ _).1 k2Impl

theorem topMembership_7 (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) {f : T.R} (a : f ∈ T.aevalEqU m.Γ) : T.ι (Φ f) ∈ KInProof T ⊤ (zzImpl m Φ) :=
  m.powBoundInProof_5 (V := ⊤) (K := ⊤) (S := (KInProof T ⊤ (zzImpl m Φ)).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨k, trivial⟩, rfl⟩, congrArg T.ι (Φ.commutes c).symm⟩)
    (fun i => Subfield.subset_closure ⟨_, .inr ⟨i, rfl⟩, rfl⟩) (m.lieEqTop a)
theorem existsSubfieldMemClosureIff (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) {y : T.Ω} (a : y ∈ KInProof T K (zzImpl m Φ)) :
    ∃ f ∈ T.aevalEqU m.Γ, ∃ f' ∈ T.aevalEqU m.Γ, f' ≠ 0 ∧ y = T.ι (Φ f) / T.ι (Φ f') := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 a
  have le : Subring.closure (T.ι '' ((T.coeffEqSupport ⊤ K : Set T.R) ∪ zzImpl m Φ)) ≤ (subgroupRingAut m.Γ).toSubring.map (T.ι.comp (Φ : T.R →+* T.R)) :=
    Subring.closure_le.2 (by
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      exacts [⟨_, (subgroupRingAut m.Γ).algebraMap_mem c, congrArg T.ι (Φ.commutes c)⟩, ⟨_, m.fMembership_2 i, rfl⟩])
  obtain ⟨f, k, rfl⟩ := le hb
  obtain ⟨f', k', rfl⟩ := le hc
  by_cases z : f' = 0
  · exact ⟨0, (subgroupRingAut m.Γ).zero_mem, 1, (subgroupRingAut m.Γ).one_mem, one_ne_zero, by simp [z]⟩
  · exact ⟨f, k, f', k', z, rfl⟩

theorem evalLePow (ins : SubmoduleCompletionExplicitCondition_2) (subMembership : SubringSubCondition) : SubalgebraIsTranscendenceBasis := by
  intro T m m' V p s g Φ x cr sl N o finrankEqProd cjImpl
  by_contra n
  obtain ⟨i1Impl, i2Impl, i3Impl⟩ := ins T m m' V p s g Φ cr
  obtain ⟨w, u', z1Impl⟩ := i3Impl x sl
  obtain ⟨u, logLeNatAbs⟩ := i2Impl w u' z1Impl
  obtain ⟨hp, K, π, s', -, h⟩ := cr.valuationLtOne.2.2.1
  have l : m'.subringInProof (N ⊓ m'.Γ) := ⟨(T.up N o).2.1 _ m'.op.1, inf_le_right, by rwa [Subgroup.inf_subgroupOf_right]⟩
  have pb : ∀ y f, T.ev y (Φ.symm f) = T.ev (g⁻¹ • s⁻¹ • y) f := fun y f => by
    have := cr.pb.1 (g⁻¹ • s⁻¹ • y) (Φ.symm f)
    rw [Φ.apply_symm_apply, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  have fx : ∀ i, Φ.symm (m.z i) ∈ T.aevalEqU (N ⊓ m'.Γ) := fun i γ a => fIdentity_2 fun y => by
    rw [smulInvSmulMulIdentityEq, pb, pb]
    conv_rhs => rw [← m.fMembership_2 i _ (cjImpl γ a.1 a.2), smulInvSmulMulIdentityEq]
    rw [← T.mvPolynomialNeAeval]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have ex : ∀ f, (T.ext Φ.toRingEquiv).toRingHom (T.ι f) = T.ι (Φ f) := fun f => isFractionRingRingEquivOfRingEquivEq _ f
  obtain ⟨K₁, π₁, r₁, -⟩ := subMembership.1 T V p _ hp h.existsMvPolynomialTotalDegree.1 logLeNatAbs 0 Fin.elim0 Fin.elim0 fun i => i.elim0
  have H : ∀ i, ∃ y ∈ KInProof T ⊤ (zzImpl m' Φ), w.valuation (T.ι (m.z i) - y) < 1 := fun i => by
    obtain ⟨a, ha, k⟩ := r₁.2.1 (T.ι (m.z i)) (Subfield.subset_closure ⟨_, .inr (.inr ⟨i, rfl⟩), rfl⟩) (u (onePointSubfield m V i)).1
    obtain ⟨f, hf, f', hf', pairIdentity, rfl⟩ := existsSubfieldMemClosureIff Φ ha
    obtain ⟨b, hb, c, hc, k'⟩ := algebraMapIdentity h hp u' l (by rwa [Subgroup.inf_relIndex_right]) ⟨_, m'.valuationBound_12.2 ⟨fx i, i1Impl i⟩⟩ hf hf' pairIdentity
      (by rwa [bkImpl, comapIffValuation_8, map_sub, map_pow, map_div₀, ex, ex, ex, Φ.apply_symm_apply])
    rw [bkImpl, comapIffValuation_8, map_sub, map_div₀, ex, ex, ex, Φ.apply_symm_apply] at k'
    exact ⟨_, div_mem (topMembership_7 Φ hb) (topMembership_7 Φ hc), k'⟩
  choose y y1Impl y2 using H
  obtain ⟨K₂, π₂, r₂, hRLeY⟩ := subMembership.1 T V p _ hp h.existsMvPolynomialTotalDegree.1 logLeNatAbs _ (fun _ => zzImpl m' Φ) (fun j => y ((Fintype.equivFin m.κ).symm j))
    fun j => y1Impl _
  obtain ⟨b, hb⟩ := r₂.2.2
  exact (y2 b).not_ge (hb _ (by simpa using hRLeY (Fintype.equivFin m.κ b)))

end PureShimura.IntegralExpansions.IsPrimeTrdegCondition
