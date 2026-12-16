import P.PureShimuraVarieties.LieLattices.MulVecNegExpAddOfCommute
import P.PureShimuraVarieties.LieLattices.FilterEqOne
import P.PureShimuraVarieties.LieLattices.AtTopIsCompact
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G
open Matrix Filter Topology PureShimura.L NormedSpace
variable {n : ℕ} {L : LieLattice n} {x h v X : Fin n → ℝ} {a : ℝ}
def mulEqZero (i : Fin 5) : ℚ := (i.val - 2) / 2
theorem injectiveInProof_92 : Function.Injective mulEqZero := fun i j e => Fin.ext (Nat.cast_injective (R := ℚ) (by
  unfold mulEqZero at e
  linarith))
theorem ConstVarSaturationData.existsIdealMvPolynomial (t : ConstVarSaturationData L x h) (hvImpl : v ∈ submoduleInProof_3 L h a) (h0 : v ≠ 0) : ∃ i, a = mulEqZero i := by
  unfold mulEqZero
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases t.up (matrixMemSubmodule_5 t.mem t.p hvImpl) (neg_pos.2 ha) with e | e | e
    · exact absurd (by rw [← matrixEqV_2 t.mem v, e, mulVec_zero]) h0
    · exact ⟨⟨0, by omega⟩, by push_cast; linarith⟩
    · exact ⟨⟨1, by omega⟩, by push_cast; linarith⟩
  · exact ⟨⟨2, by omega⟩, by norm_num⟩
  · rcases t.up hvImpl ha with e | rfl | rfl
    exacts [absurd e h0, ⟨⟨4, by omega⟩, by norm_num⟩, ⟨⟨3, by omega⟩, by norm_num⟩]
theorem ConstVarSaturationData.cjImpl (t : ConstVarSaturationData L x h) (hX : X ∈ zzImpl L h) (e : ∀ u ∈ submoduleInProof_3 L h 1, ad L ℝ X *ᵥ u = u) :
    ∃ g g', MvPolynomialIsHomogeneousCondition L g ∧ g * g' = 1 ∧ X = g *ᵥ h := by
  obtain ⟨c⟩ := mulEqOneCommMatrix t.mem.2 (matrixIdentity_240 t.mem t.p)
  have h0 : h ∈ zzImpl L h := by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.rangeInclusion
    exact Submodule.subset_span ⟨p, hp, _, e1.trans (mulVec_smul _ _ _).symm⟩
  have h1 : zzImpl L h ≤ (submoduleInProof_3 L h 0 ⊓ (zzImpl L h).comap (matrixInProof_21 L x).mulVecLin) ⊔ (submoduleInProof_3 L h 1 ⊔ submoduleInProof_3 L h 2⁻¹) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, rfl⟩
    rw [SetLike.mem_coe, ← c.sumEqV z, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h2 := addLeN.2 (c.mulVecMulVecSmulMulVecEq s z)
    have h3 := matrixMemSubmodule_5 t.mem t.p h2
    rcases lt_trichotomy s (-1) with hs | rfl | hs
    · rw [← matrixEqV_2 t.mem (c.E s *ᵥ z), t.factorialBound h3 (by linarith), mulVec_zero, mulVec_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left ⟨add_neg_cancel (1 : ℝ) ▸ submoduleMembership_16 hu h2, ?_⟩
      show matrixInProof_21 L x *ᵥ _ ∈ zzImpl L h
      rw [neg_neg] at h3
      rw [(matrixInProof_71 t.mem.1).colIdentity, mulVecDotProductEq]
      exact neg_mem (Submodule.subset_span ⟨_, h3, _, rfl⟩)
    · exact Submodule.mem_sup_right (t.vMemSubmodule_2 (submoduleMembership_16 hu h2) (by linarith)))
  obtain ⟨d, ⟨d0, d1⟩, _, hw, e0⟩ := Submodule.mem_sup.1 (h1 (sub_mem h0 hX))
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 : ∀ w ∈ zzImpl L h, w ⬝ᵥ isKillingDistinct L ℝ *ᵥ (h - X) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      rw [vecMulTransposeDotProductMulVecEq, mulVecDotProductEq u, subIdentity, sub_mulVec, addLeN.1 hu, e u hu]
      simp
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  have h3 : d = 0 := vEqZero_7 t.mem (by
    have h4 := h2 (matrixInProof_21 L x *ᵥ d) d1
    have h5 := matrixMemSubmodule_5 t.mem t.p (a := 0) d0
    rwa [← e0, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, valueEqZero_591 h5 hb (by norm_num),
      valueEqZero_591 h5 ha (by norm_num), add_zero, add_zero, traceIdentityTraceMulCommEq] at h4)
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [mulVecDotProductEq, mulVec_smul, addLeN.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.factorialBound (submoduleMembership_16 hb ha) (by norm_num), mulVecDotProductEq, addLeN.1 hb]; module
  refine ⟨_, exp (-ad L ℝ ((2 : ℝ) • a)) * exp (-ad L ℝ b), (rangeEqExp b).mul (rangeEqExp ((2 : ℝ) • a)), by
    rw [mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), expEqOne_2, one_mul, expEqOne_2], ?_⟩
  rw [← mulVec_mulVec, cardGtSum (v := h) (by rw [e1, mulVec_neg, matrixMapSmulEq, smul_mulVec, valueEqZero_5]; simp), e1,
    cardGtSum (by rw [e2, mulVec_neg, valueEqZero_5, neg_zero]), e2]
  linear_combination (norm := module) e0 - h3

theorem matrixMembership {D : Dt} {b : D.IsCompactIndLinearIndependentYData} {x h : MatrixMvPolynomialCondition D.n ℝ} (hP : MemTriSubalgebraGtAtTopData b x h) (a : D.IsCompactIndLinearIndependentYData)
    (ha : ∀ j, ad D.L ℝ h *ᵥ isAdicCompleteIdeal (zeroLocusGt (a.N j)) = isAdicCompleteIdeal (zeroLocusGt (a.N j))) : H.IsLocalRingIdealCondition a := by
  have hx : x ∈ pts D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : ConstVarSaturationData D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, matrixIdentity_213 hx.1, neg_mulVec], hP.triImpl, hP.subalgebraGt⟩
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : ∀ u, ad D.L ℝ h *ᵥ u = u → ad D.L ℝ (isAdicCompleteIdeal (φ ∘ h)) *ᵥ u = u ∧ ∀ z, isAdicCompleteIdeal (φ ∘ (ad D.L ℝ u *ᵥ z)) ∈ zzImpl D.L h :=
    fun u hu => by
      induction (hP.top u).1 hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        refine ⟨?_, fun z => Submodule.subset_span ⟨_, addLeN.2 (hu.trans (one_smul _ _).symm), isAdicCompleteIdeal (φ ∘ z), by
          rw [matrixIdentityMapNegEq_2, matrixIdentity_12, matrixIdentity_24]⟩⟩
        rw [matrixIdentityMapNegEq_2, ← matrixIdentityMapNegEq, hu]
        exact congrArg isAdicCompleteIdeal (funext fun i => LinearMap.congr_fun e _)
      | zero => exact ⟨mulVec_zero _, fun z => by
          rw [show isAdicCompleteIdeal (φ ∘ _) = 0 from funext fun i => by simp [isAdicCompleteIdeal, valueEqZero]]
          exact zero_mem _⟩
      | add u v m m' h1 h2 =>
        obtain ⟨⟨a1, a2⟩, b1Impl, b2Impl⟩ := And.intro (h1 ((hP.top _).2 m)) (h2 ((hP.top _).2 m'))
        refine ⟨by rw [mulVec_add, a1, b1Impl], fun z => ?_⟩
        convert add_mem (a2 z) (b2Impl z) using 1
        funext i
        simp [isAdicCompleteIdeal, addIdentity_2, add_mulVec]
      | smul s u m h1 =>
        obtain ⟨a1, a2⟩ := h1 ((hP.top _).2 m)
        exact ⟨by rw [mulVec_smul, a1], fun z => by rw [matrixMapSmulEq, smul_mulVec, ← mulVec_smul]; exact a2 _⟩
  obtain ⟨g, g', hg, eg, eXImpl⟩ := t.cjImpl (X := isAdicCompleteIdeal (φ ∘ h)) (by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.rangeInclusion
    have := (h1 p ((addLeN.1 hp).trans (one_smul _ _))).2 ((2 : ℝ) • m)
    rwa [mulVec_smul, ← e1] at this) fun u hu => (h1 u ((addLeN.1 hu).trans (one_smul _ _))).1
  replace ha := fun j => (h1 _ (ha j)).1
  generalize φ ∘ h = X at eXImpl ha
  have hSubEqGam := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := mulEqOneCommMatrix (hg.pts eg hx).2 (matrixIdentity_240 (h := isAdicCompleteIdeal X) (hg.pts eg hx) (by
    rw [eXImpl, hg.matrixInProof_21 eg, mulVec_mulVec, mul_assoc, hSubEqGam, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = mulEqZero i := fun s m => by
    obtain ⟨v, v0, hvImpl⟩ := c.mulEqDiagonal_2 s m
    have h2 := (hg.fderivIdentity eg).colIdentity (isAdicCompleteIdeal X) v
    rw [hvImpl, mulVec_smul, eXImpl, mulVec_mulVec h, hSubEqGam, one_mulVec] at h2
    exact t.existsIdealMvPolynomial (addLeN.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (mulEqZero i) • c.E (mulEqZero i) := fun f =>
    (c.ext f (∑ i, f (mulEqZero i) • fun x : ℝ => if x = mulEqZero i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [injectiveInProof_92.eq_iff]).trans (by simp only [map_sum, map_smul, subalgebraValuationSubring.E])
  let ι : FlipCondition D.n ℚ →+* FlipCondition D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have smImpl : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (mulEqZero i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((mulEqZero i - mulEqZero j)⁻¹ : ℚ) : ℝ) • (id - (mulEqZero j : ℝ) • 1)) fun j _ =>
        ⟨(mulEqZero i - mulEqZero j)⁻¹ • (ad D.L ℚ X - mulEqZero j • 1), by
          show _ = c.F _
          rw [smImpl, map_sub, smImpl, map_one, map_smul, map_sub, map_smul, map_one, c.id, matrixIdentity_12]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (mulEqZero i : ℝ) - mulEqZero j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (injectiveInProof_92.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (injectiveInProof_92.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun j => ?_, inj ?_, fun i j => inj ?_, fun s s0 => ?_⟩
  · have := c.vIdentity_9 (a := mulEqZero 4) ((ha j).trans (by rw [show mulEqZero 4 = 1 by norm_num [mulEqZero], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from matrixIdentity_8 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, subalgebraValuationSubring.E, subalgebraValuationSubring.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, injectiveInProof_92.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := expMembership_2 D ((-2 * Real.log s) • isAdicCompleteIdeal X)
  rw [matrixMapSmulEq, show (-2 * Real.log s) • ad D.L ℝ (isAdicCompleteIdeal X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smImpl, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [mulEqZero, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (isAdicCompleteIdeal z)
    rw [show ι α *ᵥ _ = _ from matrixIdentity_8 _ _, matrixIdentity_12, matrixIdentity_12] at this
    rw [map_mul, map_mul]
    exact this

theorem redMemPts (red : SubmoduleIsHomogeneousCondition) (sq : UltrafilterFilterCondition_2) : H.SubMembershipArithmeticAction_2 := fun D => by
  obtain ⟨c, PP, c0, h⟩ := red D
  obtain ⟨𝒞, h1, h2, h3⟩ := B.filterEqOne {y | ∃ P ∈ (PP : Set (memPts D.n)), D.KillingFormToSubmoduleCondition P c y} {a | H.IsLocalRingIdealCondition a} Dt.IsCompactIndLinearIndependentYData.set fun 𝒰 hS => by
    obtain ⟨P, -, hP⟩ := (Ultrafilter.eventually_exists_mem_iff PP.finite_toSet).1 hS
    obtain ⟨a, b, x₀, h, p, q, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0
      ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩ (hP.mono fun y h => ⟨⟨h.1, yMemSubmodule⟩, h⟩)
    exact ⟨a, matrixMembership p a fun j => (q j).2, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩
  exact ⟨𝒞, h2, h1, fun y hy => (h y hy).imp fun γ k => ⟨k.1, h3 _ k.2⟩⟩

end PureShimura.AutomorphicForms.G
