import P.ExplicitAbelianVarieties.ThetaHeightBounds.MatrixAddSubgroupCondition

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

theorem infiniteAcc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (closed : IsClosed (H : Set E)) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) {K : Set E}
    (hK : IsCompact K) : (H ∩ K : Set E).Finite := by
  by_contra infinite
  obtain ⟨x₀, -, acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact infinite hK Set.inter_subset_right
  have mem : x₀ ∈ (H : Set E) := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp acc U hU
    exact ⟨y, hy.1, hy.2.1⟩
  have small (k : ℕ) : ∃ y ∈ H, y ≠ 0 ∧ ‖y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy, ne⟩ :=
      accPt_iff_nhds.mp acc _ (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨y - x₀, H.sub_mem hy.2.1 mem, sub_ne_zero.mpr ne, by simpa [dist_eq_norm] using hy.1⟩
  choose x xH x0 xlt using small
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (x0 k)
  have sphere (k : ℕ) : ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, (pos k).ne']
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, hvImpl, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq sphere
  have hFilterIdentity_16 : Filter.Tendsto (fun k => ‖x (φ k)‖) Filter.atTop (nhds 0) :=
    (squeeze_zero (fun k => (pos k).le) (fun k => (xlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have zero : v = 0 := by
    refine line v fun t => ?_
    have genFinsuppMembership_2 :
      Filter.Tendsto (fun k => (⌊t / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖) Filter.atTop (nhds t) := by
      have lower : Filter.Tendsto (fun k => t - ‖x (φ k)‖) Filter.atTop (nhds t) := by
        simpa using hFilterIdentity_16.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun k =>
        ?_) fun k => ?_
      · have h := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (t / ‖x (φ k)‖)).le
          (pos (φ k)).le
        rwa [sub_mul, div_mul_cancel₀ _ (pos _).ne', one_mul] at h
      · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖x (φ k)‖)) (pos (φ k)).le
        rwa [div_mul_cancel₀ _ (pos _).ne'] at h
    refine closed.mem_of_tendsto (genFinsuppMembership_2.smul lim) (Filter.Eventually.of_forall fun k => ?_)
    have h := H.zsmul_mem (xH (φ k)) ⌊t / ‖x (φ k)‖⌋
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa [smul_smul, mul_assoc, (pos _).ne'] using h
  simp [zero] at hvImpl

theorem relIndexNeZero_2 {g n : ℕ} (n₀ : n ≠ 0) {H Λ : AddSubgroup (FinInProof (Fin g))}
    (closed : IsClosed (H : Set (FinInProof (Fin g)))) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) (le : Λ ≤ H)
    (lattice : ∀ l, n • explicitBounds_2 l ∈ Λ) : Λ.relIndex H ≠ 0 := by
  have valuePos_20 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n₀)
  have := (infiniteAcc closed line (isCompact_closedBall
    (0 : FinInProof (Fin g)) n)).to_subtype
  have bound (a : ℝ) : |a - n * (⌊a / n⌋ : ℝ)| ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (a / n)).le valuePos_20.le
    have h₂ := mul_le_mul_of_nonneg_right (Int.floor_le (a / n)) valuePos_20.le
    rw [sub_mul, div_mul_cancel₀ _ valuePos_20.ne', one_mul] at h₁
    rw [div_mul_cancel₀ _ valuePos_20.ne'] at h₂
    rw [abs_le]
    constructor <;> linarith
  have : Finite (H ⧸ Λ.addSubgroupOf H) := by
    refine Finite.of_surjective
      (fun k : ((H : Set (FinInProof (Fin g))) ∩ Metric.closedBall 0 n : Set _) =>
        (QuotientAddGroup.mk (⟨k.1, k.2.1⟩ : H) : H ⧸ Λ.addSubgroupOf H)) fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let l : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => ⌊x.1.1 i / n⌋, fun i => ⌊x.1.2 i / n⌋)
    refine ⟨⟨x.1 - n • explicitBounds_2 l, H.sub_mem x.2 (le (lattice l)), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg valuePos_20.le).mpr fun i => ?_,
        (pi_norm_le_iff_of_nonneg valuePos_20.le).mpr fun i => ?_⟩
      · simpa [explicitBounds_2, l] using bound (x.1.1 i)
      · simpa [explicitBounds_2, l] using bound (x.1.2 i)
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using lattice l
  exact AddSubgroup.index_ne_zero_of_finite

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)} {T : FinInProof (Fin c) →ₗ[ℝ] FinInProof
    (Fin g)} {Λ : AddSubgroup (FinInProof (Fin g))}

private theorem linearIndependentGtSym {ι : Type} (y : ι → FinInProof (Fin g))
    (hy : ∀ i j, y i - y j ∈ addSubgroupInProof_15 Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => expInProof_3 (2 * explicitBounds (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => expInProof_3 (2 * explicitBounds (y i) l.toAdd.1)
      map_one' := by simp [explicitBounds, expInProof_3]
      map_mul' := fun l l' => by simp [explicitBoundsIdentity_5, mul_add, expIdentity_4] }
  suffices inj :
    Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl =>
    rEqK_2 (r := explicitBounds (y i - y j) l) ?_
  have e' : expInProof_3 (2 * explicitBounds (y i) l) = expInProof_3 (2 * explicitBounds (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e
      (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * explicitBounds (y i - y j) l : ℝ) : ℂ) + 2 * explicitBounds
    (y j) l = 2 * explicitBounds (y i) l := by
    rw [sub_eq_add_neg, explicitBoundsIdentity_3, explicitBoundsIdentity_8]
    push_cast
    ring
  exact mul_right_cancel₀ (expNeZero _) ((expIdentity_4 _ _).symm.trans
    ((congrArg expInProof_3 sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def basicOpenEqPresheaf (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ FinInProof (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • explicitBounds_2 l) fun l l' => by rw [addIdentity_14, smul_add]

private theorem nsmulAddMonoidHomInProof_3 (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem addSubgroupBound_8 (le : Λ ≤ addSubgroupInProof_7 g) :
    addSubgroupInProof_7 g ≤ addSubgroupInProof_15 Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, subIdentity_5 l l'⟩

private theorem addSubgroupEqPow (δ₀ : δ ≠ 0) (le : Λ ≤ addSubgroupInProof_7 g)
    (exponent : ∀ l, δ • explicitBounds_2 l ∈ Λ) :
    (addSubgroupInProof_7 g).relIndex (addSubgroupInProof_15 Λ) * ((addSubgroupInProof_15 Λ).comap (basicOpenEqPresheaf g δ)).index =
      δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : addSubgroupInProof_15 Λ ≤ (basicOpenEqPresheaf g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ :=
      xIdentity_33 (x := (δ : ℝ) • y) fun l =>
      (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [explicitBoundsIdentity_2, ← explicitBoundsIdentity, dotProductCommEq,
        Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (addSubgroupInProof_7 g).comap (basicOpenEqPresheaf g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, explicitBounds_2, Prod.ext_iff,
      funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← nsmulAddMonoidHomInProof_3, ← h₂,
    ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (addSubgroupBound_8 le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem cardLeAddSubgroup (h : IsSymmPosDefCondition Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0)
    (le : Λ ≤ addSubgroupInProof_7 g)
    (exponent : ∀ l, δ • explicitBounds_2 l ∈ Λ) {α : Type} [Fintype α] {F : α → FinInProof (Fin g) →
      ℂ} (differentiableAtGtTop : ∀ i, DifferentiableExpCondition Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, expDifferentiable q ((N : ℝ) • l) (F i) = F i)
      (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (addSubgroupInProof_7 g).relIndex (addSubgroupInProof_15 Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := addSubgroupEqPow δ₀ le exponent
  set D := (addSubgroupInProof_15 Λ).comap (basicOpenEqPresheaf g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → FinInProof (Fin g) := fun x => basicOpenEqPresheaf g δ x.out
  let G : (_ ⧸ D) × α → FinInProof (Fin g) → ℂ :=
    fun p => expDifferentiable q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have powIdentity_48 : ∀ p, ∀ l ∈ Λ, expDifferentiable q ((N : ℝ) • l) (G p) = expInProof_3
    (2 * explicitBounds (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [expIdentity_14, expIdentity_14, smul_smul, ← expIdentity_4,
      add_comm ((N : ℝ) • l), dotProductCommEq ((N : ℝ) • l), explicitBoundsIdentity,
      explicitBoundsIdentity_2]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, WittVectorMvPolynomialCondition (N * δ) Ω q (G p) := fun p => ⟨(differentiableAtGtTop p.2).expDifferentiable h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, powIdentity_48 p _ (exponent l),
      ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • explicitBounds_2 p.1.out from rfl, explicitBoundsIdentity,
        explicitBoundsIdentity_2, inv_mul_cancel_left₀ δ₁,
      subIdentity_5, Complex.ofReal_intCast, expEqOne_3,
        one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := linearIndependentGtSym (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 :=
      fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (expInProof_3 (q * explicitBounds ((N : ℝ) • l.1) a) * ·)
        (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, expInProof_3 (q * explicitBounds ((N : ℝ) • l.1) a) * G p
        (a + (N : ℝ) • l.1) = expInProof_3 (2 * explicitBounds (y p.1) l) * G p a :=
        fun p => congrFun (powIdentity_48 p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm (expInProof_3 _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
        mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, expDifferentiable, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (expNeZero _)
  have count := WittVectorMvPolynomialCondition.finrankLeNcard h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin,
    mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem addSubgroupDistinct (δ₀ : δ ≠ 0) (le : Λ ≤ addSubgroupInProof_7 g) (exponent : ∀ l,
    δ • explicitBounds_2 l ∈ Λ) :
    (addSubgroupInProof_7 g).relIndex (addSubgroupInProof_15 Λ) ≠ 0 ∧
      (addSubgroupInProof_7 g).relIndex (addSubgroupInProof_15 Λ) ^ 2 ≤ Λ.relIndex (addSubgroupInProof_15 Λ) := by
  have h₁ := left_ne_zero_of_mul ((addSubgroupEqPow δ₀ le exponent).trans_ne
    (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (addSubgroupInProof_7 g) ≠ 0 := by
    rw [addSubgroupInProof_7, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((nsmulAddMonoidHomInProof_3 g δ).trans_ne (pow_ne_zero _ δ₀))
      (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (addSubgroupBound_8 le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := addSubgroupInProof_7 g
  have χ := linearIndependentGtSym (Λ := L) (fun x : addSubgroupInProof_15 Λ ⧸ L.addSubgroupOf _ =>
    x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := xIdentity_33 fun l => (e _ ⟨l, rfl⟩).elim fun n e =>
      ⟨-n, by
      rw [dotProductCommEq, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : addSubgroupInProof_15 Λ ⧸ L.addSubgroupOf _)
    (z : L ⧸ Λ.addSubgroupOf L) =>
      expInProof_3 (2 * explicitBounds x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine expIdentity_9 n ?_
    rw [hm, AddSubgroup.coe_add, explicitBoundsIdentity_5,
      show explicitBounds x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex,
    AddSubgroup.index]
    using indep.fintype_card_le_finrank

end ExplicitAbelianVarieties

end
