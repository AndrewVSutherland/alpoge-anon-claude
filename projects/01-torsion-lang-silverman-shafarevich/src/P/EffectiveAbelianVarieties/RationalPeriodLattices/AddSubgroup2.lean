import P.EffectiveAbelianVarieties.ComputableUniformBounds.FinrankLeNcard
import P.EffectiveAbelianVarieties.RationalPeriodLattices.RelIndexNeZero
import P.EffectiveAbelianVarieties.RationalPeriodLattices.AddSubgroupDistinct
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomialDistinct
import P.EffectiveAbelianVarieties.RationalPeriodLattices.MatrixEqLinearMap

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

noncomputable def addSubgroupInProof_33 (T : V (Fin c) →ₗ[ℝ] V (Fin g)) : AddSubgroup (V (Fin c)) :=
  (addSubgroupInProof_7 g).comap T.toAddMonoidHom

theorem addSubgroupIff_11 {a : V (Fin c)} : a ∈ addSubgroupInProof_33 T ↔ ∃ l, T a = weierstrassPIdentity l :=
  exists_congr fun _ => eq_comm

namespace MatrixLinearFormSymData

theorem addSubgroupBound_5 (h : MatrixLinearFormSymData Ω Ω' T) : addSubgroupInProof_33 T ≤ addSubgroupInProof_7 c := fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem addSubgroupIdentity_2 (h : MatrixLinearFormSymData Ω Ω' T) (he : MatrixLinearAdjointSymData Ω e) (δ₀ : δ ≠ 0)
    (mvPolynomialDistinct : ∀ l, ∃ l', δ • e (weierstrassPIdentity l) = weierstrassPIdentity l') (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • weierstrassPIdentity l ∈ addSubgroupInProof_33 T) ∧ ∀ b ∈ addSubgroupInProof_15 (addSubgroupInProof_33 T), ∃ l, T b = e (weierstrassPIdentity l) := by
  let D := ((addSubgroupInProof_7 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = weierstrassPIdentity l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (mvPolynomialDistinct l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : DetIdentityCondition D x) : δ • x ∈ addSubgroupInProof_33 T := by
    refine addSubgroupIff_11.2 (xIdentity_35 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • weierstrassPIdentity l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ, symIdentity_3] at hn
    rw [symIdentity_4, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, symIdentity, hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k => ⟨_, k ▸ symEqSub l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := xMembership_14 le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, symIdentity_3] at hn ⊢
    rw [symIdentity_4, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem isHomogeneousIffClosure (mvPowerSeriesPderiv : subringMvPolynomial Ω) (h : MatrixLinearFormSymData Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • weierstrassPIdentity l ∈ addSubgroupInProof_33 T) (L : (toLexInProof (Fin g) N → ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (denseInProof c N * (addSubgroupInProof_7 c).relIndex (addSubgroupInProof_15 (addSubgroupInProof_33 T))) ∧
      ∀ a, eval (L (valuationIdentity_4 N Ω (T a))) Q = 0 := by
  have J₀ := (addSubgroupDistinct δ₀ h.addSubgroupBound_5 exponent).1
  obtain ⟨R, hR, hi⟩ := ModelTranscendentalCondition.existsMvPolynomialIsHomogeneous (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (addSubgroupInProof_7 c).relIndex (addSubgroupInProof_15 (addSubgroupInProof_33 T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [denseInProof, mul_assoc]
  refine ModelTranscendentalCondition.qNeIsHomogeneous (fun a => L (valuationIdentity_4 N Ω (T a))) hR hi fun hi => ?_
  have form (u) := WittVectorMvPolynomialCondition.eval (N := N) (Ω := Ω) (x := fun a => L (valuationIdentity_4 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (valuationIdentity_4 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => valuationIdentity_4 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => WittVectorMvPolynomialCondition.add) WittVectorMvPolynomialCondition.aevalIff fun b _ =>
      (WittVectorMvPolynomialCondition.const _).mul (valuationIdentityGt mvPowerSeriesPderiv hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := cardLeAddSubgroup h.pNeEval hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.addSubgroupBound_5 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using OpensDifferentiableAtToMulData.inlMemInr h.pNeEval (α := Unit) (fun _ => mvPowerSeriesPderiv) (fun _ => (form u).differentiableAtGtTop)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := addSubgroupIff_11.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [algebraicIndependentEqZero, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem addSubgroupLeRelIndex (mvPowerSeriesPderiv : subringMvPolynomial Ω) (h : MatrixLinearFormSymData Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • weierstrassPIdentity l ∈ addSubgroupInProof_33 T) {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, WittVectorMvPolynomialCondition N Ω 1 F)
    {H : AddSubgroup (V (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S, F (T ((N : ℝ) • a)) = 0) (le : addSubgroupInProof_33 T ≤ H)
    (finite : (addSubgroupInProof_33 T).relIndex H ≠ 0) : (addSubgroupInProof_33 T).relIndex H ≤
      denseInProof c N * (addSubgroupInProof_7 c).relIndex (addSubgroupInProof_15 (addSubgroupInProof_33 T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ := h.valuationIdentityNeForm mvPowerSeriesPderiv hN N₀ δ₀ fun l => addSubgroupIff_11.1 (exponent l)
  obtain ⟨P, hP⟩ := h.pNeEval.algebraMapEqAeval
  let φ : V (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (mapsToIdentity Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = addSubgroupInProof_33 T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul, addSubgroupIff_11,
      smul_right_inj N₁]
  have gEqInl (z) : ∃ a, z = mapsToIdentity Ω' ((N : ℝ) • a) := ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (addSubgroupInProof_33 T).relIndex H = Nat.card (H.map φ) := ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.finrankLeNcard (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ valuationIdentity_4 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.isHomogeneousIffClosure mvPowerSeriesPderiv hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := gEqInl z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, mvPolynomialIdentity_5 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := gEqInl z
    obtain ⟨κ, infinitePlaceInProof, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right infinitePlaceInProof]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := mvPowerSeriesPderiv.isUnitGtElim hN N₀ (F := F) (by simpa using (hS F hF).differentiableAtGtTop) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ valuationIdentity_4 N Ω a := hs.trans (funext fun a => by simp [dotProduct, valuationIdentityEqIntermediate mvPowerSeriesPderiv])
    exact k s hF

end MatrixLinearFormSymData

theorem castNeZeroClosed : MatrixAddSubgroupCondition_3 := by
  intro g N Ω H S mvPowerSeriesPderiv hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (V (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).differentiableAtGtTop.continuousInProof continuous_const
  have period (l) : (N : ℝ) • weierstrassPIdentity l ∈ H := (hH _).2 fun F hF => by
    simpa [algebraicIndependentEqZero, valueNeZero, (hH _).1 H.zero_mem F hF] using congrFun ((hS F hF).period l) 0
  let W : Submodule ℝ (V (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v hvImpl t => (smul_smul t s v).symm ▸ hvImpl _ }
  obtain ⟨e, he, hW⟩ := existsApplySymmApplyRefl mvPowerSeriesPderiv W fun v hvImpl w hw t => (hH _).2 fun F hF =>
    OpensDifferentiableAtToMulData.valueEqZero_218 (hS F hF).differentiableAtGtTop hw (fun s => (hH _).1 (hvImpl s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (weierstrassPIdentity l - e (weierstrassPIdentity l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.mvPolynomialDistinct_2 fun K hK => by
    refine ((infiniteAcc (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v hvImpl => ((hW v).2 fun t => (hvImpl t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset ?_
    · simpa using (hvImpl 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have mvPolynomialDistinct (l) : ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (weierstrassPIdentity l) = weierstrassPIdentity l' := (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [addIdentity_8, symEq, symEq, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.fromBlocksIdentity_5.matrixEqLinearMap mvPowerSeriesPderiv δ₀ mvPolynomialDistinct
  obtain ⟨exponent, dual⟩ := hT.addSubgroupIdentity_2 he.fromBlocksIdentity_5 δ₀ mvPolynomialDistinct range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : addSubgroupInProof_33 T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := relIndexNeZero_2 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v hvImpl => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 := ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using hvImpl (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : sym v b = 0 := by rw [← hT.form, zero, symIdentity_4, symEqZero, neg_zero]
      ext i
      · simpa [sym] using form (0, Pi.single i 1)
      · simpa [sym] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.addSubgroupLeRelIndex mvPowerSeriesPderiv hN N₀ δ₀ exponent hS (H := H') (fun a => by rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := addSubgroupDistinct δ₀ hT.addSubgroupBound_5 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (addSubgroupInProof_33 T).relIndex H' ≤ denseInProof g N ^ 2 := by
    refine upper.trans ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold denseInProof
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ := addSubgroupIff_11.1 (nsmul_mem ((addSubgroupInProof_33 T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ), smul_comm (N : ℝ)]⟩

end ExplicitAbelianVarieties
