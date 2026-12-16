import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr
import P.SiegelThetaBounds.ThetaCharacteristics.ValuationBound2
import P.SiegelThetaBounds.IntegralClosureBounds.IsIntegralElemSuccMul
import P.SiegelModularVarieties.LieNormalizers.DenseRangeDifferentiable
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.InrInlCondition
open Matrix Complex SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.hPowIdentity_8 SiegelModularVarieties.IntegralClosureBounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : LtImpl g → L}

theorem algebraicIndependentAlgebraMap_2 (l : ℕ) (hl : Odd l) (S : EvenAevalIdentityValuationData (2 * l) ζ u) (H : subgroupInProof_19 (2 * l) u) (valuationLeOne : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : SubgroupCondition l ζ)
    (G : ValuationCondition v l u) {A : matrixSymplecticGroup g ℤ} (hA : CoreCondition 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : LtImpl g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using valuationLeOne 2 two_ne_zero
  have analyticAtInProof : l ≠ 0 := hl.pos.ne'
  have c := evalBoundInProof_3 v l hl S H h2 (valuationLeOne l analyticAtInProof) P G (colIdentityMemValuationSubring.coreCondition_2 32 1) hA (oneIdentity_27 v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have isRelPrimeBind : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => isRelPrimeBind.mul_dvd (hA i j) (colIdentityMemValuationSubring.coreCondition_4 c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * aevalIdentity_2 (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, matrixIdentity_160 S, aevalIdentity_2, aevalIdentity_2, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := valuationCondition_2 v S H (Int.natCast_ne_zero.2 analyticAtInProof) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, mulOneMatrixIdentityEq S (b := 32 * l * aevalIdentity_2 (of B *ᵥ a) a)
    (2 * aevalIdentity_2 (of B *ᵥ a) m + 2 * aevalIdentity_2 (of B *ᵥ m) a + 4 * l * aevalIdentity_2 (of B *ᵥ m) m) (by
      simp only [aevalIdentity_2, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, oneIdentity_17 v (valuationLeOne (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', natAbsEqOne S, one_pow, one_mul]) x, one_mul]

theorem oneIdentity_33 {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem analyticAtPosEq (uniformPoints_3 : SubringSpanBoundCondition) (sys : MatrixSubmoduleCondition_2) {M l : ℕ} (lv : subringInProof g M) (hl : Odd l) (valuationLeOne : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : toLexInProof g M} {τ : Pt g} (hτ : τ ∈ pNeEval g) (h0 : spanBound M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = matrixInProof_49 (2 * l) k)
    (hu : ∀ a, j (u a) = detNeAlgebraMap l c₀ τ a) {x : toLexInProof g M → L} (hx : ∀ c, j (x c) = matrixIdentity_3 M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (toLexInProof g M)} (q : CardSubalgebraCondition T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : LtImpl g) : σ (u a) = u a := by
  have analyticAtInProof := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 analyticAtInProof.ne'
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := uniformPoints_3 g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have inlInr_2 : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ inlInr_2 (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine algebraicIndependentAlgebraMap_2 (ζ := ζ) v l hl (evenMapMul j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) valuationLeOne (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (colIdentityMemValuationSubring.coreCondition (mul_dvd_mul_left 2 lv.1)
      (colIdentityMemValuationSubring.coreCondition_3 (colIdentityMemValuationSubring.coreCondition_4 (mk.zModIdentity _ _ inlInr_2 (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, detNeAlgebraMap, div_eq_inv_mul] using mulGt_6 S.1 (spanBound M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := ThetaGaloisAction.aEqN ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, detNeAlgebraMap, matrixIdentity_3, submoduleInProof_74, spanBound]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← ThetaGaloisAction.powEqMul_4]
    exact (congrArg ex (by push_cast; field_simp)).trans (ThetaGaloisAction.mulEqPow k)
end

theorem powBoundOneBound_2 (uniformPoints_3 : SubringSpanBoundCondition) (sys : MatrixSubmoduleCondition_2) (hsuImpl : CharZeroIsAlgClosedCondition_23) (aut : F.SubfieldCountableCondition) : SubringCharZeroCondition_6 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O oneMemPow powBoundInProof oneBound ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, hsuImpl⟩ := hsuImpl g M m n lv.1 M0
  obtain ⟨z1Impl, z2Impl, -⟩ := hsuImpl L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (submoduleMatrix_5 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L, ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have addMembership : ∀ i, T i ∈ submoduleMatrix_5 T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ a ∈ submoduleMatrix_5 T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have mvPolynomialInProof_5 : ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ a ∈ subringInProof_12 T, σ a ∈ subringInProof_12 T := fun σ a => valuationSubringMemComapMem (σ : L →+* L) fun i => fx σ _ (addMembership i)
  obtain ⟨v, hvImpl⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ subringInProof_12 T, v a ≤ 1 := fun a h => (hvImpl a).trans_le ((O.valuation_le_one_iff _).2 (aMemO_2.1 (mvPolynomialInProof_5 σ₂ a h) O oneMemPow powBoundInProof))
  have natDegreeBound : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ subringInProof_15 T → a ∈ subringInProof_12 T := fun k a mvPolynomialInProof h => by
    have := mul_mem (subringMembership_4 T (k : ℚ)⁻¹) (aMembership_6 h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 mvPolynomialInProof)] at this
  have valuationLeOne : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k mvPolynomialInProof => oneIdentity_33 v (valuationEqOne_19 v k) (le _ (subringMembership_4 T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 mvPolynomialInProof), map_one])
  have hIsAlgebraicEqIsAlgebraicField : ∀ i, ξ i ∈ subringInProof_12 T := fun i => natDegreeBound N _ D.mod.pos.ne' (D.mod.hs i).1
  have mvPolynomialInProof : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have valueNeZero_26 : ∀ a, G.U a ∈ subringInProof_12 T ∧ G.U' a ∈ subringInProof_12 T := fun a =>
    ⟨natDegreeBound _ _ mvPolynomialInProof (by push_cast; exact (z2Impl a).1), natDegreeBound _ _ mvPolynomialInProof (by push_cast; exact (z2Impl a).2)⟩
  have w : v (T 0 * mvPolynomialInProof_8 T J) = 1 := (hvImpl _).trans ((congrArg _ (fx _ _ (mul_mem (addMembership 0) (aevalMemAdjoin (submoduleMatrix_5 T) addMembership J)))).trans oneBound)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ subringInProof_12 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (mvPolynomialInProof_5 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← hvImpl]; exact e)
  have hSubmoduleMatrixEqPos : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, b1Impl, k, b2Impl⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (hIsAlgebraicEqIsAlgebraicField i)
    exact x.ne (oneIdentity_33 v x.le (le b b1Impl) (by rw [b2Impl, map_pow, w, one_pow]))
  have toXInProof : Countable (submoduleMatrix_5 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have algebraMapInProof : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (submoduleMatrix_5 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, primrecGtUnpair⟩ : ∃ Q, CardSubalgebraCondition Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : toLexInProof g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        oneIdentity_33 v (le _ (hIsAlgebraicEqIsAlgebraicField _)) (le _ (mul_mem (hIsAlgebraicEqIsAlgebraicField χ) (prod_mem (t := Q.erase c) fun c _ => hIsAlgebraicEqIsAlgebraicField (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := oneIdentity_33 v (le _ (hIsAlgebraicEqIsAlgebraicField _)) (le _ (aevalMemAdjoin (subringInProof_12 T) hIsAlgebraicEqIsAlgebraicField P))
        (hP ▸ oneIdentity_33 v (le _ (aMembershipSubringMembershipMem T 0)) (le _ (aevalMemAdjoin (subringInProof_12 T) (aMembershipSubringMembershipMem T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact oneIdentity_33 v (le _ (hIsAlgebraicEqIsAlgebraicField _)) (le _ (hIsAlgebraicEqIsAlgebraicField _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact hSubmoduleMatrixEqPos i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, matrixInProof_49, ← zpow_natCast, ← ThetaGaloisAction.powEqMul_4, ← ThetaGaloisAction.mulEqPow k]
      congr 1; push_cast; field_simp; ring)
    have r1 := oneIdentity_27 v n0 r
    have tendstoGtAtTop : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq tendstoGtAtTop).1 (oneIdentity_17 v (valuationLeOne _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one tendstoGtAtTop, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (aMembership_6 (z1Impl k))
  · exact analyticAtPosEq v uniformPoints_3 sys lv hl valuationLeOne G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (ackBound_3 c).1) ackBound_2 hs (hSubmoduleMatrixEqPos _) (fun _ => hSubmoduleMatrixEqPos _)
      (fun a => le _ (valueNeZero_26 a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (valueNeZero_26 a).1) a
  · exact analyticAtPosEq v uniformPoints_3 sys lv hl valuationLeOne G.j a2 a4Impl ok.root (fun a => (ok.sys a).2) (fun c => (ackBound_3 c).2) ackBound_2 hs (hSubmoduleMatrixEqPos _) (fun _ => hSubmoduleMatrixEqPos _)
      (fun a => le _ (valueNeZero_26 a).2) q primrecGtUnpair (fun a => lt _ (.inr ⟨a, rfl⟩) (valueNeZero_26 a).2) a

end SiegelModularVarieties.InrInlCondition
