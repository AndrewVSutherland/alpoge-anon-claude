import P.SiegelThetaBounds.ThetaCharacteristics.StatementEqProofType2
import P.SiegelThetaBounds.ThetaCharacteristics.PowBoundOneBound
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8 SiegelModularVarieties.IntegralClosureBounds OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl matrixInProof_49)
open SiegelModularVarieties.InrInlCondition (oneIdentity_33)
variable {g r M : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
theorem existsValuationSubringValuation (j : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ a, v a ≤ 1 → j a ∈ O ∧ (O.valuation (j a) = 1 ↔ v a = 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp v.valuationSubring.subtype)
  exact ⟨O, fun a b => ⟨h ⟨a, b⟩, (O.valuation_eq_one_iff ⟨_, h ⟨a, b⟩⟩).symm.trans
    ((isUnit_map_iff ((j.comp v.valuationSubring.subtype).codRestrict O.toSubring h) ⟨a, b⟩).trans
      ((v.valuationSubring.valuation_eq_one_iff ⟨a, b⟩).trans v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm))⟩⟩

theorem matrixInProof_897 (l : ℕ) : matrixInProof_40 l (1 : matrixSymplecticGroup (g + r) ℤ) :=
  ⟨(submatrix_one _ injectiveMatrix_24).symm.subst
    (motive := (CoreCondition 32 · 1)) (colIdentityMemValuationSubring.coreCondition_2 _ _), by rw [transpose_one, one_mul, mul_one]; exact colIdentityMemValuationSubring.coreCondition_2 _ _,
    fun j => ⟨funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], fun i =>
      ⟨0, one_apply_ne ((e3Impl g r).injective.ne (a₂ := .inr (.inr j)) (by simp))⟩⟩⟩

theorem analyticAtPosEq (uniformPoints_3 : MvPolynomialCondition_4) (adjoinIffSubmodule : OddValuationSubringCondition) {l : ℕ} (lw : Lw g M) (M0 : 0 < M) (hl : Odd l) (valuationLeOne : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (j : L →+* ℂ) {c₀ : toLexInProof g M} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {u : LtImpl (g + r) → L}
    (hu : ∀ a, j (u a) = mulNotMemNonunits l c₀ T a) {x : elimAddCases g r M → L} (hx : ∀ c, j (x c) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) {σ : L → L}
    {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (s1 : s (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M) (s2 : s (matrixInProof_49 (2 * l) 1) = matrixInProof_49 (2 * l) 1)
    (f : ∀ c, σ (x c) = x c) (b : ∀ c, v (x c) ≤ 1) {Q : Finset (elimAddCases g r M)} (q : ExpConditionInlCondition Q) (t : ∀ c ∈ Q, v (x c) = 1)
    (e : ∀ a, submoduleInProof_39 l a → v (σ (u a) - u a) < 1) (a : LtImpl (g + r)) (ha : submoduleInProof_39 l a) : σ (u a) = u a := by
  have analyticAtInProof := hl.pos
  obtain ⟨O, hO⟩ := existsValuationSubringValuation v j
  obtain ⟨A, -, k, hk⟩ := uniformPoints_3 g r M lw s c₀ T hT T hT h0 s1 fun c => by rw [← hx, hs, f]
  obtain ⟨p, hk⟩ := hk l _ (by positivity) dvd_rfl
  obtain ⟨d, hd⟩ := lw.1
  have z : (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k) ^ (M * l) ^ 3 = 1 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← pow_mul, ThetaGaloisOrbits.mvPolynomialInProof_7, powEqMul_19, hd]
    exact (congrArg ex (by push_cast; field_simp; ring)).trans (ThetaGaloisAction.mulEqPow (8 * k * d * l ^ 3))
  have y := valuationLeOne (M * l) (by positivity)
  have := (adjoinIffSubmodule g r M l c₀ lw.1 hl T hT _ O 1 _ (by simpa using (hO _ y.le).2.2 y) (oneIdentity_27 _ (by positivity) z)
    ⟨fun c => hx c ▸ (hO _ (b c)).1, Q, q, fun c h => hx c ▸ (hO _ (b c)).2.2 (t c h)⟩ (matrixInProof_897 l) (p s2) fun a h => by
      have := hO _ (e a h).le
      rw [one_mulVec, ← hk, ← hu, hs, Valuation.map_sub_swap, ← map_sub]
      exact ((O.valuation_le_one_iff _).2 this.1).lt_of_ne fun x => (e a h).ne (this.2.1 x)).2 ⟨3, z⟩ a ha
  rw [one_mulVec, ← hk, ← hu, hs] at this
  exact (j.injective this).symm
end

theorem powBoundOneBound_3 (uniformPoints_3 : MvPolynomialCondition_4) (adjoinIffSubmodule : OddValuationSubringCondition) (hsuImpl : CharZeroIsAlgClosedCondition_28) (aut : F.SubfieldCountableCondition) : CharZeroIsAlgClosedCondition_37 := by
  intro g r M m n lw L _ _ _ I c₀ _ t S X Z T ξ ev N _ Y J 𝒮 Γ ρ G l D C hl ok O oneMemPow powBoundInProof oneBound ι ι' ne
  have M0 : 0 < M := (lw.2.1 g (.inl rfl)).elim fun _ h => h.elim fun _ h => h.1.maxIdentity.1
  obtain ⟨c, hsuImpl⟩ := hsuImpl g r M m n lw
  obtain ⟨z1Impl, z2Impl, -⟩ := hsuImpl L I c₀ _ t S X Z T ξ ev N G l D hl ok
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (submoduleMatrix_5 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K l T ξ →ₐ[submoduleMatrix_5 T] L, ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ b : G.K l T ξ, σ b = ι b := fun ι =>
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
  have mvPolynomialInProof : (2 * N) ^ X ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero D.mod.pos.ne')
  have valueNeZero_26 : ∀ a, submoduleInProof_39 l a → T 0 ^ X ^ c * G.U l a ∈ subringInProof_12 T ∧ T 0 ^ X ^ c * G.U' l a ∈ subringInProof_12 T := fun a h =>
    ⟨natDegreeBound _ _ mvPolynomialInProof (by rw [← mul_assoc]; push_cast; exact (z2Impl a h _ (.inr le_rfl)).1),
      natDegreeBound _ _ mvPolynomialInProof (by rw [← mul_assoc]; push_cast; exact (z2Impl a h _ (.inr le_rfl)).2)⟩
  have w : v (T 0 * mvPolynomialInProof_8 T J) = 1 := (hvImpl _).trans ((congrArg _ (fx _ _ (mul_mem (addMembership 0) (aevalMemAdjoin (submoduleMatrix_5 T) addMembership J)))).trans oneBound)
  have finsuppStrictBound := oneIdentity_33 v (le _ (aMembershipSubringMembershipMem T 0)) (le _ (aevalMemAdjoin (subringInProof_12 T) (aMembershipSubringMembershipMem T) J)) w
  by_contra! H
  have lt : ∀ e : ℕ, ∀ a ∈ Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | submoduleInProof_39 l a} ∪ G.U' l '' {a | submoduleInProof_39 l a},
      T 0 ^ e * a ∈ subringInProof_12 T → v (σ a - a) < 1 := fun e a h b => by
    have := (le _ (sub_mem (mvPolynomialInProof_5 σ _ b) b)).lt_of_ne fun x => H ⟨T 0 ^ e * a, mul_mem (pow_mem
      (IntermediateField.algebraMap_mem _ (⟨T 0, addMembership 0⟩ : submoduleMatrix_5 T)) e) (IntermediateField.subset_adjoin _ _ h)⟩ b (by
        rw [← h1, ← h2, ← hσ, ← map_sub, ← hvImpl]; exact x)
    rwa [map_mul, map_pow, fx σ _ (addMembership 0), ← mul_sub, map_mul, map_pow, finsuppStrictBound, one_pow, one_mul] at this
  have hSubmoduleMatrixEqPos : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, b1Impl, k, b2Impl⟩ := C.sep σ i e
    have x := lt 0 _ (.inl (.inl (.inl ⟨i, rfl⟩))) (mul_mem (pow_mem (aMembershipSubringMembershipMem T 0) 0) (hIsAlgebraicEqIsAlgebraicField i))
    exact x.ne (oneIdentity_33 v x.le (le b b1Impl) (by rw [b2Impl, map_pow, w, one_pow]))
  have toXInProof : Countable (submoduleMatrix_5 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have algebraMapInProof : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (submoduleMatrix_5 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, primrecGtUnpair⟩ : ∃ Q, ExpConditionInlCondition Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : elimAddCases g r M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        oneIdentity_33 v (le _ (hIsAlgebraicEqIsAlgebraicField _)) (le _ (mul_mem (hIsAlgebraicEqIsAlgebraicField χ) (prod_mem (t := Q.erase c) fun c _ => hIsAlgebraicEqIsAlgebraicField (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := oneIdentity_33 v (le _ (hIsAlgebraicEqIsAlgebraicField _)) (le _ (aevalMemAdjoin (subringInProof_12 T) hIsAlgebraicEqIsAlgebraicField P)) (hP ▸ finsuppStrictBound)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact oneIdentity_33 v (le _ (hIsAlgebraicEqIsAlgebraicField _)) (le _ (hIsAlgebraicEqIsAlgebraicField _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩, ok⟩ := ok
  obtain ⟨rtImpl, subIsSymm⟩ := ok l hl
  have hPrimeIdentity : ∀ k, σ (G.ζ l k) = G.ζ l k := fun k => by
    have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ l k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, rtImpl, map_one, matrixInProof_49, ← zpow_natCast, ← ThetaGaloisAction.powEqMul_4, ← ThetaGaloisAction.mulEqPow k]
      congr 1; push_cast; field_simp; ring)
    have r1 := oneIdentity_27 v n0 r
    have tendstoGtAtTop : G.ζ l k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq tendstoGtAtTop).1 (oneIdentity_17 v (valuationLeOne _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one tendstoGtAtTop, map_div₀, r1, div_one]
    exact lt 0 _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mul_mem (pow_mem (aMembershipSubringMembershipMem T 0) 0) (aMembership_6 (z1Impl k)))
  have s1 : s (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M := ackBound_2 ▸ (hs _).trans (congrArg G.j (hSubmoduleMatrixEqPos _))
  have s2 : s (matrixInProof_49 (2 * l) 1) = matrixInProof_49 (2 * l) 1 := rtImpl 1 ▸ (hs _).trans (congrArg G.j (hPrimeIdentity 1))
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  exacts [hSubmoduleMatrixEqPos i, hPrimeIdentity k, analyticAtPosEq v uniformPoints_3 adjoinIffSubmodule lw M0 hl valuationLeOne G.j a1 a3 (fun a => (subIsSymm a).1) (fun c => (ackBound_3 c).1) hs s1 s2 (fun _ => hSubmoduleMatrixEqPos _)
      (fun _ => le _ (hIsAlgebraicEqIsAlgebraicField _)) q u1 (fun a h => lt _ _ (.inl (.inr ⟨a, h, rfl⟩)) (valueNeZero_26 a h).1) a h,
    analyticAtPosEq v uniformPoints_3 adjoinIffSubmodule lw M0 hl valuationLeOne G.j a2 a4Impl (fun a => (subIsSymm a).2) (fun c => (ackBound_3 c).2) hs s1 s2 (fun _ => hSubmoduleMatrixEqPos _)
      (fun _ => le _ (hIsAlgebraicEqIsAlgebraicField _)) q primrecGtUnpair (fun a h => lt _ _ (.inr ⟨a, h, rfl⟩) (valueNeZero_26 a h).2) a h]

end OptimalSubvarieties.InrInlCondition
