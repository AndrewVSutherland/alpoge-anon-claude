import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def placeInProof_14 (x : F) : (PlaceImpl k F → F) →ₗ[k] (PlaceImpl k F → F) where
  toFun α := fun P => x * α P
  map_add' α β := by funext P; simp [mul_add]
  map_smul' c α := by funext P; simp

private theorem placeEqMul (x : F) (α : PlaceImpl k F → F) :
    placeInProof_14 x α = fun P => x * α P := rfl

private theorem placeMembership_3 [IrreducibleSubmoduleCondition k F] (hM : PlaceValuationIdentityCondition_2) (hZImpl : PlaceValuationIdentityCondition_6) (x : F)
    {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace k F) : placeInProof_14 x α ∈ submodulePlace k F := by
  by_cases hx : x = 0
  · have h0 : placeInProof_14 x α = 0 := by funext P; simp [placeEqMul, hx]
    rw [h0]
    exact Submodule.zero_mem _
  have hle : submodulePlace k F ≤ (submodulePlace k F).comap (placeInProof_14 x) := by
    unfold submodulePlace
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    show {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 (x * β P)}.Finite
    have hβ' : {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 (β P)}.Finite := hβ
    refine ((hZImpl k F x hx).union hβ').subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hP
    have hx0 : P.oneLeFinrank 0 x := Or.inr (by omega)
    simpa using P.algebraMapInProof_3 hM hx0 h.2
  exact hle hα

private theorem placeMemAdd [IrreducibleSubmoduleCondition k F] (hM : PlaceValuationIdentityCondition_2) {x : F} {D E : EqnLocallyOpensToBaseData k F}
    (hx : ∀ P : PlaceImpl k F, P.oneLeFinrank (-(D P)) x) {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace_2 E) :
    placeInProof_14 x α ∈ submodulePlace_2 (D + E) := by
  have hle : submodulePlace_2 E ≤ (submodulePlace_2 (D + E)).comap (placeInProof_14 x) := by
    unfold submodulePlace_2
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    intro P
    have hβ' : P.oneLeFinrank (-(E P)) (β P) := hβ P
    refine P.leTransInProof ?_ (P.algebraMapInProof_3 hM (hx P) hβ')
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact hle hα

private theorem placeMemWittVector (x : F) {α : PlaceImpl k F → F} (hα : α ∈ wittVector_3 k F) :
    placeInProof_14 x α ∈ wittVector_3 k F := by
  simp only [wittVector_3, LinearMap.mem_range] at hα ⊢
  obtain ⟨f, rfl⟩ := hα
  exact ⟨x * f, by funext P; simp [placeEqMul]⟩

private theorem placeMemWittVector_2 [IrreducibleSubmoduleCondition k F] (hM : PlaceValuationIdentityCondition_2) {x : F} {D E : EqnLocallyOpensToBaseData k F}
    (hx : ∀ P : PlaceImpl k F, P.oneLeFinrank (-(D P)) x) {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace_2 E ⊔ wittVector_3 k F) :
    placeInProof_14 x α ∈ submodulePlace_2 (D + E) ⊔ wittVector_3 k F := by
  have hle : submodulePlace_2 E ⊔ wittVector_3 k F ≤ (submodulePlace_2 (D + E) ⊔ wittVector_3 k F).comap (placeInProof_14 x) :=
    sup_le (fun β hβ => Submodule.mem_sup_left (placeMemAdd hM hx hβ))
      (fun β hβ => Submodule.mem_sup_right (placeMemWittVector x hβ))
  exact hle hα

private noncomputable def conjIdentity [IrreducibleSubmoduleCondition k F] (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2)
    (lam : (PlaceImpl k F → F) →ₗ[k] k) (E B : EqnLocallyOpensToBaseData k F)
    (hlam : ∀ α ∈ submodulePlace_2 E ⊔ wittVector_3 k F, lam α = 0) :
    pImpl k (E + B) →ₗ[k] Module.Dual k (subringInProof_12 k (-B)) where
  toFun x := Submodule.liftQ _ (lam ∘ₗ placeInProof_14 (x : F) ∘ₗ (submodulePlace k F).subtype) (by
    intro β hβ
    rw [LinearMap.mem_ker]
    have h := placeMemWittVector_2 hM ((hI k F (E + B) x).mp x.2) (Submodule.mem_comap.mp hβ)
    rw [add_neg_cancel_right] at h
    exact hlam _ h)
  map_add' x y := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.coe_add, placeEqMul]
    rw [← map_add]
    congr 1
    funext P
    simp [add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, SetLike.val_smul, placeEqMul, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext P
    simp

private theorem conjIdentityEqLam [IrreducibleSubmoduleCondition k F] (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2)
    (lam : (PlaceImpl k F → F) →ₗ[k] k) (E B : EqnLocallyOpensToBaseData k F)
    (hlam : ∀ α ∈ submodulePlace_2 E ⊔ wittVector_3 k F, lam α = 0) (x : pImpl k (E + B)) (β : submodulePlace k F) :
    conjIdentity hI hM lam E B hlam x (Submodule.Quotient.mk β) = lam (placeInProof_14 (x : F) β) := rfl

private theorem injectiveConjIdentity [IrreducibleSubmoduleCondition k F] (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hZImpl : PlaceValuationIdentityCondition_6)
    (lam : (PlaceImpl k F → F) →ₗ[k] k) (E B : EqnLocallyOpensToBaseData k F)
    (hlam : ∀ α ∈ submodulePlace_2 E ⊔ wittVector_3 k F, lam α = 0) (hNeInProof : ∃ α ∈ submodulePlace k F, lam α ≠ 0) :
    Function.Injective (conjIdentity hI hM lam E B hlam) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  have hx0 : (x : F) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨α, hα, hLiftQApply⟩ := hNeInProof
  apply hLiftQApply
  have hβ : placeInProof_14 (x : F)⁻¹ α ∈ submodulePlace k F := placeMembership_3 hM hZImpl _ hα
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [conjIdentityEqLam, LinearMap.zero_apply] at h
  simpa [placeEqMul, mul_inv_cancel_left₀ hx0] using h

private theorem botIdentity_41 [IrreducibleSubmoduleCondition k F] (hI : PlaceCondition_2) (hZImpl : PlaceValuationIdentityCondition_6) (hD : ArithmeticCondition_127)
    {B : EqnLocallyOpensToBaseData k F} (hB : 0 < B.asIdealEqP) : pImpl k (-B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  rw [hI k F] at hf
  have hle : ∀ P : PlaceImpl k F, B P ≤ evalLePow k f P := by
    intro P
    rw [valuationIdentityIdentity_4 hZImpl h0]
    have h := (P.valuationIdentityIff h0).mp (hf P)
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    exact h
  have hnn : 0 ≤ (evalLePow k f - B).asIdealEqP := by
    unfold EqnLocallyOpensToBaseData.asIdealEqP
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      linarith [hle P]
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hD k F f h0] at hnn
  omega

theorem lamPlace : FinrankConditionPlaceCondition_3 := by
  intro hCardLeR _ _ hI hD hZImpl hM _ _ _ k F _ _ _ _ lam mu E E' hlam hmuImpl hNeInProof
  by_cases hMuNeZero : ∀ α ∈ submodulePlace k F, mu α = 0
  · refine ⟨0, fun α hα => ?_⟩
    have h0 : (fun P : PlaceImpl k F => (0 : F) * α P) = 0 := by funext P; simp
    rw [hMuNeZero α hα, h0, map_zero]
  push Not at hMuNeZero
  have hP : Nonempty (PlaceImpl k F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨α, _, hα0⟩ := hNeInProof
    apply hα0
    have h0 : α = 0 := funext fun P => (IsEmpty.false P).elim
    rw [h0, map_zero]
  obtain ⟨γ, hγ⟩ := hCardLeR k F
  set n : ℕ := (3 * γ - E.asIdealEqP - E'.asIdealEqP).toNat + 1 with hn
  have hn' : 3 * γ - E.asIdealEqP - E'.asIdealEqP ≤ ((3 * γ - E.asIdealEqP - E'.asIdealEqP).toNat : ℤ) := Int.self_le_toNat _
  set B : EqnLocallyOpensToBaseData k F := Finsupp.single (Classical.arbitrary (PlaceImpl k F)) (n : ℤ) with hBdefImpl
  have hAevalEqMulLeMulRight_2 : B.asIdealEqP = n := by
    unfold EqnLocallyOpensToBaseData.asIdealEqP
    rw [hBdefImpl, Finsupp.sum_single_index rfl]
  have hBotIdentityIdentity : pImpl k (-B) = ⊥ := botIdentity_41 hI hZImpl hD (by rw [hAevalEqMulLeMulRight_2]; omega)
  have : FiniteDimensional k (subringInProof_12 k (-B)) := (hγ (-B)).1
  have hd : (Module.finrank k (Module.Dual k (subringInProof_12 k (-B))) : ℤ) = n + γ - 1 := by
    rw [Subspace.dual_finrank_eq]
    have h := (hγ (-B)).2
    rw [hBotIdentityIdentity, finrank_bot, EqnLocallyOpensToBaseData.mapNegEq, hAevalEqMulLeMulRight_2] at h
    unfold finrankSubring at h
    push_cast at h
    omega
  have h1 : E.asIdealEqP + n + 1 - γ ≤ (Module.finrank k (pImpl k (E + B)) : ℤ) := by
    have h := (hγ (E + B)).2
    rw [EqnLocallyOpensToBaseData.mLeAdd, hAevalEqMulLeMulRight_2] at h
    have : (0 : ℤ) ≤ finrankSubring k (E + B) := Int.natCast_nonneg _
    omega
  have h2 : E'.asIdealEqP + n + 1 - γ ≤ (Module.finrank k (pImpl k (E' + B)) : ℤ) := by
    have h := (hγ (E' + B)).2
    rw [EqnLocallyOpensToBaseData.mLeAdd, hAevalEqMulLeMulRight_2] at h
    have : (0 : ℤ) ≤ finrankSubring k (E' + B) := Int.natCast_nonneg _
    omega
  have hi1 := injectiveConjIdentity hI hM hZImpl lam E B hlam hNeInProof
  have hi2Impl := injectiveConjIdentity hI hM hZImpl mu E' B hmuImpl hMuNeZero
  set s := LinearMap.range (conjIdentity hI hM lam E B hlam)
  set t := LinearMap.range (conjIdentity hI hM mu E' B hmuImpl)
  have hs : Module.finrank k s = Module.finrank k (pImpl k (E + B)) :=
    LinearMap.finrank_range_of_inj hi1
  have ht : Module.finrank k t = Module.finrank k (pImpl k (E' + B)) :=
    LinearMap.finrank_range_of_inj hi2Impl
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hsup : Module.finrank k ↥(s ⊔ t) ≤ Module.finrank k (Module.Dual k (subringInProof_12 k (-B))) :=
    Submodule.finrank_le _
  have hinf : s ⊓ t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    have hsum' : (Module.finrank k ↥(s ⊔ t) : ℤ) =
        Module.finrank k (pImpl k (E + B)) + Module.finrank k (pImpl k (E' + B)) := by
      rw [← hs, ← ht]
      exact_mod_cast hsum
    have hLeTransIdentity_33 : (Module.finrank k ↥(s ⊔ t) : ℤ) ≤ Module.finrank k (Module.Dual k (subringInProof_12 k (-B))) :=
      by exact_mod_cast hsup
    omega
  obtain ⟨v, hvImpl, hv0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := Submodule.mem_inf.mp hvImpl
  have hFactorialIdentity_4 : (x₂ : F) ≠ 0 := by
    intro h
    have : x₂ = 0 := Subtype.ext h
    rw [this, map_zero] at hx₂
    exact hv0Impl hx₂.symm
  refine ⟨x₁ / x₂, fun α hα => ?_⟩
  have hβ : placeInProof_14 (x₂ : F)⁻¹ α ∈ submodulePlace k F := placeMembership_3 hM hZImpl _ hα
  have h := LinearMap.congr_fun (hx₁.trans hx₂.symm) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [conjIdentityEqLam, conjIdentityEqLam] at h
  have e1 : placeInProof_14 (x₂ : F) (placeInProof_14 (x₂ : F)⁻¹ α) = α := by
    funext P
    simp [placeEqMul, mul_inv_cancel_left₀ hFactorialIdentity_4]
  have e2 : placeInProof_14 (x₁ : F) (placeInProof_14 (x₂ : F)⁻¹ α) = fun P => (x₁ : F) / x₂ * α P := by
    funext P
    simp only [placeEqMul]
    rw [div_eq_mul_inv, mul_assoc]
  rw [e1, e2] at h
  exact h.symm

end Arithmetic.FunctionFieldCurves
