import P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomialDistinct
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ActionQuotientAddGroup

namespace ExplicitAbelianVarieties.ThetaHeights.SubmoduleEvenCondition

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem zEqZero_16 {z : V (Fin g)} (h : ∀ y, sym y z = 0) : z = 0 := by
  have e := h (z.2, -z.1)
  simp only [sym, neg_dotProduct, sub_neg_eq_add] at e
  have h₁ : 0 ≤ z.1 ⬝ᵥ z.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ z.2 ⬝ᵥ z.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

theorem valueEqZero_129 (he : MatrixLinearAdjointSymData Ω e) {x : V (Fin g)} (h : ∀ y, sym (e y) x = 0) : e x = 0 :=
  zEqZero_16 fun y => by rw [← he.adjoint]; exact h y

theorem existsAddSubgroupZmultiples {v : ZmultiplesCarrier (Fin g)} (hvImpl : v ≠ 0) : ∃ s : ℚ, s • v ∉ submoduleInProof_19 (Fin g) := by
  by_contra! h
  apply hvImpl
  have mulMemOfReal : ∀ q : ℚ, (∀ s : ℚ, s * q ∈ AddSubgroup.zmultiples (1 : ℚ)) → q = 0 := fun q hq => by
    by_contra q₀
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq (2 * q)⁻¹)
    rw [zsmul_eq_mul, mul_one] at hz
    have : (z : ℚ) * 2 = 1 := by rw [hz]; field_simp
    have : z * 2 = 1 := by exact_mod_cast this
    omega
  ext i
  · exact mulMemOfReal _ fun s => (h s).1 i trivial
  · exact mulMemOfReal _ fun s => (h s).2 i trivial

theorem valueEqZero_117 (he : MatrixLinearAdjointSymData Ω e) {U : Submodule ℚ (ZmultiplesCarrier (Fin g))} (top : U ≠ ⊤)
    (hU : ∀ x, e x = x ↔ x ∈ Submodule.span ℝ (existsEncArr '' U)) :
    (∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (weierstrassPIdentity l) = weierstrassPIdentity l') ∧ ∃ u : ZmultiplesCarrier (Fin g), u ∉ submoduleInProof_19 (Fin g) ∧ e (existsEncArr u) = 0 := by
  classical
  have hSubmoduleIdentity_19 : ∀ u ∈ U, e (existsEncArr u) = existsEncArr u := fun u hu => (hU _).2 (Submodule.subset_span ⟨u, hu, rfl⟩)
  have supportIdentity : ∀ x, (∀ u ∈ U, sym (existsEncArr u) x = 0) → ∀ w ∈ Submodule.span ℝ (existsEncArr '' U), sym w x = 0 := by
    intro x hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact hx u hu
    | zero => simp [sym]
    | add a b _ _ ha hb => rw [SpanBoundArithmeticActionCondition.symIdentity_8, ha, hb, add_zero]
    | smul t a _ ha => rw [SpanBoundArithmeticActionCondition.symIdentity, ha, mul_zero]
  have kill : ∀ x, (∀ u ∈ U, sym (existsEncArr u) x = 0) → e x = 0 := fun x hx =>
    valueEqZero_129 he fun y => supportIdentity x hx _ ((hU _).1 (he.idempotent y))
  let B : LinearMap.BilinForm ℚ (ZmultiplesCarrier (Fin g)) := LinearMap.mk₂ ℚ subIsSymm addIdentity_307
    (fun c a b => by rw [mulIdentity_433, smul_eq_mul]) addIdentity_344 (fun c a b => by rw [mulIdentity_287, smul_eq_mul])
  have hB : ∀ a b, B a b = subIsSymm a b := fun _ _ => rfl
  have refl : B.IsRefl := fun a b hab => by rw [hB] at hab ⊢; rw [dotProductCommEq_2, hab, neg_zero]
  have zero : ∀ v : ZmultiplesCarrier (Fin g), (∀ u ∈ U, subIsSymm u v = 0) → e (existsEncArr v) = 0 := fun v hvImpl =>
    kill _ fun u hu => by rw [symIdentity_9, hvImpl u hu, Rat.cast_zero]
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx => Subtype.ext (injectiveInProof_33 (by
        show existsEncArr (x : ZmultiplesCarrier (Fin g)) = existsEncArr 0
        rw [valueEqZero_101, ← hSubmoduleIdentity_19 _ x.2]
        exact zero _ fun u hu => (hx ⟨u, hu⟩ : subIsSymm u x = 0))))
  have dec : ∀ a, ∃ b, e (existsEncArr a) = existsEncArr b := fun a => by
    obtain ⟨u, hu, v, hvImpl, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : a ∈ U ⊔ B.orthogonal U)
    exact ⟨u, by rw [addIdentity_32, map_add, hSubmoduleIdentity_19 u hu, zero v fun w hw =>
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hvImpl) w hw, add_zero]⟩
  have ne : B.orthogonal U ≠ ⊥ := fun h => top (by simpa [h] using hc.sup_eq_top)
  obtain ⟨v, hvImpl, v₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, hs⟩ := existsAddSubgroupZmultiples v₀
  refine ⟨?_, s • v, hs, by rw [actionEq_2, map_smul, zero v fun w hw =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 hvImpl) w hw, smul_zero]⟩
  have powNeZero : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (weierstrassPIdentity l) = weierstrassPIdentity l' := fun l => by
    obtain ⟨b, hb⟩ := dec (zmultiplesCarrier l)
    obtain ⟨n, n₀, hn⟩ := submoduleMembership_32 b
    obtain ⟨l', hl'⟩ := submoduleIff_14.1 hn
    exact ⟨n, n₀, l', by rw [← zmultiplesCarrierIdentity, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← actionEq, hl', zmultiplesCarrierIdentity]⟩
  choose n hn m hm using powNeZero
  obtain ⟨S, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ S, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (S : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, SpanBoundArithmeticActionCondition.symEq, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [SpanBoundArithmeticActionCondition.valueEqZero_40]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [SpanBoundArithmeticActionCondition.addIdentity_8, SpanBoundArithmeticActionCondition.addIdentity_8, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [SpanBoundArithmeticActionCondition.symEq, SpanBoundArithmeticActionCondition.symEq, map_smul, smul_comm, hk]⟩

end ExplicitAbelianVarieties.ThetaHeights.SubmoduleEvenCondition
