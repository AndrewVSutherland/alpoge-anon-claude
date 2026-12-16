import P.ExplicitAbelianVarieties.ThetaFunctions.TEqZero

namespace ExplicitAbelianVarieties

open Matrix

theorem submatrixNeZero {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end ExplicitAbelianVarieties

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def DetIdentityCondition (Λ : AddSubgroup (FinInProof ν)) (b : FinInProof ν) : Prop :=
  ∀ l ∈ Λ, ∃ n : ℤ, explicitBounds b l = n

theorem xIdentity_33 {x : FinInProof ν} (h : ∀ l, ∃ n : ℤ,
    explicitBounds (explicitBounds_2 l) x = n) : ∃ l, x = explicitBounds_2 l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [explicitBounds, explicitBounds_2, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn
      (0, Pi.single i 1)
  · simpa [explicitBounds, explicitBounds_2, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem xMembership_14 {Λ : AddSubgroup (FinInProof ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = explicitBounds_2 l) {x : FinInProof ν}
    (h : ∀ b, DetIdentityCondition Λ b → ∃ n : ℤ, explicitBounds b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ :=
    xIdentity_33 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e =>
    ⟨_, e ▸ subIdentity_5 l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' explicitBounds_2 addIdentity_14)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) :
    (∃ n : ℤ, explicitBounds (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (explicitBounds_2 l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i,
      l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1,
      0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [explicitBounds, explicitBounds_2, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem smulSmulValuationInteger {Λ : AddSubgroup (FinInProof ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = explicitBounds_2 l) (b : FactorialCarrier ν 2) :
    DetIdentityCondition Λ ((16 : ℝ) • explicitBounds_4 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [valuationIntegerIdentity, smul_smul, explicitBoundsIdentity,
    subIdentity_5]
  generalize (valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem DetIdentityCondition.add {Λ : AddSubgroup (FinInProof ν)} {b b' : FinInProof ν} (h : DetIdentityCondition Λ b)
    (h' : DetIdentityCondition Λ b') : DetIdentityCondition Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [explicitBoundsIdentity_3, e, e', Int.cast_add]⟩

theorem subMembership_18 {Ω : Matrix ν ν ℂ} (h : IsSymmPosDefCondition Ω) {Λ : AddSubgroup (FinInProof ν)}
    (hΛ : ∀ y ∈ Λ, ∃ l, y = explicitBounds_2 l)
    {a a' : FinInProof ν} {c : ℂ} (k : ∀ t, DetIdentityCondition Λ ((16 : ℝ) • t) →
      expDifferentiable 1 t (expInProof_6 Ω) ((16 : ℝ) • a) = c * expDifferentiable 1 t (expInProof_6 Ω)
        ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : FinInProof ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.aEqAdd_2 (a := (8 : ℝ) • a) (a' :=
    (8 : ℝ) • a') (c := c)
    (funext fun b => by
      simpa only [subalgebraOpens_2, e, Pi.smul_apply,
        smul_eq_mul] using k _ (smulSmulValuationInteger hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + explicitBounds_2 ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, explicitBoundsEq]
    norm_num
  have key (t) (ht : DetIdentityCondition Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      expInProof_3 (-(explicitBounds (explicitBounds_2 ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * expInProof_3
        ((2 * explicitBounds t (explicitBounds_2 ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.subalgebraOpensNeZero even_two two_ne_zero
      ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + explicitBounds_4 b) (smul_add (16 : ℝ) t _ ▸ ht.add
      (smulSmulValuationInteger hΛ b))
    have h₂ : expDifferentiable 1 (t + explicitBounds_4 b) (expInProof_6 Ω) ((16 : ℝ) • a') ≠ 0 :=
      mul_ne_zero (expNeZero _) fun z => hb (by
      simp [subalgebraOpens_2, expDifferentiable, smul_smul, add_assoc, z])
    rw [e', expDifferentiableEqExp h, mul_left_inj' h₂] at h₁
    rw [← h₁, explicitBoundsIdentity_3, valuationIntegerIdentity,
      explicitBoundsIdentity _ _ (_⁻¹), explicitBoundsEq,
      explicitBoundsIdentity_2 (explicitBounds_2 _), subIdentity_5]
    generalize (valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (expIdentity_9 n ?_).symm
    push_cast
    ring
  refine xMembership_14 hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [explicitBounds]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (expNeZero _))] at h₁
  obtain ⟨n, hn⟩ := rEqK_2 (h₁.trans (by simp [explicitBounds, expInProof_3]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, explicitBoundsIdentity, explicitBoundsIdentity_2,
    inv_mul_cancel_left₀ (by norm_num)]

end ExplicitAbelianVarieties

end
