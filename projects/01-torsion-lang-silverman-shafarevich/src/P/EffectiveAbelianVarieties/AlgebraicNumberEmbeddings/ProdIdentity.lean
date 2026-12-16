import P.EffectiveAbelianVarieties.AnalyticCones.ExistsAddMonoidEnd
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.ComplexTori.ABilinForm

namespace subgroupInProof_3.J

open Matrix AlgebraicNumberSetting ComplexTori ComplexTori.T ChartsAndUniformization ThetaCharacteristics.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : snocLast}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem existsAlgebraicNumbersSubmodule {j : V (Fin g) →+ A} {φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M) →* Module.End ℤ A} (h : ValuationMvPolynomialCondition Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset AlgebraicNumbers, ∀ σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : ZmultiplesCarrier (Fin g), n • a ∈ submoduleInProof_19 _ → φ σ (j (existsEncArr a)) = j (existsEncArr a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • weierstrassPIdentity l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [weierstrassPIdentity]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (addSubgroupIff.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := addSubgroupIff.1 (addSubgroupIffSubmodule_2.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (existsEncArr a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem ValuationMvPolynomialCondition.prodIdentity_3 [NumberField M] {j : V (Fin g) →+ A} {φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M) →* Module.End ℤ A}
    (h : ValuationMvPolynomialCondition Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : snocLast) (_ : NumberField M')
      (Φ : DualCondition M' →* AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ AlgebraicNumbersMatrixIntermediate e Ω c E θ ∧
      IsOpenIsConnectedCondition E θ Φ ∧ ∀ (γ : DualCondition M') (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : ZmultiplesCarrier (Fin g), φ σ (j (existsEncArr a)) = j (existsEncArr a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.castGtNeSec
  have k₁ := h.ker.1
  let π : ZmultiplesCarrier (Fin g) →+ A := j.comp (addMonoidHomMk g)
  have hπ : ∀ a, π a = j (existsEncArr a) := fun _ => rfl
  have isSymmInProof_35 : ∀ a b : ZmultiplesCarrier (Fin g), (sym (existsEncArr a) (existsEncArr b) : ℂ) = (subIsSymm a b : ℚ) := fun a b => by
    simp [sym, subIsSymm, existsEncArr, dotProduct]
  have key : ∀ σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ submoduleInProof_19 _ → φ σ (π b) = π b) →
      ∃ (U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)) (d : ℂ), (∀ l ∈ submoduleInProof_19 _, U l ∈ submoduleInProof_19 _) ∧
        (∀ a, K • a ∈ submoduleInProof_19 _ → σ.1 (intermediateFieldInProof Ω (existsEncArr a)) = d * intermediateFieldInProof Ω (existsEncArr a)) ∧ ∀ a, n • a ∈ submoduleInProof_19 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (intermediateFieldInProof Ω (existsEncArr a)) = d * intermediateFieldInProof Ω (existsEncArr (U a)) ∧
            ∀ b, n • b ∈ submoduleInProof_19 _ → σ.1 (ex (subIsSymm a b)) = ex (subIsSymm (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, lamSubmodule⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := submoduleMembership_37 u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ submoduleInProof_19 _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (lamSubmodule _ (addSubgroupIffSubmodule_2.2 ha)).1]
    have up : ∀ {c : ℕ} {a : ZmultiplesCarrier (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ submoduleInProof_19 _ →
        (n * (2 * K ^ 2)) • a ∈ submoduleInProof_19 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (lamSubmodule _ (addSubgroupIffSubmodule_2.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(lamSubmodule _ (addSubgroupIffSubmodule_2.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        intermediateFieldIdentity_19 h.sg K0 (fun b hb => ?_) ha]
      refine addSubgroupIffSubmodule.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← isSymmInProof_35, ← isSymmInProof_35, v₁, v₁]
      exact (lamSubmodule _ (addSubgroupIffSubmodule_2.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (addSubgroupIffSubmodule_2.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
      obtain ⟨S, hS⟩ := existsAlgebraicNumbersSubmodule h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, x2Impl⟩ := denseIsRat.exists_mem_open (isOpen_ne_fun h.sg.differentiableAtGtTop.continuousInProof
    continuous_const) (Function.ne_iff.1 h.sg.intermediateFieldNeZero_2)
  obtain ⟨a₀, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 x1
  replace x2Impl : intermediateFieldInProof Ω (existsEncArr a₀) ≠ 0 := x2Impl
  obtain ⟨n₀, n0, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a₀
  choose θ hθ using fun a : ZmultiplesCarrier (Fin g) => xMemRange_3 e (x := intermediateFieldInProof Ω (existsEncArr a) / intermediateFieldInProof Ω (existsEncArr a₀)) fun σ hσ => by
    obtain ⟨k, mvPolynomialInProof, hk⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    let σ' : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero mvPolynomialInProof n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have k1Impl : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have k2Impl : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 x2Impl (by rw [k2Impl, c, zero_mul])
    rw [map_div₀, k1Impl, k2Impl, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => xMemRange e (x := ex t)
    (let _ := e.toAlgebra; (SpanBoundArithmeticActionCondition.isAlgebraicInProof_12 t).tower_top AlgebraicNumbers)
  obtain ⟨S, hS⟩ := existsAlgebraicNumbersSubmodule h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset AlgebraicNumbers) : Set AlgebraicNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : snocLast) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset AlgebraicNumbers) : Set AlgebraicNumbers), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : DualCondition M' => show ∃ σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := existsRingAut_2 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : AlgebraicNumberSetting.submoduleMatrix_2 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : DualCondition M') (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_5 E θ γ.1 N U ∧
      ∀ a : ZmultiplesCarrier (Fin g), N • a ∈ submoduleInProof_19 _ → φ (s γ) (π a) = π (U a) := fun γ N inlInr_2 => by
    obtain ⟨U, d, u₁, lamSubmodule, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 inlInr_2
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 x2Impl (by rw [lamSubmodule a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, lamSubmodule a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : DualCondition M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ submoduleInProof_19 _ → a' ∈ submoduleInProof_19 _) := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨U, u1, primrecGtUnpair⟩ := lw γ N inlInr_2
    exact ⟨U a, primrecGtUnpair a hN, u1.1 a⟩
  let α : DualCondition M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd_4 (L := submoduleInProof_19 (Fin g)) π.rangeRestrict
    (fun a ha => addSubgroupIffSubmodule.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : ZmultiplesCarrier (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, x2Impl, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ x2Impl]⟩, ⟨fun γ N inlInr_2 => (lw γ N inlInr_2).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N inlInr_2 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, hZImpl⟩ := existsAlgebraicNumbersSubmodule h inlInr_2
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (hZImpl _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end subgroupInProof_3.J
