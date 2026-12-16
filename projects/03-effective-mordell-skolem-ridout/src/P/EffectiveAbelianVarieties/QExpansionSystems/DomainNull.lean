import P.EffectiveAbelianVarieties.QExpansionSystems.ToAffinePoint
import P.EffectiveAbelianVarieties.QExpansionSystems.DegreeMvPowerSeriesConditionCongr

namespace QExpansionSystems

section
variable {α β : Type} {k n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ}

theorem DomainCases.pow (h : DomainCases k n F) (e : ℕ) : DomainCases k (n * e) fun x z => F x z ^ e := by
  induction e with
  | zero => simpa using DomainCases.one
  | succ e ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

theorem DomainCases.powGt_7 (a : α) (e : ℕ) : DomainCases k e fun x (_ : β → ℂ) => x a ^ e := by
  simpa only [one_mul] using (DomainCases.left (k := k) (β := β) a).pow e

theorem DomainCases.inlMemInr {γ : Type} [Fintype γ] (χ : γ → α) :
    DomainCases k (Fintype.card γ) fun x (_ : β → ℂ) => ∏ c, x (χ c) := by
  classical
  have key (s : Finset γ) : DomainCases k s.card fun x (_ : β → ℂ) => ∏ c ∈ s, x (χ c) := by
    induction s using Finset.induction_on with
    | empty => simpa using DomainCases.one
    | insert c s hc ih =>
      simpa only [Finset.prod_insert hc, Finset.card_insert_of_notMem hc, add_comm] using (DomainCases.left (χ c)).mul ih
  exact key Finset.univ

theorem DomainCases.smul (h : DomainCases k n F) (c : ℂ) (x : α → ℂ) (z : β → ℂ) :
    F (c • x) (c ^ k • z) = c ^ n * F x z := by
  induction h with
  | one => simp
  | left a => simp
  | right b => simp
  | mul _ _ hF hG =>
    simp only [hF, hG]
    ring

theorem DomainCases.normLeOfComplex (h : DomainCases k n F) (C : ℝ) :
    ∃ D : ℝ, ∀ x z, (∀ a, ‖x a‖ ≤ C) → (∀ b, ‖z b‖ ≤ C) → ‖F x z‖ ≤ D := by
  induction h with
  | one => exact ⟨1, fun _ _ _ _ => norm_one.le⟩
  | left a => exact ⟨C, fun _ _ hx _ => hx a⟩
  | right b => exact ⟨C, fun _ _ _ hz => hz b⟩
  | mul _ _ hF hG =>
    obtain ⟨D, hD⟩ := hF
    obtain ⟨E, hE⟩ := hG
    exact ⟨D * E, fun x z hx hz => norm_mul_le_of_le (hD x z hx hz) (hE x z hx hz)⟩

end

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype S] {k : ℕ} (X : DomainReducedNullDomainData σ α β S k)

omit [Fintype S] in
theorem DomainReducedNullDomainData.domainGtNull {n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ} (h : DomainCases k n F) (s : S) :
    ∃ B, DegreeMvPowerSeriesCondition X.domain B fun ξ => F (X.null s ξ) (X.form s ξ) := by
  induction h with
  | one => exact ⟨0, DegreeMvPowerSeriesCondition.const IsOfFinOrder.one⟩
  | left a => exact X.nullGt s a
  | right b => exact X.cardGt_4 s b
  | mul _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨_, hA.mul hB⟩

theorem DomainReducedNullDomainData.systemEqDomain {ι : Type} [Fintype ι] {n : ℕ} {F : ι → (α → ℂ) → (β → ℂ) → ℂ}
    (hF : ∀ i, DomainCases k n (F i)) (pure : ∀ a, ∃ i, ∀ x z, F i x z = x a ^ n) (A : ℕ) :
    ∃ B, A ≤ B ∧ ∃ Y : System σ ι S B, Y.domain = X.domain ∧ Y.reduced = X.reduced ∧
      ∀ s ξ i, Y.value s ξ i = F i (X.null s ξ) (X.form s ξ) := by
  obtain ⟨R, C, U, sub, dom, shift, bound⟩ := X.upper
  choose E hE using fun p : S × ι => X.domainGtNull (hF p.2) p.1
  choose D hD using fun i => (hF i).normLeOfComplex C
  obtain ⟨E₀, distInProof_12⟩ := Finite.exists_le E
  obtain ⟨D₀, hFactorialIdentity⟩ := Finite.exists_le D
  obtain ⟨N, hN⟩ := exists_nat_ge (2 ^ n * D₀)
  have scale {s s' : S} {ξ finiteIndexInProof : σ → ℂ} {c : ℂ} (h : X.null s ξ = c • X.null s' finiteIndexInProof)
      (h' : X.form s ξ = c ^ k • X.form s' finiteIndexInProof) :
      (fun i => F i (X.null s ξ) (X.form s ξ)) = c ^ n • fun i => F i (X.null s' finiteIndexInProof) (X.form s' finiteIndexInProof) :=
    funext fun i => by rw [h, h', (hF i).smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨B, hB⟩ : ∃ B, B = A + R + N + E₀ + Fintype.card σ + Fintype.card S + 1 := ⟨_, rfl⟩
  refine ⟨B, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := fun s ξ i => F i (X.null s ξ) (X.form s ξ)
      pos := by omega
      cardLePow_3 := by omega
      cardBound_10 := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      hReducedSubsetDomain := X.hReducedSubsetDomain
      lamMemIcc := X.lamMemIcc
      domainGtNull := fun s i => (hE (s, i)).mono ((distInProof_12 _).trans (by omega))
      conjugate := fun s s' ξ hξ => ?_
      reduce := fun s ξ hξ => ?_
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, fun _ _ _ => rfl⟩
  · obtain ⟨finiteIndexInProof, hAevalIffEval, c, c₀, h, h'⟩ := X.conjugate s s' ξ hξ
    exact ⟨finiteIndexInProof, hAevalIffEval, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  · obtain ⟨s', finiteIndexInProof, hAevalIffEval, c, c₀, h, h'⟩ := X.reduce s ξ hξ
    exact ⟨s', finiteIndexInProof, hAevalIffEval, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  have mem := shift ξ hξ B (by omega) t ht
  refine ⟨dom mem, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  obtain ⟨a, ha⟩ := X.lower s ξ hξ
  obtain ⟨j, hj⟩ := pure a
  have low : (1 / 2 : ℝ) ^ n ≤ ‖fun i => F i (X.null s ξ) (X.form s ξ)‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ j)
    rw [hj, norm_pow]
    gcongr
  have size : (N : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  calc _ ≤ D₀ := (hD i _ _ (bound s _ mem).1 (bound s _ mem).2).trans (hFactorialIdentity i)
    _ = 2 ^ n * D₀ * (1 / 2) ^ n := by rw [mul_right_comm, ← mul_pow]; simp
    _ ≤ B * (1 / 2) ^ n := by gcongr; exact hN.trans size
    _ ≤ _ := by gcongr

end QExpansionSystems
