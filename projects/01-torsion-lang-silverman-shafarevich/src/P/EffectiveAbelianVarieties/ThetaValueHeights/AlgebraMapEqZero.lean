import P.EffectiveAbelianVarieties.ThetaValueHeights.FinrankBound
import P.EffectiveAbelianVarieties.ThetaValueHeights.ActionCover

namespace ExplicitAbelianVarieties.ThetaHeights.DepMatrixCondition

open ThetaCharacteristics.K ChartsAndUniformization Module

open private SubgroupRingAutMatrixActionData.aevalAevalEqEvalEval from P.EffectiveAbelianVarieties.ThetaValueHeights.FinrankBound

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {addSubgroupInProof_80 : AddSubgroup (ZmultiplesCarrier (Fin g))}
  {F F' : V (Fin g) → ℂ}

theorem latticeInProof_5 {q : ℕ} (h : ActionCondition Ω addSubgroupInProof_80 q F) (n : ℕ) : ActionCondition Ω addSubgroupInProof_80 (n * q) (F ^ n) := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => 1, differentiable_const 1, fun x => ?_⟩, fun l _ => funext fun x => ?_⟩
    · simp [SpanBoundArithmeticActionCondition.oneIdentity]
    · simp [algebraicIndependentEqZero, SpanBoundArithmeticActionCondition.oneIdentity]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem mulGt_65 {q : ℕ} (h : ActionCondition Ω addSubgroupInProof_80 q F) (c : ℂ) :
    ActionCondition Ω addSubgroupInProof_80 q fun a => c * F a :=
  (submoduleInProof_79 Ω addSubgroupInProof_80 q).smul_mem c h

theorem impPowApply {σ : RingAut ℂ} {u : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ addSubgroupInProof_80)} (c : ActionCondition_2 σ u F F')
    (n : ℕ) : ActionCondition_2 σ u (F ^ n) (F' ^ n) := fun a =>
  (c a).imp fun _ h => ⟨h.1, fun a' e => by rw [Pi.pow_apply, map_pow, h.2 a' e, Pi.pow_apply]⟩

theorem existsOneNeZeroNotForall (H : Subgroup (RingAut ℂ)) {L : Type} [Field L] (i : L →+* ℂ)
    (fix : ∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) {ι : Type} (v : ι → ℂ)
    (h : ∀ σ ∈ H, ∃ μ : ℂ, ∀ t, σ (v t) = μ * v t) : ∃ y, IdealSpanCondition i y v := by
  by_cases z : ∀ t, v t = 0
  · exact ⟨0, 1, one_ne_zero, funext fun t => by simp [z t]⟩
  obtain ⟨t₀, h₀⟩ := not_forall.1 z
  have mem (t : ι) : v t / v t₀ ∈ i.range := fix _ fun σ hσ => by
    obtain ⟨μ, hμ⟩ := h σ hσ
    have μ₀ : μ ≠ 0 := by
      rintro rfl
      exact h₀ ((map_eq_zero σ).1 (by rw [hμ, zero_mul]))
    rw [map_div₀, hμ, hμ, mul_div_mul_left _ _ μ₀]
  choose y hy using mem
  refine ⟨y, v t₀, h₀, funext fun t => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

theorem finiteDimensionalMembership (hΓ : Γ.index ≠ 0) (K : Subgroup Γ) (hK : K.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), ∀ {ι : Type} (v : ι → ℂ),
      (∀ σ ∈ K, ∃ μ : ℂ, ∀ t, σ.1 (v t) = μ * v t) → ∃ y, IdealSpanCondition i y v := by
  have : (K.map Γ.subtype).FiniteIndex := ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK hΓ⟩
  obtain ⟨L, hL, hN, -, i, -, fix, -⟩ :=
    rangeIdentity_41 (K.map Γ.subtype).normalCore Subgroup.FiniteIndex.index_ne_zero
  refine ⟨L, hL, hN, i, fun v hvImpl => existsOneNeZeroNotForall _ i fix v fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hσ)
  exact hvImpl τ hτ

theorem indexNeAction (X : SubgroupRingAutMatrixActionData g k Γ) (b : ZmultiplesCarrier (Fin g)) :
    ∃ S : Subgroup Γ, S.index ≠ 0 ∧ ∀ σ ∈ S, X.action σ (b : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = b := by
  obtain ⟨n, n₀, hn⟩ := X.nNeAddSubgroup b
  let : MulAction Γ (ZmultiplesCarrier (Fin g) ⧸ X.lattice) :=
    { smul σ y := X.action σ y
      one_smul y := congr($(map_one X.action) y)
      mul_smul σ τ y := congr($(map_mul X.action σ τ) y) }
  have fin : {y : ZmultiplesCarrier (Fin g) ⧸ X.lattice | n • y = 0}.Finite :=
    Set.finite_of_encard_le_coe (X.latticeLePow n₀)
  have sub : MulAction.orbit Γ (b : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ⊆ {y | n • y = 0} := by
    rintro _ ⟨σ, rfl⟩
    change n • X.action σ (b : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = 0
    rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hn, map_zero]
  refine ⟨MulAction.stabilizer Γ (b : ZmultiplesCarrier (Fin g) ⧸ X.lattice), ?_, fun σ hσ => hσ⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos (fin.subset sub)).2 ⟨_, MulAction.mem_orbit_self _⟩).ne'

theorem algebraMapEqZero_2 (X : SubgroupRingAutMatrixActionData g k Γ) {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.NeZeroEvenEvenActionData r F)
    (hG : X.NeZeroEvenEvenActionData s G) (ne : ∀ a, ∃ l, F l a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (β : ℂ), (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ a, X.ArithmeticAbelianHeightsCondition_2 a → (∃ x, IdealSpanCondition i x (F · a)) ∧ (∃ y, IdealSpanCondition i y (G · a)) ∧
        ∃ w, IdealSpanCondition i w (Sum.elim (fun l => F l a ^ s ^ 2) fun j => β * G j a ^ r ^ 2) := by
  obtain ⟨HF, hComapBound, hunitInProof_7⟩ := hF.comapBound
  obtain ⟨subgroupSubalgebra, hSubgroupSubalgebraComapBound, hHG⟩ := hG.comapBound
  have rs₀ : r * s ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  have hLatticeEqBy_10 (l : ι) : ActionCondition X.Ω X.lattice ((r * s) ^ 2) (F l ^ s ^ 2) := by
    rw [show (r * s) ^ 2 = s ^ 2 * r ^ 2 by ring]
    exact latticeInProof_5 (hF.form l) _
  have mvPolynomialInProof_139 (j : κ) : ActionCondition X.Ω X.lattice ((r * s) ^ 2) (G j ^ r ^ 2) := by
    rw [show (r * s) ^ 2 = r ^ 2 * s ^ 2 by ring]
    exact latticeInProof_5 (hG.form j) _
  have smul_pow (d : ℂ) (n : ℕ) (H : V (Fin g) → ℂ) : (d • H) ^ n = d ^ n • H ^ n :=
    funext fun x => by simp [mul_pow]
  obtain ⟨β, K, hK, hβ, key⟩ : ∃ (β : ℂ) (K : Subgroup Γ), K.index ≠ 0 ∧ (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ σ ∈ K, ∃ d d' : ℂ, (∀ l, ActionCondition_2 σ.1 (X.action σ) (F l) (d • F l)) ∧
        (∀ j, ActionCondition_2 σ.1 (X.action σ) (G j) (d' • G j)) ∧ σ.1 β * d' ^ r ^ 2 = β * d ^ s ^ 2 := by
    by_cases hz : ∀ j a, G j a = 0
    · refine ⟨0, HF ⊓ subgroupSubalgebra, Subgroup.index_inf_ne_zero hComapBound hSubgroupSubalgebraComapBound, Or.inr hz, fun σ hσ => ?_⟩
      obtain ⟨d, -, hd⟩ := hunitInProof_7 σ hσ.1
      obtain ⟨d', -, hd'⟩ := hHG σ hσ.2
      exact ⟨d, d', hd, hd', by simp⟩
    push Not at hz
    obtain ⟨j₀, a₀, h₀⟩ := hz
    obtain ⟨b, hb⟩ : ∃ b, G j₀ (existsEncArr b) ≠ 0 := by
      by_contra hb
      push Not at hb
      exact h₀ (congrFun (fEqZero X.pNeEval (hG.form j₀).1 hb) a₀)
    obtain ⟨l₁, hl₁⟩ := ne (existsEncArr b)
    obtain ⟨S, S₀, hS⟩ := indexNeAction X b
    refine ⟨F l₁ (existsEncArr b) ^ s ^ 2 / G j₀ (existsEncArr b) ^ r ^ 2, HF ⊓ subgroupSubalgebra ⊓ S,
      Subgroup.index_inf_ne_zero (Subgroup.index_inf_ne_zero hComapBound hSubgroupSubalgebraComapBound) S₀,
      Or.inl (div_ne_zero (pow_ne_zero _ hl₁) (pow_ne_zero _ hb)), fun σ hσ => ?_⟩
    obtain ⟨d, d₀, hd⟩ := hunitInProof_7 σ hσ.1.1
    obtain ⟨d', hFinrankEqCastPos, hd'⟩ := hHG σ hσ.1.2
    obtain ⟨c, c₀, hc⟩ := SubgroupRingAutMatrixActionData.aevalAevalEqEvalEval ((r * s) ^ 2) (hS σ hσ.2)
    have iooCarrier := hc _ _ ((submoduleInProof_79 _ _ _).smul_mem (d ^ s ^ 2) (hLatticeEqBy_10 l₁))
      (smul_pow d _ (F l₁) ▸ impPowApply (hd l₁) (s ^ 2))
    have hDLeG := hc _ _ ((submoduleInProof_79 _ _ _).smul_mem (d' ^ r ^ 2) (mvPolynomialInProof_139 j₀))
      (smul_pow d' _ (G j₀) ▸ impPowApply (hd' j₀) (r ^ 2))
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, map_pow] at iooCarrier hDLeG
    refine ⟨d, d', hd, hd', ?_⟩
    rw [map_div₀, map_pow, map_pow, iooCarrier, hDLeG]
    field_simp
  obtain ⟨L, hL, hN, i, hi⟩ := finiteDimensionalMembership hΓ K hK
  refine ⟨L, hL, hN, i, β, hβ, fun a ha => ⟨hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_⟩⟩
  · obtain ⟨d, -, hd, -, -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ r hF.ne_zero hF.even
    refine ⟨κ * d, fun l => ?_⟩
    rw [hκ _ _ (hF.form l) ((submoduleInProof_79 _ _ _).smul_mem d (hF.form l)) (hd l)]
    simp [mul_assoc]
  · obtain ⟨-, d', -, hd', -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ s hG.ne_zero hG.even
    refine ⟨κ * d', fun j => ?_⟩
    rw [hκ _ _ (hG.form j) ((submoduleInProof_79 _ _ _).smul_mem d' (hG.form j)) (hd' j)]
    simp [mul_assoc]
  · obtain ⟨d, d', hd, hd', eβ⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ (r * s) rs₀ (hF.even.mul_right s)
    refine ⟨κ * d ^ s ^ 2, ?_⟩
    rintro (l | j)
    · have e := hκ _ _ (hLatticeEqBy_10 l) ((submoduleInProof_79 _ _ _).smul_mem (d ^ s ^ 2) (hLatticeEqBy_10 l))
        (smul_pow d _ (F l) ▸ impPowApply (hd l) (s ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inl, e]
      ring
    · have e := hκ _ _ (mvPolynomialInProof_139 j) ((submoduleInProof_79 _ _ _).smul_mem (d' ^ r ^ 2) (mvPolynomialInProof_139 j))
        (smul_pow d' _ (G j) ▸ impPowApply (hd' j) (r ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inr, map_mul, e]
      linear_combination (κ * G j a ^ r ^ 2) * eβ

end ExplicitAbelianVarieties.ThetaHeights.DepMatrixCondition
