import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NsmulMemExistsMemIcoZpow
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.EvalGtIdentity
import P.EffectiveAbelianVarieties.AnalyticCones.ZMemRange
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClEqOne

namespace subgroupInProof_3

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : snocLast} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers}
  {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ZmultiplesCarrier n)} {R : Finset (ZmultiplesCarrier n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def quotientAddGroupMkSurjective (Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)) (g : DualCondition M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem subMemSubmodule_5 (h : AlgebraicNumbersAddMonoidEndData E θ Φ) (g : DualCondition M) {N : ℕ} (hN : N ≠ 0) : ∃ U, SubmoduleCondition_5 E θ g.1 N U ∧
    (∀ a : ZmultiplesCarrier n, N • a ∈ submoduleInProof_19 n → Φ g a = U a) ∧
      ∀ A, A ∣ N → quotientAddGroupMkSurjective Φ g A → ∀ a, A • a ∈ submoduleInProof_19 n → U a - a ∈ submoduleInProof_19 n := by
  obtain ⟨U, u1, primrecGtUnpair⟩ := h.law g N hN
  refine ⟨U, u1, primrecGtUnpair, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← primrecGtUnpair a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem submoduleMembership_29 {A B : ℕ} (h : A ∣ B) {a : ZmultiplesCarrier n} (ha : A • a ∈ submoduleInProof_19 n) : B • a ∈ submoduleInProof_19 n :=
  ExistsMemIcoZpowMemISupOfDirectedTheory.maxBound h ha

theorem wittVectorAddIdentityEq (h : AlgebraicNumbersAddMonoidEndData E θ Φ) {g : DualCondition M} {m : ℕ} (hm : m ≠ 0) (f : quotientAddGroupMkSurjective Φ g (2 * m ^ 2))
    {a : ZmultiplesCarrier n} (ha : m • a ∈ submoduleInProof_19 n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, wittVector⟩ := subMemSubmodule_5 h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := addIdentity_110 (h.matrixInProof_21 2 le_rfl) hm (wittVector _ dvd_rfl f) ha
  rw [(u1.2 a (submoduleMembership_29 ⟨2 * m, by ring⟩ ha)).1, y2, (h.matrixInProof_21 2 le_rfl).mapsToIdentity _ _ y1Impl, hRLeY, one_mul]

theorem isCoprimeIffCoprimePowRight_2 {g : DualCondition M} {A : ℕ} (hA : A ≠ 0) (h₁ : quotientAddGroupMkSurjective Φ g A)
    (h₂ : ∀ j, quotientAddGroupMkSurjective Φ g (2 ^ j)) (j : ℕ) : quotientAddGroupMkSurjective Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.GcdPosOfPosLeftGcdDvdLeftTheory.zMemRange (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem existsNumberFieldFinrankBound (h : AlgebraicNumbersAddMonoidEndData E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : snocLast) (_ : NumberField K) (le : M ≤ K),
    ∀ g : DualCondition K, quotientAddGroupMkSurjective Φ (finrankBound le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem submoduleDistinct_2 (h : AlgebraicNumbersAddMonoidEndData E θ Φ) (k : AlgebraicNumbersMatrixIntermediate e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : AlgebraicNumbers →+* PadicAlgCl l) (u : ∀ g : DualCondition M, SubalgebraMatrixCondition ι 1 g.1 → ∀ j, quotientAddGroupMkSurjective Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ submoduleInProof_19 n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ submoduleInProof_19 n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, valuationBound⟩ := (ringHomOneNeZeroGt (h.matrixInProof_21 2 le_rfl) ι).valueEqZero_7 le_rfl (padicAlgClEqOne h2)
    (mulNeZeroTwoNeZeroGt_2 k.sg le_rfl e k.polynomialMvPolynomial ι) fun N inlInr_2 => by
      obtain ⟨K, _, le, hK⟩ := existsNumberFieldFinrankBound h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, realInProof_37, hρ⟩ := PadicAlgClRingAutTheory.metricStrictBound ι K
      refine ⟨ρ, realInProof_37, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := PadicAlgClNormedFieldTheory.intermediateFieldInProof_22 K l ι (θ a) fun g hg =>
        wittVectorAddIdentityEq h (g := finrankBound le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact isCoprimeIffCoprimePowRight_2 (by positivity) (hK g) (u _ hg) _) ha
      by_cases finsuppStrictBound : w = 0
      · left
        simpa [finsuppStrictBound] using hw
      · exact Or.inr (hw ▸ hρ w finsuppStrictBound)
  obtain ⟨b, b1Impl, b2Impl⟩ := (valuationBound 0).2
  rw [zero_add] at b2Impl
  refine ⟨b, b1Impl, fun d => z0 (norm_eq_zero.1 (by rw [← b2Impl, d, map_zero, norm_zero])), ?_⟩
  rwa [b2Impl]

end subgroupInProof_3
