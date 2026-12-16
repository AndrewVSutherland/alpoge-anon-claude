import P.EffectiveAbelianVarieties.ThetaCharacteristics.ElimCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Inj
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ValuationIdentity

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module

noncomputable section
namespace ThetaConstants.repEqZero

variable {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem succInProof_4 {L : snocLast} {p q : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {γ : DualCondition L} (f : SubalgebraMatrixCondition ι q γ.1)
    (r : ℕ) : SubalgebraMatrixCondition ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := PadicAlgClRingAutTheory.surjectiveIffValuation ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := K.powIdentity_361 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

theorem powIdentity_576 {n : Type} [Fintype n] [DecidableEq n] {L : snocLast} [NumberField L] (Y : Ab L e ε n) {p : ℕ}
    [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 2)
    (u : ∀ γ : DualCondition L, SubalgebraMatrixCondition ι 1 γ.1 → ∀ j, quotientAddGroupMkSurjective Y.Φ γ (2 ^ j)) : ∃ (F : Type) (_ : Field F) (E : ℚ → F)
      (θ : ZmultiplesCarrier n → F), ThetaConstants.K.ratFuncSubmodule E θ ∧ (2 : F) ≠ 0 ∧ ElimCondition 2 θ ∧ ∀ (τ : DualCondition L) q, q ≠ 0 → SubalgebraMatrixCondition ι q τ.1 →
        quotientAddGroupMkSurjective Y.Φ τ (2 * 4 ^ 2) → ∀ a a' : ZmultiplesCarrier n, Y.Φ τ a = a' →
          ∃ c, ∀ b, ChartsAndUniformization.subIffIdeal 4 E θ a b ^ q = c * ChartsAndUniformization.subIffIdeal 4 E θ a' b := by
  have h := K.expPeriod Y.minpolyIdentity
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := PadicAlgClRingAutTheory.surjectiveIffValuation ι
  obtain ⟨a₀, -, m₀, valuationBound⟩ := submoduleDistinct_2 Y.avImpl Y.minpolyIdentity (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d))
    ι u
  have p₀ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  obtain ⟨ϑ, hθ⟩ : ∃ ϑ : ZmultiplesCarrier n → R, ∀ a, Y.θ a = Y.θ a₀ * ϑ a := ⟨fun a => ⟨Y.θ a / Y.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div, div_le_one p₀]; exact (valuationBound a).1)⟩, fun a => (mul_div_cancel₀ _ m₀).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ → R, ∀ s, ε s = w s := ⟨fun s => ⟨ε s, (hR _).2 (K.normEqOne_2 h s).le⟩, fun _ => rfl⟩
  have k := K.subtypeSubtypeInjectiveGt ρ h m₀ hw hθ
  have s : ElimCondition 2 fun a => ρ (ϑ a) := fun a => (valuationBound a).2.imp fun b o => ⟨o.1, fun z => by
    have := o.2
    rw [hθ (a + b), map_mul, norm_mul, mul_eq_left₀ p₀.ne'] at this
    exact ((hρ _).1 z).ne this⟩
  refine ⟨F, _, _, _, k, K.valueNeZero_121 (p := p) t, s, fun τ q q₀ f fx a a' v => ?_⟩
  obtain ⟨x, v₁, v₂⟩ : ∃ x : ZmultiplesCarrier n → toLexInProof n 4 → R,
      (∀ a b, ChartsAndUniformization.subIffIdeal 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, ChartsAndUniformization.subIffIdeal 4 ε Y.θ a b = Y.θ a₀ * x a b :=
    ⟨fun a b => w (subIsSymm (natDegreeEqEval b) (4 • a)) * ϑ (4 • a + natDegreeEqEval b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [ChartsAndUniformization.subIffIdeal, hw, hθ (4 • a + natDegreeEqEval b), mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := mulIdentity_133 Y fx v
  simp only [v₁]
  refine (K.cNePow_2 hR hρ q₀ f (κ := y * Y.θ a₀ / τ.1 (Y.θ a₀)) (fun b => ?_)
    (by simpa only [v₁] using K.subgroupInProof_4.valueNeZero_111 k s a) (by simpa only [v₁] using K.subgroupInProof_4.valueNeZero_111 k s a')).imp
    fun _ => And.right
  have := hy b
  rw [v₂, v₂, map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 m₀), mul_comm, this, mul_assoc]

end ThetaConstants.repEqZero
