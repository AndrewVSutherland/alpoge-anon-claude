import P.EffectiveAbelianVarieties.ThetaCharacteristics.PowIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FourNeZeroDenNz

namespace ExplicitAbelianVarieties

open Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting ChartsAndUniformization.AddSubAssocZsmulOneTheory Polynomial ThetaConstants ThetaConstants.K ThetaConstants.K.subgroupInProof_4

theorem surjectiveEqCone {L : snocLast} [NumberField L] {e E g} (X : Ab L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (hRDivisibility : 8 ∣ r) (u : TwoFamGenSymData ε fun b : toLexInProof (Fin g) r => X.θ (natDegreeEqEval b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : ZmultiplesCarrier (Fin g) → F), ratFuncSubmodule E' θ' ∧
      ElimCondition 2 θ' ∧ IsPrimitiveRootCondition E' ∧ ∀ τ q, q ≠ 0 → SubalgebraMatrixCondition ε q τ.1 → quotientAddGroupMkSurjective X.Φ τ 32 → ∀ a a' : ZmultiplesCarrier (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, subIffIdeal 4 E' θ' a b ^ q = c * subIffIdeal 4 E' θ' a' b := by
  have h := expPeriod X.minpolyIdentity
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := PadicAlgClRingAutTheory.surjectiveIffValuation ε
  obtain ⟨m, ϑ, m0, hθ, mulIdentity_5⟩ := mulDistinct_7 hR hρ t h hRDivisibility r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (normEqOne_2 h s).le⟩
  have k := subtypeSubtypeInjectiveGt ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := valueNeZero_121 (F := F) t
  have s := k.aevalIdentity_2 t' hRDivisibility r₀ mulIdentity_5
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : ratFuncSubmodule (fun s => ε (E s)) fun a => ε (ϑ a) := subtypeSubtypeInjectiveGt (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : toLexInProof (Fin g) 4, ε (ϑ (a + natDegreeEqEval b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (X.minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) four_ne_zero (existsEncArr ((4 : ℚ)⁻¹ • a)))
    rw [lab_2.inlIdentityEqMul X.minpolyIdentity, subIffIdeal, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := elimCondition_8 k t' s fun a => by
    obtain ⟨b, o⟩ := normEqOne_11 k' two (normEqOne_2 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.minpolyIdentity.ex, ThetaCharacteristics.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : ZmultiplesCarrier (Fin g) → toLexInProof (Fin g) 4 → R,
      (∀ a b, subIffIdeal 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, subIffIdeal 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (subIsSymm (natDegreeEqEval b) (4 • a)) * ϑ (4 • a + natDegreeEqEval b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [subIffIdeal, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := repEqZero.mulIdentity_133 X fx u
  simp only [v]
  refine (cNePow_2 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by simpa only [v] using valueNeZero_111 k s' a)
    (by simpa only [v] using valueNeZero_111 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : snocLast} [NumberField L] {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {g p : ℕ} (X : Ab L e E (Fin g)) [Fact p.Prime]
  {ε : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hRDivisibility : 8 ∣ r)
include t r₀ hRDivisibility

theorem primQuotientAddGroup (u : TwoFamGenSymData ε fun b : toLexInProof (Fin g) r => X.θ (natDegreeEqEval b)) {τ} (f : SubalgebraMatrixCondition ε 1 τ.1)
    (fx : quotientAddGroupMkSurjective X.Φ τ 32) {N} (n : ¬ p ∣ N) : quotientAddGroupMkSurjective X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := surjectiveEqCone X t r₀ hRDivisibility u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (subgroupInProof_4.inj h (valueNeZero_121 t) s prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b => (pow_one _).symm.trans (w b))).symm

theorem minpolyIdentityPrimeDvdPrimeIffEqGt (u : ∀ τ : DualCondition L, SubalgebraMatrixCondition ε 1 τ.1 → ∀ j, quotientAddGroupMkSurjective X.Φ τ (2 ^ j)) :
    TwoFamGenSymData ε fun b : toLexInProof (Fin g) r => X.θ (natDegreeEqEval b) := fun c => by
  obtain ⟨a, -, z, m⟩ := submoduleDistinct_2 X.avImpl X.minpolyIdentity (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (natDegreeEqEval c)).2
  obtain ⟨d, hd⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 r₀ (c := natDegreeEqEval c + b) (by
    rw [smul_add]
    exact add_mem (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem r₀ c) (submoduleMembership_29 (.trans (by decide) hRDivisibility) hb))
  have := (expPeriod X.minpolyIdentity).matrixInProof_21.mapsToIdentity (natDegreeEqEval d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul, normEqOne_2 (expPeriod X.minpolyIdentity), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (submoduleMembership_29 (by decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end ExplicitAbelianVarieties
