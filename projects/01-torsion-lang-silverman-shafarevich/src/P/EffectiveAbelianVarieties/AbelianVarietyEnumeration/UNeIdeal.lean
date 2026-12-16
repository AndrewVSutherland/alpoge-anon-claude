import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.MinpolyIdentityPrimeDvdPrimeIffEqGt
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicNumbersCondition

namespace ExplicitAbelianVarieties

open Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting ThetaConstants ThetaConstants.K

variable {L : snocLast} [NumberField L] {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : AlgebraicNumbers →+* PadicAlgCl p} {a₀ : ZmultiplesCarrier (Fin g)}

omit [NumberField L] in
theorem SubmoduleCondition_3.aEqAdd (h : SubmoduleCondition_3 ι X.θ a₀) (t : p ≠ 3) {a a' : ZmultiplesCarrier (Fin g)} {N : ℕ} (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ submoduleInProof_19 _) {κ : AlgebraicNumbers} (k : ∀ b, ‖ι (subIffIdeal 9 E X.θ a b - κ * subIffIdeal 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ submoduleInProof_19 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := PadicAlgClRingAutTheory.surjectiveIffValuation ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (normEqOne_2 (expPeriod X.minpolyIdentity) s).le⟩
  let ϑ (c : ZmultiplesCarrier (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have matrixInProof_21 : EvenSubmoduleCardZmultiplesData 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    EvenSubmoduleCardZmultiplesData.keyMvPolynomial (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.avImpl.matrixInProof_21 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : ElimCondition 3 fun c => ρ (ϑ c) := fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : IsPrimitiveRootCondition fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.minpolyIdentity.ex, ThetaCharacteristics.K.ex]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : ZmultiplesCarrier (Fin g) → toLexInProof (Fin g) 9 → R,
      (∀ c b, subIffIdeal 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b, subIffIdeal 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (subIsSymm (natDegreeEqEval b) (9 • c)) * ϑ (9 • c + natDegreeEqEval b), fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [subIffIdeal, hθ (9 • c + natDegreeEqEval b), mul_left_comm, MulMemClass.coe_mul]⟩
  have isOpenMemTarget (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : ComplexTori.T.LawMvPolynomialIsWeightedData 3 (subIffIdeal 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) := ComplexTori.T.ringAut matrixInProof_21 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (isOpenMemTarget b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := ComplexTori.T.SubSubEqAddSubDvdOfPowEqOneTheory.addIdentity_350 law (a := a) (a' := a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (isOpenMemTarget b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact ComplexTori.T.aMemSubmodule_9 matrixInProof_21 Nat.prime_three three supp prim (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem mulIdentity_1017 {τ : DualCondition L} (f : quotientAddGroupMkSurjective X.Φ τ (2 * 9 ^ 2)) {a a' : ZmultiplesCarrier (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : AlgebraicNumbers, ∀ b, τ.1 (subIffIdeal 9 E X.θ a b) = c * subIffIdeal 9 E X.θ a' b := by
  have h := X.avImpl.matrixInProof_21 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, lamSubmodule, u₃⟩ := subMemSubmodule_5 X.avImpl τ (N := 2 * 9 ^ 2 * m) (by positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ submoduleInProof_19 _ := submoduleMembership_29 (dvd_mul_left _ _) hm
  have w := ComplexTori.T.SubSubEqAddSubDvdOfPowEqOneTheory.addEqPow_18 h nine a' (QuotientAddGroup.eq_iff_sub_mem.1 ((lamSubmodule a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := addIdentity_110 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • natDegreeEqEval b ∈ submoduleInProof_19 _ := submoduleMembership_29 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ submoduleInProof_19 _ := smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [ChartsAndUniformization.subIffIdeal, ChartsAndUniformization.subIffIdeal, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.mapsToIdentity _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (E (subIsSymm (natDegreeEqEval b) _)), ← y₃, ← h.add]
  congr 2
  simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, LinearMap.add_apply]
  linear_combination AddSubAssocZsmulOneTheory.dotProductCommEq_3 y (9 • U a)

theorem SubmoduleCondition_3.quotientAddGroupMkSurjective (h : SubmoduleCondition_3 ι X.θ a₀) (t : p ≠ 3) {τ : DualCondition L} (f : SubalgebraMatrixCondition ι 1 τ.1) (fx : quotientAddGroupMkSurjective X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : quotientAddGroupMkSurjective X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := mulIdentity_1017 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 (h.aEqAdd t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  have := f (subIffIdeal 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, subIffIdeal, map_mul, norm_mul, normEqOne_2 (expPeriod X.minpolyIdentity), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul, map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem subgroupInProof_76 {τ : DualCondition L} {A : ℕ} (hA : A ≠ 0) (h₁ : subgroupInProof_3.quotientAddGroupMkSurjective X.Φ τ A)
    (h₂ : ∀ j, subgroupInProof_3.quotientAddGroupMkSurjective X.Φ τ (3 ^ j)) (j : ℕ) : subgroupInProof_3.quotientAddGroupMkSurjective X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := ComplexTori.T.GcdPosOfPosLeftGcdDvdLeftTheory.zMemRange (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem uNeIdeal (t : p ≠ 3) (u : ∀ τ : DualCondition L, SubalgebraMatrixCondition ι 1 τ.1 → ∀ j, subgroupInProof_3.quotientAddGroupMkSurjective X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ submoduleInProof_19 _ ∧ SubmoduleCondition_3 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, valuationBound⟩ := (ringHomOneNeZeroGt (X.avImpl.matrixInProof_21 3 (by decide)) ι).valueEqZero_7 (by decide)
    (padicAlgClEqOne fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (mulNeZeroTwoNeZeroGt_2 X.minpolyIdentity.sg (by decide) e X.minpolyIdentity.polynomialMvPolynomial ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := existsNumberFieldFinrankBound X.avImpl (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := PadicAlgClRingAutTheory.metricStrictBound ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := PadicAlgClNormedFieldTheory.intermediateFieldInProof_22 K p ι (X.θ a) fun σ hσ =>
        wittVectorAddIdentityEq X.avImpl (g := finrankBound le σ) (m := N * 3 ^ j) (by positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact subgroupInProof_76 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (valuationBound 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end ExplicitAbelianVarieties
