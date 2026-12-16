import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.ThetaCharacteristics.EvenConsVal
import P.EffectiveAbelianVarieties.ThetaCharacteristics.DTwoSmul

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : snocLast}
  {ε : AlgebraicNumbers →+* PadicAlgCl p} {E : ℚ → AlgebraicNumbers} {θ θ' : ZmultiplesCarrier n → AlgebraicNumbers} {Φ Φ' : ClosedAppSubAppData L n} {τ : DualCondition L}

theorem mulIdentity_994 {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : ZmultiplesCarrier n} (h : m • a ∈ submoduleInProof_19 n) :
    ∃ (b : toLexInProof n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : ZmultiplesCarrier n → k}, ratFuncSubmodule E θ →
      θ a = E s * θ (natDegreeEqEval b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ := AddSubAssocZsmulOneTheory.isIntegralIff_2.1 (show (m * c) • a ∈ submoduleInProof_19 n by rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := AddSubAssocZsmulOneTheory.subIdentity_37 z e
  exact ⟨b, _, fun k => (congrArg _ (add_sub_cancel _ _).symm).trans (k.matrixInProof_21.mapsToIdentity (natDegreeEqEval b) _ l)⟩

theorem quotientAddGroupEqZeroIffMem {a a' : ZmultiplesCarrier n} {N : ℕ} (e : Φ τ a = a') (h : N • a ∈ submoduleInProof_19 n) : N • a' ∈ submoduleInProof_19 n := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at h ⊢
  rw [← e, ← map_nsmul, h, map_zero]

theorem normEqOne_2 (h : ratFuncSubmodule E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [AddSubAssocZsmulOneTheory.aevalIffSumAlgEquiv h.matrixInProof_21]
    | succ N ih => rw [pow_succ, ih, ← h.matrixInProof_21.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    AddSubAssocZsmulOneTheory.mulEqOne_22 h.matrixInProof_21] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

theorem valueNeZero_676 {k : Type} [Field k] {E : ℚ → k} {θ : ZmultiplesCarrier n → k} (h : ratFuncSubmodule E θ) (s : submoduleAddSubmonoid θ) {a : ZmultiplesCarrier n}
    (d : algebraMapIdentity_8 a) : ∃ b, subIffIdeal 4 E θ a b ≠ 0 := by
  obtain ⟨j, d⟩ := d
  obtain ⟨l, l₁, l₂⟩ := s (4 • a) ⟨j, by rw [smul_comm]; exact nsmul_mem d 4⟩
  obtain ⟨w, e⟩ := AddSubAssocZsmulOneTheory.isIntegralIff_2.1 (show 4 • l ∈ submoduleInProof_19 n by
    rw [show 4 = 2 * 2 from rfl, mul_smul]; exact nsmul_mem l₁ 2)
  obtain ⟨b, o, -⟩ := AddSubAssocZsmulOneTheory.subIdentity_37 four_ne_zero e
  have := h.matrixInProof_21.mapsToIdentity (4 • a + natDegreeEqEval b) _ o
  rw [add_assoc, add_sub_cancel] at this
  exact ⟨b, mul_ne_zero (AddSubAssocZsmulOneTheory.algebraMapNeZero_2 h.matrixInProof_21 _) (right_ne_zero_of_mul (this.symm.trans_ne l₂))⟩

section
variable {R : Subring AlgebraicNumbers} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem valueNeZero_121 : (2 : F) ≠ 0 := fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem mulIdentity_1199 (h : ratFuncSubmodule E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : AlgebraicNumbers} (m0 : m ≠ 0)
    (b : ∀ b : toLexInProof n r, ‖ε (θ (natDegreeEqEval b) / m)‖ ≤ 1) : ∃ ϑ : ZmultiplesCarrier n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    valueNeZero_121 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ := (h.le ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ := mulIdentity_994 z ((by norm_num : 2 ∣ 8).trans d) (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow, normEqOne_2 h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem powIdentity_361 (f : SubalgebraMatrixCondition ε q τ.1) (y : R) : ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : AlgebraicNumbers) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem cNePow_2 {ι : Type} (q₀ : q ≠ 0) (f : SubalgebraMatrixCondition ε q τ.1) {x x' : ι → R} {κ : AlgebraicNumbers}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have realInProof_50 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := powIdentity_361 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, realInProof_50⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := powIdentity_361 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, realInProof_50⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

omit t in
theorem cNePow_7 {e : ℚ → R} {ϑ : ZmultiplesCarrier n → R} {m : AlgebraicNumbers} (m0 : m ≠ 0) (he : ∀ s, E s = e s)
    (hθ : ∀ a, θ a = m * ϑ a) (k : ratFuncSubmodule (fun s => ρ (e s)) fun a => ρ (ϑ a)) (s : submoduleAddSubmonoid fun a => ρ (ϑ a))
    (c : LstSubgroupCondition E θ Φ) (q₀ : q ≠ 0) (f : SubalgebraMatrixCondition ε q τ.1) {a a' : ZmultiplesCarrier n} (d : algebraMapIdentity_8 a) (u : Φ τ a = a') :
    ∃ c, c ≠ 0 ∧ ∀ b, subIffIdeal 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b ^ q =
      c * subIffIdeal 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a' b := by
  obtain ⟨x, v, v'⟩ : ∃ x : ZmultiplesCarrier n → toLexInProof n 4 → R,
      (∀ a b, subIffIdeal 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, subIffIdeal 4 E θ a b = m * x a b :=
    ⟨fun a b => e (subIsSymm (natDegreeEqEval b) (4 • a)) * ϑ (4 • a + natDegreeEqEval b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [subIffIdeal, he, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨w, -, hw⟩ := c τ a a' u
  have tm := (_root_.map_ne_zero τ.1).2 m0
  simp only [v]
  refine cNePow_2 hR hρ q₀ f (κ := w * m / τ.1 m) (fun b => ?_) (by simpa only [v] using valueNeZero_676 k s d)
    (by simpa only [v] using valueNeZero_676 k s (d.imp fun j => quotientAddGroupEqZeroIffMem u))
  have := congrFun hw b
  rw [Pi.smul_apply, v', v', map_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff tm, mul_comm, this, mul_assoc]

theorem mulDistinct_7 (h : ratFuncSubmodule E θ) (d : 8 ∣ r) (z : r ≠ 0) (u : TwoFamGenSymData ε fun b : toLexInProof n r => θ (natDegreeEqEval b)) :
    ∃ (m : AlgebraicNumbers) (ϑ : ZmultiplesCarrier n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧ polynomialInProof_3 fun b : toLexInProof n r => ρ (ϑ (natDegreeEqEval b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, valuationBound⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := mulIdentity_1199 hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact valuationBound b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (natDegreeEqEval b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem subtypeSubtypeInjectiveGt {R : Subring AlgebraicNumbers} {F : Type} [Field F] (ρ : R →+* F) (h : ratFuncSubmodule E θ) {e : ℚ → R} {ϑ : ZmultiplesCarrier n → R}
    {m : AlgebraicNumbers} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    ratFuncSubmodule (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  ratFuncSubmodule.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

variable (h : ratFuncSubmodule E θ) (c : LstSubgroupCondition E θ Φ) (t : p ≠ 2) (d : 8 ∣ r) (z : r ≠ 0)
  (u : TwoFamGenSymData ε fun b : toLexInProof n r => θ (natDegreeEqEval b))
include h c t d z u

theorem valuationIdentity_20 (f : SubalgebraMatrixCondition ε 1 τ.1) (j : ℕ) (y) (hy : 2 ^ j • y = 0) : Φ τ y = y := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := PadicAlgClRingAutTheory.surjectiveIffValuation ε
  obtain ⟨m, ϑ, m0, hθ, mulIdentity_5⟩ := mulDistinct_7 hR hρ t h d z u
  let e (s : ℚ) : R := ⟨E s, (hR _).2 (normEqOne_2 h s).le⟩
  have k := subtypeSubtypeInjectiveGt ρ h (e := e) m0 (fun _ => rfl) hθ
  have t' := valueNeZero_121 (F := F) t
  have s := k.aevalIdentity_2 t' d z mulIdentity_5
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e'⟩ := QuotientAddGroup.mk_surjective (Φ τ a)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨w, finsuppStrictBound, hw⟩ := cNePow_7 hR hρ m0 (fun _ => rfl) hθ k s c one_ne_zero f ⟨j, hy⟩ e'.symm
  obtain ⟨A, B, o⟩ := normLePadicAlgCl k k t' s s ⟨1, one_ne_zero, (one_smul _ _).symm⟩ j
  have a₁ := ((o a hy).2 a ⟨j, hy⟩).1 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have a₂ := ((o a hy).2 a' ⟨j, quotientAddGroupEqZeroIffMem e'.symm hy⟩).1
    ⟨w, finsuppStrictBound, funext fun b => (pow_one _).symm.trans (hw b)⟩
  rw [← e', QuotientAddGroup.eq_iff_sub_mem]
  simpa using sub_mem a₂ a₁

end ThetaConstants.K

end
