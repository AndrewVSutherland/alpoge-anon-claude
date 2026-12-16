import P.DiophantineApplications.TwoAdicResidueFields.Spec
import P.DiophantineApplications.TwoAdicResidueFields.ZeroTwo

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers

theorem multiplicativeIff {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [logLeNatAbs, primrecSucc]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
local notation "ι" => algebraMap K F

theorem lamLeB {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.finsuppStrictBound g ≤ S.finsuppStrictBound h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [multiplicativeIff (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem ltOfNotGeNotGeLt {g h : F} (d : S.Dir) (a : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (lamLeB S d b)
theorem oneStrictBound_2 {g : F} (d : S.Dir) (a : S.finsuppStrictBound g < 1) : S.w d g < 1 := by
  simpa using ltOfNotGeNotGeLt S (h := 1) d (by simpa using a)
theorem primrecSuccIff_61 {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.finsuppStrictBound g = S.finsuppStrictBound (ι c)) :
    S.w d g ≤ S.w d (ι c) ↔ 0 ≤ primrecSucc (S.w d g) := by
  have hc : ι c ≠ 0 := fun e => by simp [e, hg] at a
  rw [multiplicativeIff (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev ZetaCarrier : Type := IsLocalRing.ResidueField S.finsuppStrictBound.valuationSubring
def submoduleInProof_2 (f : F) : ZetaCarrier S := if h : S.finsuppStrictBound f ≤ 1 then IsLocalRing.residue S.finsuppStrictBound.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem submoduleEqIsLocalRing (a : S.finsuppStrictBound f ≤ 1) : submoduleInProof_2 S f = IsLocalRing.residue S.finsuppStrictBound.valuationSubring ⟨f, a⟩ := dif_pos a
theorem submoduleIdentity_15 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S (f + g) = submoduleInProof_2 S f + submoduleInProof_2 S g := by
  rw [submoduleEqIsLocalRing a, submoduleEqIsLocalRing b, submoduleEqIsLocalRing (S.finsuppStrictBound.map_add_le a b), ← map_add]; rfl
theorem eNNRealBound_2 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : S.finsuppStrictBound (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem submoduleIdentity_6 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S (f * g) = submoduleInProof_2 S f * submoduleInProof_2 S g := by
  rw [submoduleEqIsLocalRing a, submoduleEqIsLocalRing b, submoduleEqIsLocalRing (eNNRealBound_2 a b), ← map_mul]; rfl
theorem submoduleEqW : submoduleInProof_2 S 1 = 1 := by rw [submoduleEqIsLocalRing (by simp)]; exact map_one _
theorem submoduleEqZero (a : S.finsuppStrictBound f ≤ 1) : submoduleInProof_2 S f = 0 ↔ S.finsuppStrictBound f < 1 := by
  rw [submoduleEqIsLocalRing a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem submoduleEqZero_8 (a : S.finsuppStrictBound f < 1) : submoduleInProof_2 S f = 0 := (submoduleEqZero a.le).2 a
theorem submoduleIdentity_22 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S (f - g) = submoduleInProof_2 S f - submoduleInProof_2 S g := by
  rw [eq_sub_iff_add_eq, ← submoduleIdentity_15 (S.finsuppStrictBound.map_sub_le a b) b, sub_add_cancel]
theorem submoduleIffToR (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S f = submoduleInProof_2 S g ↔ S.finsuppStrictBound (f - g) < 1 := by
  rw [← submoduleEqZero (S.finsuppStrictBound.map_sub_le a b), submoduleIdentity_22 a b, sub_eq_zero]
theorem surjectiveSubmodule (x : ZetaCarrier S) : ∃ f, S.finsuppStrictBound f ≤ 1 ∧ submoduleInProof_2 S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, submoduleEqIsLocalRing f.2⟩
def up (x : ZetaCarrier S) : F := (surjectiveSubmodule x).choose
theorem powBoundInProof_196 (x : ZetaCarrier S) : S.finsuppStrictBound (up x) ≤ 1 := (surjectiveSubmodule x).choose_spec.1
theorem submoduleLtOne (a : S.finsuppStrictBound f ≤ 1) : S.finsuppStrictBound (up (submoduleInProof_2 S f) - f) < 1 := (submoduleIffToR (powBoundInProof_196 _) a).1 (surjectiveSubmodule _).choose_spec.2
def morGt (d : S.Dir) (x : ZetaCarrier S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem morGtIdentity_2 (d : S.Dir) (a : S.finsuppStrictBound f = 1) : morGt d (submoduleInProof_2 S f) = S.w d f := by
  rw [morGt, if_neg (fun e => ((submoduleEqZero a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (ltOfNotGeNotGeLt S d (a ▸ submoduleLtOne a.le))
theorem morGtEqZero (d : S.Dir) : morGt d 0 = 0 := if_pos rfl
theorem morGtBound_2 (d : S.Dir) (a : S.finsuppStrictBound f ≤ 1) : morGt d (submoduleInProof_2 S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [submoduleEqZero_8 b, morGtEqZero]; exact zero_le'
  · exact (morGtIdentity_2 d b).le
theorem xEqSubmodule_2 (x : ZetaCarrier S) : x = 0 ∨ ∃ f, S.finsuppStrictBound f = 1 ∧ submoduleInProof_2 S f = x := by
  obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
  exact a.lt_or_eq.imp submoduleEqZero_8 fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (ZetaCarrier S) Γ where
  toFun := morGt d
  map_zero' := morGtEqZero d
  map_one' := by rw [← submoduleEqW, morGtIdentity_2 d (by simp), map_one]
  map_mul' x y := by
    rcases xEqSubmodule_2 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, morGtEqZero, zero_mul]
    rcases xEqSubmodule_2 y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, morGtEqZero, mul_zero]
    rw [← submoduleIdentity_6 a.le b.le, morGtIdentity_2 d a, morGtIdentity_2 d b, morGtIdentity_2 d (by rw [map_mul, a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show morGt d (x + y) ≤ max (morGt d x) (morGt d y)
    rcases xEqSubmodule_2 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases xEqSubmodule_2 y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← submoduleIdentity_15 a.le b.le, morGtIdentity_2 d a, morGtIdentity_2 d b]
    exact (morGtBound_2 d (S.finsuppStrictBound.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem morGtIdentity_4 (d : S.Dir) (x : ZetaCarrier S) : val d x = morGt d x := rfl
variable (S) in
def coeffEqSupport : Subfield (ZetaCarrier S) where
  carrier := {x | ∃ c : K, S.finsuppStrictBound (ι c) ≤ 1 ∧ submoduleInProof_2 S (ι c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact eNNRealBound_2 ha hb, by rw [map_mul, submoduleIdentity_6 ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, submoduleEqW]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.finsuppStrictBound.map_add_le ha hb, by rw [map_add, submoduleIdentity_15 ha hb]⟩
  zero_mem' := ⟨0, by simp, submoduleEqZero_8 (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, submoduleIdentity_22 (by simp) ha, submoduleEqZero_8 (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [submoduleEqZero_8 b, inv_zero, submoduleEqZero_8 (by simp)]⟩
    · have h0 : ι a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.finsuppStrictBound (ι a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← submoduleIdentity_6 h1 ha, map_inv₀, inv_mul_cancel₀ h0, submoduleEqW]

theorem normBoundInProof_5 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
theorem valuationLtOne_16 (a : S.finsuppStrictBound f < 1) (b : S.finsuppStrictBound g ≤ 1) : S.finsuppStrictBound (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem oneBound_462 (h : LevelSeven.PrimrecSuccBaseCondition S ∅) : ∃ c : K, c ≠ 0 ∧ (∀ g, S.finsuppStrictBound (D g / ι c) ≤ S.finsuppStrictBound g) ∧
    (∀ g, S.finsuppStrictBound g ≤ 1 → S.finsuppStrictBound (D g / ι c) < 1 → ∃ a, S.finsuppStrictBound a ≤ 1 ∧ S.finsuppStrictBound (g - a * a) < 1) ∧
    ∀ g d, S.finsuppStrictBound g = 1 → S.finsuppStrictBound (D g / ι c) = 1 → S.w d g ≤ 1 → S.w d (D g / ι c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : ι c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.finsuppStrictBound (ι c) := zero_lt_iff.2 (S.finsuppStrictBound.ne_zero_iff.2 c0)
  have p2 : 0 < S.finsuppStrictBound τ := zero_lt_iff.2 (S.finsuppStrictBound.ne_zero_iff.2 h0)
  have e : S.finsuppStrictBound (D τ) = S.finsuppStrictBound (ι c) * S.finsuppStrictBound τ := by rw [← hc, ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.finsuppStrictBound (D g / ι c) ≤ S.finsuppStrictBound g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.finsuppStrictBound (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le normBoundInProof_5 hg)
    have r2 : S.finsuppStrictBound (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.finsuppStrictBound.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.finsuppStrictBound a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1 r2.1
    have hb : S.finsuppStrictBound (τ * b * (D b / ι c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have addBound : S.finsuppStrictBound (D τ / ι c * b ^ 2) < 1 := by
      have := S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hD ((hE _).trans_lt r1))
        (valuationLtOne_16 normBoundInProof_5 (eNNRealBound_2 ha ((hE a).trans ha)))) (valuationLtOne_16 normBoundInProof_5 hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at addBound
    refine ⟨a, ha, ?_⟩
    have := S.finsuppStrictBound.map_add_lt r1 addBound
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have g0Impl : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g g0Impl (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((primrecSuccIff_61 S (c := 1) d g0Impl (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (primrecSuccIff_61 S d d0 hD).2 this

theorem submoduleIdentity_257 {c : K} (hE : ∀ g, S.finsuppStrictBound (D g / ι c) ≤ S.finsuppStrictBound g) (a : S.finsuppStrictBound f ≤ 1) :
    submoduleInProof_2 S (D (up (submoduleInProof_2 S f)) / ι c) = submoduleInProof_2 S (D f / ι c) := by
  rw [submoduleIffToR ((hE _).trans (powBoundInProof_196 _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (submoduleLtOne a)

def tosubmoduleCompletion (h : LevelSeven.PrimrecSuccBaseCondition S ∅) : submoduleCompletion (ZetaCarrier S) where
  D := S.Dir
  v := val
  C := coeffEqSupport S
  two := by rw [← one_add_one_eq_two, ← submoduleEqW, ← submoduleIdentity_15 (by simp) (by simp), one_add_one_eq_two, submoduleEqZero_8 normBoundInProof_5]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (morGtBound_2 d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (oneStrictBound_2 S d b).le
    · simpa using (primrecSuccIff_61 S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases xEqSubmodule_2 x with rfl | ⟨f, a, rfl⟩
    · exact (coeffEqSupport S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => morGtIdentity_2 d a ▸ hx d
    have h1 : S.finsuppStrictBound (ι c) ≤ 1 := by simpa using S.finsuppStrictBound.map_sub_le a.le hc.le
    exact ⟨c, h1, ((submoduleIffToR a.le h1).2 hc).symm⟩
  aevalEqPolynomial x := submoduleInProof_2 S (D (up x) / ι (oneBound_462 h).choose)
  addIdentity_315 x y := by
    have hE := (oneBound_462 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    obtain ⟨g, b, rfl⟩ := surjectiveSubmodule y
    rw [← submoduleIdentity_15 a b, submoduleIdentity_257 hE a, submoduleIdentity_257 hE b, submoduleIdentity_257 hE (S.finsuppStrictBound.map_add_le a b), map_add, add_div,
      submoduleIdentity_15 ((hE _).trans a) ((hE _).trans b)]
  hPowIdentity_6 x y := by
    have hE := (oneBound_462 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    obtain ⟨g, b, rfl⟩ := surjectiveSubmodule y
    have a2 := eNNRealBound_2 a a
    rw [pow_two, ← submoduleIdentity_6 a a, ← submoduleIdentity_6 a2 b, submoduleIdentity_257 hE b, submoduleIdentity_257 hE (eNNRealBound_2 a2 b), ← submoduleIdentity_6 a2 ((hE _).trans b),
      submoduleIffToR ((hE _).trans (eNNRealBound_2 a2 b)) (eNNRealBound_2 a2 ((hE _).trans b))]
    convert valuationLtOne_16 normBoundInProof_5 (eNNRealBound_2 (eNNRealBound_2 a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  valueEqZero_379 := by
    rw [← submoduleEqW, submoduleIdentity_257 (oneBound_462 h).choose_spec.2.1 (by simp)]; exact submoduleEqZero_8 (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (oneBound_462 h).choose_spec
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    rw [submoduleIdentity_257 hE a, submoduleEqZero ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨submoduleInProof_2 S b, by rw [pow_two, ← submoduleIdentity_6 hb hb, submoduleIffToR a (eNNRealBound_2 hb hb)]; exact e⟩
  evalLeAevalIdentity d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (oneBound_462 h).choose_spec
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    rw [submoduleIdentity_257 hE a]
    refine (morGtBound_2 d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (oneStrictBound_2 S d b).le
    · have a1 : S.finsuppStrictBound f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (morGtIdentity_2 d a1 ▸ hx)

end Arithmetic.TwoAdicEighthPowers
