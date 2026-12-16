module

public import P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ArithmeticAction

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SecEnd

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Induction

@[expose] public section

open Filter

open scoped BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

section Digits

variable (p : ℕ)

def lowDigits (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))

def digitAt (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)

def down (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))

def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))

variable {p} [Fact p.Prime]

private def zMod_112 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem zModIdentity_8 {n : ℕ} (x : ZMod (p ^ (n + 1))) : digitAt p 0 x = zMod_112 p n x := by
  rw [digitAt, zMod_112, ZMod.castHom_apply, ZMod.cast_eq_val, pow_zero, Nat.div_one]

theorem polynomialIdentityEqZMod {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    lowDigits p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [lowDigits, ZMod.natCast_val, ZMod.castHom_apply]

theorem polynomialIdentityIdentity_2 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    lowDigits p j (x + y) = lowDigits p j x + lowDigits p j y := by simp only [polynomialIdentityEqZMod h, map_add]

theorem polynomialIdentityIdentity {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    lowDigits p j (x * y) = lowDigits p j x * lowDigits p j y := by simp only [polynomialIdentityEqZMod h, map_mul]

theorem polynomialIdentityEqX {n : ℕ} (x : ZMod (p ^ n)) : lowDigits p n x = x := ZMod.natCast_zmod_val x

set_option linter.unusedVariables false in
theorem polynomialIdentityIdentity_5 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    lowDigits p i (lowDigits p j x) = lowDigits p i x := by
  simp only [polynomialIdentityEqZMod, h, h', h.trans h', ← RingHom.comp_apply, ZMod.castHom_comp]

theorem polynomialIdentityIffCoeff {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    lowDigits p j x = lowDigits p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [polynomialIdentityEqZMod h, polynomialIdentityEqZMod h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun hz => ?_, fun ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  exact hz.elim fun k hk => ⟨k, by rw [← ZMod.natCast_zmod_val (x - y), hk]; push_cast; rfl⟩

theorem isUnitPolynomialIdentity {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (lowDigits p j x) := by rw [polynomialIdentityEqZMod h]; exact hx.map _

theorem isUnitIffZMod {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ digitAt p 0 x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff n.succ_pos,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, digitAt, ZMod.natCast_zmod_val x,
    pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff]

set_option linter.unusedVariables false in
theorem zModIdentity_7 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    digitAt p i (lowDigits p j x) = digitAt p i x := by
  simp only [digitAt, lowDigits, ZMod.val_natCast]
  rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem zModIdentity_27 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : digitAt p i (down p j x) = digitAt p (i + 1) x := by
  rw [digitAt, digitAt, down, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
    (Nat.Prime.pos Fact.out)).2 (pow_succ p j ▸ ZMod.val_lt x)), Nat.div_div_eq_div_mul,
    ← pow_succ']

theorem zModIdentity_5 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    digitAt p 0 (x + y) = digitAt p 0 x + digitAt p 0 y := by simp [digitAt]

theorem zModIdentity_6 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    digitAt p 0 (x * y) = digitAt p 0 x * digitAt p 0 y := by simp [digitAt]

private theorem cardCongrSubtypeEquiv {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    (e : Γ ≃ Γ') {f : Γ' → Δ} (hf : SubmoduleCondition_3 f) : SubmoduleCondition_3 (f ∘ e) := fun c => by
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem polynomialIdentityZMod {j n : ℕ} (h : j ≤ n) : SubmoduleCondition_3 (lowDigits p j : ZMod (p ^ n) → _) := by
  rw [show (lowDigits p j : ZMod (p ^ n) → _) =
    ⇑(ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom from funext (polynomialIdentityEqZMod h)]
  exact cardEqFintypeCardCardSubtype _ (ZMod.ringHom_surjective _)

theorem bijectiveGtZMod (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => digitAt p i x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, by simp [ZMod.card]⟩
  have key (k : ℕ) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with | zero => simp [Nat.mod_one] | succ k ih =>
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), congrArg (p ^ k * ·) ?_]
      simpa [digitAt, ZMod.natCast_eq_natCast_iff'] using congrFun hxy ⟨k, hk⟩
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using key n le_rfl)

theorem zModZMod {i n : ℕ} (h : i < n) : SubmoduleCondition_3 (digitAt p i : ZMod (p ^ n) → _) :=
  cardCongrSubtypeEquiv (Equiv.ofBijective _ (bijectiveGtZMod (p := p) n))
    (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) fun c => ⟨fun _ => c, rfl⟩)

theorem addMonoidHomZMod (j : ℕ) : SubmoduleCondition_3 (down p j) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (digitAt p 0 x, down p j x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => ?_, by simp [ZMod.card, pow_succ']⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj hxy
    refine (bijectiveGtZMod (j + 1)).1 (funext fun i => Fin.cases h0 (fun i => ?_) i)
    simpa only [Fin.val_succ, ← zModIdentity_27] using congrArg (digitAt p i) h1
  exact cardCongrSubtypeEquiv (Equiv.ofBijective _ hb)
    (cardEqFintypeCardCardSubtype (AddMonoidHom.snd _ _) Prod.snd_surjective)

section

private theorem neZeroInProof_12 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] neZeroInProof_12

private theorem zModIdentity_26 {n i : ℕ} (hi : i < n + 1) (N : ℕ) :
    digitAt p i (N : ZMod (p ^ (n + 1))) = ((N / p ^ i : ℕ) : ZMod p) := by
  have hsplit : p ^ (n + 1) = p ^ i * p ^ (n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [digitAt, ZMod.val_natCast, hsplit, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem zModIdentity_269 (j r h : ℕ) :
    down p j ((r + p * h : ℕ) : ZMod (p ^ (j + 1))) = ((r / p : ℕ) : ZMod (p ^ j)) + h := by
  rw [down, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.cast_add]

end

theorem bijectiveGtZMod_2 (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (digitAt p 0 x, down p j x) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun differentiableOnIdentity ↦ ⟨((differentiableOnIdentity.1.val + p * differentiableOnIdentity.2.val : ℕ) : ZMod (p ^ (j + 1))), ?_⟩, by simp [pow_succ']⟩
  dsimp only
  rw [zModIdentity_269, zModIdentity_26 (Nat.succ_pos j), Nat.div_eq_of_lt (ZMod.val_lt differentiableOnIdentity.1)]
  simp

theorem zModIdentity_20 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    down p j (x + y) = down p j x + down p j y + κ (digitAt p 0 x) (digitAt p 0 y) := by
  refine ⟨fun a b ↦ ((a.val + b.val) / p : ℕ), fun x y ↦ ?_⟩
  have hsum : x + y = ((x.val % p + y.val % p + p * (x.val / p + y.val / p) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [show x.val % p + y.val % p + p * (x.val / p + y.val / p) = x.val + y.val by
      have := Nat.mod_add_div x.val p; have := Nat.mod_add_div y.val p; rw [mul_add]; omega]
    simp
  rw [hsum, zModIdentity_269]
  simp only [digitAt, down, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem zModEqPolynomialIdentity (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    down p j (β * x) = lowDigits p j β * down p j x + κ (digitAt p 0 x) := by
  refine ⟨fun a ↦ (β.val * a.val / p : ℕ), fun x ↦ ?_⟩
  have hprodImpl : β * x = ((β.val * (x.val % p) + p * (β.val * (x.val / p)) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [mul_left_comm, ← mul_add, Nat.mod_add_div]
    simp
  rw [hprodImpl, zModIdentity_269]
  simp only [digitAt, down, lowDigits, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem addEqZMod (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    down p j (x + up p j y) = down p j x + y ∧ digitAt p 0 (x + up p j y) = digitAt p 0 x := by
  have hx : x + up p j y = ((x.val + p * y.val : ℕ) : ZMod (p ^ (j + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [hx, zModIdentity_269, zModIdentity_26 (Nat.succ_pos j)]
  simp [down, digitAt]

theorem polynomialIdentityEqMul (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (lowDigits p j x) = p * x := by
  rw [up, lowDigits, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem zModIdentity_55 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      digitAt p i (∑ α, a α * x α) = ∑ α, digitAt p 0 (a α) * digitAt p i (x α) + κ fun α => lowDigits p i (x α) := by
  refine ⟨fun z ↦ ((∑ α, (a α).val * (z α).val) / p ^ i : ℕ), fun x ↦ ?_⟩
  have hsum : ∑ α, a α * x α = ((∑ α, (a α).val * ((x α).val % p ^ i) +
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) : ℕ) : ZMod (p ^ (n + 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (p ^ i), ← mul_add,
      Nat.mod_add_div]
    simp
  rw [hsum, zModIdentity_26 hi, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos i)]
  simp only [lowDigits, digitAt, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

end Digits

section SubgroupCoreConditionCondition

def stableGL (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _

def stableGL.ActsBelow {R : Type} [CommRing R] (g : stableGL R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n

theorem stableGL.atTopSubgroup {R : Type} [CommRing R] (g : stableGL R) : ∀ᶠ n in atTop, stableGL.ActsBelow g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let top : ℕ → ℕ := fun l => (g.1 (Finsupp.single l 1)).support.sup id + 1
  refine eventually_atTop.2 ⟨max N ((Finset.range N).sup top), fun n hn => ⟨fun l hl =>
    hN l ((le_max_left _ _).trans (hn.trans hl)), fun l hl k hk => Finset.mem_range.2 ?_⟩⟩
  rcases lt_or_ge l N with hGLeLamIdentity | hGLeLamIdentity
  · exact ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (Finset.le_sup (f := top)
      (Finset.mem_range.2 hGLeLamIdentity))).trans_le ((le_max_right _ _).trans hn)
  · rw [hN l hGLeLamIdentity] at hk
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).trans_lt hl

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def linearForm (a : ℕ →₀ ZMod q) : MixedSampleSpace → ZMod q := fun ω => a.sum fun l c => c * coordVar q (ι l) ω

def coordIndices (n : ℕ) : Finset MixedAlphabetIndex := (Finset.range n).image fun l => coordIndex q (ι l)

private theorem finsuppLinearCombinationApplyEq (a : ℕ →₀ ZMod q) (ω : MixedSampleSpace) : linearForm q ι a ω = SymmCompCompSymmTheory.ev q ι ω a := by
  simp [linearForm, SymmCompCompSymmTheory.ev, Finsupp.linearCombination_apply, smul_eq_mul]

private theorem renamingArithmeticAction (hq : 2 ≤ q) {g : stableGL (ZMod q)} {n : ℕ} (h : stableGL.ActsBelow g n) :
    Renaming (SymmCompCompSymmTheory.arithmeticActionImpl ι hq g.1) (coordIndices q ι n) :=
  SymmCompCompSymmTheory.renamingGt_2 ι hq (SymmCompCompSymmTheory.arithmeticActionIdentity_71 ι hq g.1)
    (fun ω _ hn => SymmCompCompSymmTheory.arithmeticActionIdentity_67 ι hq g.1 ω hn)
    (fun l hl => h.1 l (by simpa using hl)) (fun l hl => h.2 l (by simpa using hl))

theorem existsSubgroupZMod_2 : ∃ ρ : stableGL (ZMod q) →* mixedRenamingGroup, 2 ≤ q → ∀ g,
    (∀ a, moveVar (ρ g) (linearForm q ι a) = linearForm q ι (g.1 a)) ∧
    ∀ n, stableGL.ActsBelow g n → Renaming (ρ g).1 (coordIndices q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨⟨⟨fun g => ⟨SymmCompCompSymmTheory.arithmeticActionImpl ι hq g.1, (stableGL.atTopSubgroup g).exists.elim fun _ hn =>
      ⟨_, renamingArithmeticAction q ι hq hn⟩⟩, Subtype.ext (map_one _)⟩,
      fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
      fun _ g => ⟨fun a => funext fun ω => ?_, fun _ hn => renamingArithmeticAction q ι hq hn⟩⟩
    change linearForm q ι a ((SymmCompCompSymmTheory.arithmeticActionImpl ι hq g.1).symm ω) = _
    rw [finsuppLinearCombinationApplyEq, finsuppLinearCombinationApplyEq]
    exact SymmCompCompSymmTheory.arithmeticActionIdentity_71 ι hq g.1 ω a
  · exact ⟨1, fun h => absurd h hq⟩

def stableGLToRenaming : stableGL (ZMod q) →* mixedRenamingGroup := (existsSubgroupZMod_2 q ι).choose

variable {q}

theorem matrixZModIdentity_2 (hq : 2 ≤ q) (g : stableGL (ZMod q)) (a) :
    moveVar (stableGLToRenaming q ι g) (linearForm q ι a) = linearForm q ι (g.1 a) :=
  (Classical.choose_spec (existsSubgroupZMod_2 q ι) hq g).1 a

theorem renamingMatrixZMod (hq : 2 ≤ q) {g : stableGL (ZMod q)} {n} (h : stableGL.ActsBelow g n) :
    Renaming (stableGLToRenaming q ι g).1 (coordIndices q ι n) :=
  (Classical.choose_spec (existsSubgroupZMod_2 q ι) hq g).2 n h

theorem finsuppEqCoord (l : ℕ) : linearForm q ι (Finsupp.single l 1) = coordVar q (ι l) :=
  funext fun _ => by simp [linearForm]

theorem formEqSym (a b) : linearForm q ι (a + b) = fun ω => linearForm q ι a ω + linearForm q ι b ω :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem mulEqMvPolynomial (c : ZMod q) (a) : linearForm q ι (c • a) = fun ω => c * linearForm q ι a ω :=
  funext fun _ => by simp [linearForm, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem dependsOnRangeImage {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (linearForm q ι a) (coordIndices q ι n : Set MixedAlphabetIndex) := fun ω ω' hω =>
  Finset.sum_congr rfl fun l hl => by simp only [coordVar, hω _ (Finset.mem_image_of_mem _ (h hl))]

theorem rangeImageGtCoord (hq : 2 ≤ q) (n : ℕ) :
    (FamElimInrDepNilData.cardLeMul (coordIndices q ι n)).Is fun ω (l : Fin n) => coordVar q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, FamElimInrDepNilData.existsArithmeticAbelianHeights, SamplePartition.move, Setoid.comap_rel, ArithmeticProofFramework.coordinatePartition, Setoid.ker_def]
  simp only [FamElimInrDepNilData.cardLeMul, OneMemClass.coe_one, funext_iff, Subtype.forall]
  refine ⟨fun h m hm => ?_, fun h l =>
    (SymmCompCompSymmTheory.coordIff hq).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.isLt)))⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
  exact (SymmCompCompSymmTheory.coordIff hq).1 (h ⟨l, Finset.mem_range.1 hl⟩)

theorem renamingGt (hq : 2 ≤ q) {g : stableGL (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (stableGLToRenaming q ι g).1 (s.image (fun l => coordIndex q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => coordIndex q (ι l)) := by
  have logHeightLeFinrank : ∀ ω a, SymmCompCompSymmTheory.ev q ι ((stableGLToRenaming q ι g).val.symm ω) a =
      SymmCompCompSymmTheory.ev q ι ω (g.val a) := fun ω a => by
    simpa [SymmCompCompSymmTheory.ev, linearForm, Finsupp.linearCombination_apply, smul_eq_mul] using
      congrFun (matrixZModIdentity_2 ι hq g a) ω
  have hrestImpl : ∀ ω (n : MixedAlphabetIndex), (∀ l, coordIndex q (ι l) ≠ n) → (stableGLToRenaming q ι g).val.symm ω n = ω n := by
    intro ω n hn
    obtain ⟨N, hN⟩ := (stableGL.atTopSubgroup g).exists
    simpa using (congrFun (Setoid.ker_def.1 ((renamingMatrixZMod ι hq hN).1 ((stableGLToRenaming q ι g).val.symm ω)))
      ⟨n, fun h => by obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h; exact hn l hl⟩).symm
  rw [← Finset.image_union]
  refine SymmCompCompSymmTheory.renamingGt_2 ι hq logHeightLeFinrank hrestImpl
    (fun l hl => h l fun h' => hl (Finset.mem_union_left _ h')) fun l hl => ?_
  by_cases hls : l ∈ s
  · exact (Finset.subset_biUnion_of_mem (fun l => (g.val (Finsupp.single l 1)).support) hls).trans
      Finset.subset_union_right
  · rw [h l hls]; exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def reduceModP (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (digitAt p 0) (by simp [digitAt])

private theorem zModDvdX {x : ZMod (p ^ (n + 1))} (h : digitAt p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  simp only [digitAt, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private def maximalIdealIdentity (p n : ℕ) [Fact p.Prime] : SymmCompCompSymmTheory.SecNilIsNilpotentSecData (zMod_112 p n) where
  sec c := c.val
  hSecEqZero := by simp
  mvPowerSeriesMembership := by rw [ZMod.val_one, Nat.cast_one]
  hSecEqC c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zModDvdX ((zModIdentity_8 x).trans h)

private theorem zModEqGrpOver (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduceModP a = SymmCompCompSymmTheory.grpOver (zMod_112 p n) a :=
  Finsupp.ext fun k => by
    simp only [reduceModP, SymmCompCompSymmTheory.grpOver, Finsupp.mapRange_apply]; exact zModIdentity_8 _

theorem subgroupIdentity : ∃ b : stableGL (ZMod (p ^ (n + 1))) →* stableGL (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceModP a) = reduceModP (g.1 a)) ∧ ∀ h m, stableGL.ActsBelow h m → ∃ g, b g = h ∧ stableGL.ActsBelow g m := by
  have hb (g : (ℕ →₀ ZMod (p ^ (n + 1))) ≃ₗ[ZMod (p ^ (n + 1))] (ℕ →₀ ZMod (p ^ (n + 1)))) a :
      SymmCompCompSymmTheory.linearEquivOfLinearMap (zMod_112 p n) g (SymmCompCompSymmTheory.grpOver (zMod_112 p n) a) =
        SymmCompCompSymmTheory.grpOver (zMod_112 p n) (g a) := SymmCompCompSymmTheory.grpOverIdentity_15 _ _ a
  have fIdentity {e e' : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p)}
      (h : ∀ a, e (SymmCompCompSymmTheory.grpOver (zMod_112 p n) a) = e' (SymmCompCompSymmTheory.grpOver (zMod_112 p n) a)) : e = e' :=
    LinearEquiv.ext fun z => by rw [← (maximalIdealIdentity p n).grpOverEqA z]; exact h _
  let b : stableGL (ZMod (p ^ (n + 1))) →* stableGL (ZMod p) :=
    { toFun := fun g => ⟨SymmCompCompSymmTheory.linearEquivOfLinearMap (zMod_112 p n) g.1, g.2.mono fun k hk => by
        have := hb g.1 (Finsupp.single k 1)
        rwa [hk, SymmCompCompSymmTheory.grpOverEqSingle, map_one] at this⟩
      map_one' := Subtype.ext (fIdentity fun a => hb _ a)
      map_mul' := fun g g' => Subtype.ext (fIdentity fun a => by
        show SymmCompCompSymmTheory.linearEquivOfLinearMap _ (g.1 * g'.1) _ = SymmCompCompSymmTheory.linearEquivOfLinearMap _ g.1 (SymmCompCompSymmTheory.linearEquivOfLinearMap _ g'.1 _)
        rw [hb, hb, hb]; rfl) }
  have lift : ∀ h m, stableGL.ActsBelow h m → ∃ g, b g = h ∧ stableGL.ActsBelow g m := by
    intro h m hm
    obtain ⟨g, hg, hvImpl⟩ := (maximalIdealIdentity p n).algebraMapEqAeval h.1 (fun k => if k < m then
      (maximalIdealIdentity p n).lift (h.1 (Finsupp.single k 1)) else Finsupp.single k 1) fun k => by
        split_ifs with hk
        · exact (maximalIdealIdentity p n).grpOverEqA _
        · rw [SymmCompCompSymmTheory.grpOverEqSingle, map_one, hm.1 k (not_lt.1 hk)]
    have fix : ∀ k, m ≤ k → g (Finsupp.single k 1) = Finsupp.single k 1 := fun k hk => by
      simp [hvImpl, not_lt.2 hk]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl => by
      rw [hvImpl]; simp only [hl, ↓reduceIte]; exact ((maximalIdealIdentity p n).liftSubsetSupport _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h => ?_, fun g a => by rw [zModEqGrpOver, zModEqGrpOver]; exact hb g.1 a, lift⟩
  obtain ⟨m, hm⟩ := (stableGL.atTopSubgroup h).exists
  exact (lift h m hm).imp fun _ => And.left

theorem derivationIdentity {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceModP (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : stableGL (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨h', logHeightLeFinrank, hh⟩ := SymmCompCompSymmTheory.atTopIdentity_3 (fun l => reduceModP (a l)) h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) :=
    Function.extend i a fun k => (maximalIdealIdentity p n).lift (h' (Finsupp.single k 1))
  have hvImpl : ∀ k, SymmCompCompSymmTheory.grpOver (zMod_112 p n) (v k) = h' (Finsupp.single k 1) := fun k => by
    by_cases hk : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [show v (i l) = a l from i.injective.extend_apply _ _ _, ← zModEqGrpOver, hh]
    · rw [show v k = _ from Function.extend_apply' _ _ _ hk, SymmCompCompSymmTheory.SecNilIsNilpotentSecData.grpOverEqA]
  obtain ⟨g, -, hg⟩ := SymmCompCompSymmTheory.SecNilIsNilpotentSecData.algebraMapEqAeval (maximalIdealIdentity p n) h' v hvImpl
  have hfarImpl : ∀ᶠ k in atTop, ∀ l, i l ≠ k := eventually_atTop.2
    ⟨Finset.univ.sup (fun l => i l) + 1, fun k hk l hl => by
      have := Finset.le_sup (f := fun l => i l) (Finset.mem_univ l)
      omega⟩
  refine ⟨⟨g, (logHeightLeFinrank.and hfarImpl).mono fun k hk => ?_⟩, fun l => ?_⟩
  · rw [hg, show v k = _ from Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact hk.2 l hl),
      hk.1, SymmCompCompSymmTheory.SecNilIsNilpotentSecData.liftEqSingle]
  · exact (hg _).trans (i.injective.extend_apply _ _ _)

private theorem valEmbeddingLocGt (ι : ℕ ↪ ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type}
    [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod q)
    (ha : ∀ i : Fin (Fintype.card σ) ↪ ℕ, ∃ g : stableGL (ZMod q),
      ∀ l, g.1 (Finsupp.single (i l) 1) = a ((Fintype.equivFin σ).symm l)) :
    IsUniformLocal fun ω α => linearForm q ι (a α) ω := by
  obtain ⟨g, hg⟩ := ha Fin.valEmbedding
  convert IsUniformLocal.locInProof (coordGt (σ := σ) hq
    (((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans ι)) (stableGLToRenaming q ι g) using 1
  funext ω α
  rw [← Equiv.symm_apply_apply (Fintype.equivFin σ) α, ← hg, ← matrixZModIdentity_2 ι hq, finsuppEqCoord]
  simp

theorem finsuppIdentityEquivFinGt {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceModP (a i)) : IsUniformLocal fun ω α => linearForm _ ι (a α) ω :=
  valEmbeddingLocGt ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) a
    (derivationIdentity _ (h.comp _ (Fintype.equivFin σ).symm.injective))

theorem signIdentityEquivFinGt {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : IsUniformLocal fun ω α => linearForm p ι (a α) ω := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine valEmbeddingLocGt ι (Fact.out : p.Prime).two_le a fun i => ?_
  obtain ⟨g, logHeightLeFinrank, hh⟩ := SymmCompCompSymmTheory.atTopIdentity_3 (a ∘ (Fintype.equivFin σ).symm)
    (h.comp _ (Fintype.equivFin σ).symm.injective) i
  exact ⟨⟨g, logHeightLeFinrank⟩, hh⟩

theorem zModIsUnit {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, digitAt p 0 (g l l') = 0) : P g := by
  have hnuImpl (x : ZMod (p ^ (n + 1))) : ¬IsUnit x ↔ digitAt p 0 x = 0 := by rw [isUnitIffZMod, not_not]
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
  have : IsLocalRing (ZMod (p ^ (n + 1))) := IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, hnuImpl] at ha hb ⊢
    rw [zModIdentity_5, ha, hb, add_zero]
  refine SymmCompCompSymmTheory.MatrixAlgCondition.induction (s := s) ⟨hu, fun g l l' c hc hg' => ?_⟩ h1 hg
    fun l hl l' hl' => (hnuImpl _).2 (hs l hl l' hl')
  have iter : ∀ w : ZMod (p ^ (n + 1)), (∀ g, P g → P (g.updateRow l (g l + w • g l'))) →
      ∀ (k : ℕ) g, P g → P (g.updateRow l (g l + ((k : ZMod (p ^ (n + 1))) * w) • g l')) := by
    intro w hw k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      convert hw _ (ih g hg) using 1
      ext i j
      by_cases hi : i = l
      · subst hi; simp [Matrix.updateRow_apply, Ne.symm hc.1]; ring
      · simp [Matrix.updateRow_apply, hi]
  by_cases hslImpl : l ∈ s ∧ l' ∉ s
  · obtain ⟨k', hk'⟩ := zModDvdX ((hnuImpl c).1 (hc.2 hslImpl.1 hslImpl.2))
    have := iter p (fun g hg => hp g l l' hc.1 hg) k'.val g hg'
    rwa [ZMod.natCast_zmod_val, mul_comm k' (p : ZMod (p ^ (n + 1))), ← hk'] at this
  · have := iter 1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g hg'
    rwa [mul_one, ZMod.natCast_zmod_val] at this

end SubgroupCoreConditionCondition

def onePointZMod {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def onePointZMod_2 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

private def onePointZMod_39 {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

theorem zModInfty {p q : ℕ} [NeZero q] {E₁ E₂ : MixedSampleSpace → ZMod q} (h : IsUniformLocal (pairVariables E₁ E₂))
    (s : OnePoint (ZMod p)) :
    IsUniformLocal (pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) ∧
      IsDeterminedBy (pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) (pairVariables E₁ E₂) ∧
      IsDeterminedBy (pairVariables E₁ E₂) (pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) := by
  rw [show pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s) = fun ω => onePointZMod_39 s (pairVariables E₁ E₂ ω) by
    induction s using OnePoint.rec <;> rfl]
  exact ⟨ExportDependsOnTheory.submoduleIndep h _, fun _ _ => congrArg _,
    fun _ _ hω => (onePointZMod_39 s).injective hω⟩

end ArithmeticProofFramework.ResidueGeometry
