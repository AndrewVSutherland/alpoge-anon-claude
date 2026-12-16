import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace baseHbase_2

def ProjectiveVarietiesCondition_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (a : PadicAlgCl p) (A B C : F → F) : Prop :=
  (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
  (∀ ρ, IntegralIdentityLogCondition c a ρ → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (subalgebraInProof c a → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, subalgebraInProof c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1

def mulEqSubring {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (s : A.I × PadicAlgCl p) : (F → F) × (F → F) × (F → F) :=
  if h : ∃ T : (F → F) × (F → F) × (F → F), ProjectiveVarietiesCondition_5 (A.H s.1).tosubmoduleInProof_22 s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)

def liftAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (s : A.I × PadicAlgCl p) : F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (mulEqSubring A s).1 (mulEqSubring A s).2.1 (mulEqSubring A s).2.2 ((A.H s.1).δ s.2)

theorem unfoldDifPos (hS : SubmoduleConditionDetCondition) {p : ℕ} [Fact p.Prime] (hp : p = 2) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    (A : GenIndexLocRedData l D) (hA : A.AtTopMeasureCondition) (s : A.I × PadicAlgCl p) (hs : subalgebraInProof (A.c s.1) s.2 ∨ s.2 = 0) :
    ProjectiveVarietiesCondition_5 (A.H s.1).tosubmoduleInProof_22 s.2 (mulEqSubring A s).1 (mulEqSubring A s).2.1 (mulEqSubring A s).2.2 := by
  have hex : ∃ T : (F → F) × (F → F) × (F → F), ProjectiveVarietiesCondition_5 (A.H s.1).tosubmoduleInProof_22 s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, elimSym_2, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).tosubmoduleInProof_22 he elimSym_2 hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold mulEqSubring
  rw [dif_pos hex]
  exact hex.choose_spec

theorem multiplicativeEqR_7 (r : ℝ) (s : ℤ) :
    logLeNatAbs (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem primrecSuccIdentity_169 (r : ℝ) (s : ℤ) :
    primrecSucc (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem multiplicativeIdentity_20 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem multiplicativeIdentity_21 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem primrecSuccIdentity_119 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ ∧ primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ ∧ logLeNatAbs γ⁻¹ = -logLeNatAbs γ ∧ primrecSucc γ⁻¹ = -primrecSucc γ ∧
    (γ ≤ δ ↔ logLeNatAbs γ < logLeNatAbs δ ∨ (logLeNatAbs γ = logLeNatAbs δ ∧ primrecSucc δ ≤ primrecSucc γ)) ∧
    (logLeNatAbs γ = logLeNatAbs δ → primrecSucc γ = primrecSucc δ → γ = δ) ∧ logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := multiplicativeIdentity_20 γ hγ
  obtain ⟨b, n, rfl⟩ := multiplicativeIdentity_20 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, multiplicativeEqR_7, multiplicativeEqR_7, multiplicativeEqR_7]
  · rw [hmul, primrecSuccIdentity_169, primrecSuccIdentity_169, primrecSuccIdentity_169]
    ring
  · rw [hinv, multiplicativeEqR_7, multiplicativeEqR_7]
  · rw [hinv, primrecSuccIdentity_169, primrecSuccIdentity_169]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, multiplicativeEqR_7,
      multiplicativeEqR_7, primrecSuccIdentity_169, primrecSuccIdentity_169]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [multiplicativeEqR_7, multiplicativeEqR_7, primrecSuccIdentity_169, primrecSuccIdentity_169]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [multiplicativeIdentity_21, multiplicativeEqR_7]
  · rw [multiplicativeIdentity_21, primrecSuccIdentity_169]
    simp

theorem mapZeroZeroLeLe_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.finsuppStrictBound x ≤ S.finsuppStrictBound y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.finsuppStrictBound x ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hx
    have hy0 : S.finsuppStrictBound y ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have distInProof_13 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := primrecSuccIdentity_119 _ _ hxd distInProof_13
    obtain ⟨-, -, -, -, hle0, hCastNonnegIdentity_4, -, -⟩ := primrecSuccIdentity_119 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact hle0.2 (Or.inl h)
    · exact (hCastNonnegIdentity_4 h ((S.hPrimrecSuccEqZero x).trans (S.hPrimrecSuccEqZero y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.finsuppStrictBound (p : F) ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, oneMemPow⟩ := primrecSuccIdentity_119 1 (S.finsuppStrictBound (p : F)) one_ne_zero h0
    have hlg : logLeNatAbs (S.finsuppStrictBound (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, oneMemPow, S.hPrimrecSuccEqZero]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, h1Impl, -⟩ := primrecSuccIdentity_119 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', h1Impl, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem dirInProof_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    {base : Set F} {T : A.I × PadicAlgCl p → Set F} (N : InjInjectiveCatData A base T)
    (h : ∃ x, Nonempty (N.S x).Dir) (x : N.V) : Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩

theorem liftAlgebraMap_2 {p : ℕ} [Fact p.Prime] (hp : p = 2) (hF : AevalIdentityCondition_3) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} (S : DualNumberInProof 2 (PadicAlgCl p) F D)
    (d : S.Dir) {z : F} {c a : PadicAlgCl p} (H : submoduleInProof_22 D z c) (A B C : F → F) (hd : ProjectiveVarietiesCondition_5 H a A B C)
    (hodd : Odd (primrecSucc (S.w d (z - algebraMap _ F a))))
    (logInProof_154 : ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    BoundMaxOfFnData (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2 : S.w d (2 : F) < 1 := by
    have hB := (mapZeroZeroLeLe_2 S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨logInProof_154 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, logInProof_154 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    logInProof_154 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩

theorem primrecSuccIff_13 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem primrecSuccIdentity_15 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem aLeOne_3 {a : Γ} (h0 : logLeNatAbs a = 0) (h1 : 0 ≤ primrecSucc a) : a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (primrecSuccIff_13 ha one_ne_zero).2
      (.inr ⟨by rw [h0, primrecSuccIdentity_15.1], by rw [primrecSuccIdentity_15.2]; exact h1⟩)

theorem aEqOne_10 {a : Γ} (ha : a ≠ 0) (h0 : logLeNatAbs a = 0) (h1 : primrecSucc a = 0) : a = 1 :=
  le_antisymm (aLeOne_3 h0 h1.ge)
    ((primrecSuccIff_13 one_ne_zero ha).2 (.inr ⟨by rw [h0, primrecSuccIdentity_15.1],
      by rw [primrecSuccIdentity_15.2, h1]⟩))

theorem algebraMapEqOne_56 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  aEqOne_10 ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)

theorem algebraMapLeOne_31 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_56 hu hc).le


theorem liftAlgebraMap_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (hfl : PairSpaceCondition D) (S : DualNumberInProof 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : ProjectiveVarietiesCondition_5 (A.H s.1).tosubmoduleInProof_22 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (base : Set F) (transcendentalAlgebraMap_9 : A.HyperbolicNumberFieldCondition base s (S.w d)) :
    SubalgebraBaseCondition S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := transcendentalAlgebraMap_9
  have hplImpl : ∀ b ∈ P, PlaceImpl (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => algebraMapLeOne_31 (hplImpl b hb) c }
  have hR : ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have algebraMapInProof_163 : ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).fueterPolyaConjectureStatement s.2 b x (hP b hb).1 (hx b hb)
  have h2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have hAddNeZero_3 : (2 : F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have hPadicAlgCl_15 : (2 : F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, algebraMapEqOne_56 (hplImpl b hb) two_ne_zero, inv_one]
  have normAddLe : A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he : A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b) + algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (algebraMapLeOne_31 (hplImpl b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact aLeOne_3 (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [aEqOne_10 ((Valuation.ne_zero_iff _).2 h0) ((hplImpl b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [map_inv₀,
        aEqOne_10 ((Valuation.ne_zero_iff _).2 h0) ((hplImpl b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA : A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB : B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC : C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (hplImpl b hb) g (hg b hb), algebraMapInProof_163 g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) normAddLe) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ hPadicAlgCl_15) hC) (algebraMapInProof_163 _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (algebraMapInProof_163 _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem hAddNeZero_3 hA) (algebraMapInProof_163 _ hA)
  · exact mul_mem (mul_mem (mul_mem hAddNeZero_3 normAddLe) hB) (algebraMapInProof_163 _ hB)
  · exact mul_mem (pow_mem hB 2) (algebraMapInProof_163 _ normAddLe)

theorem primrecSuccIff_31 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, logLeNatAbs (u g) = 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : u g ≤ u h ↔ primrecSucc (u h) ≤ primrecSucc (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(primrecSuccIdentity_119 (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp

theorem primrecSuccIff_8 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, logLeNatAbs (u g) = 0)
    {g : F} (hg : g ≠ 0) : u g ≤ 1 ↔ 0 ≤ primrecSucc (u g) := by
  have h1 := primrecSuccIff_31 u hu hg one_ne_zero
  rwa [map_one, (primrecSuccIdentity_119 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1

theorem primrecSuccIdentity_144 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : primrecSucc (γ ^ k) = k * primrecSucc γ := by
  induction k with
  | zero => simpa using (primrecSuccIdentity_119 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (primrecSuccIdentity_119 _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring

theorem primrecSuccIdentity_95 {γ : Γ} (hγ : γ ≠ 0) (n : ℤ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  cases n with
  | ofNat k => simpa using primrecSuccIdentity_144 hγ k
  | negSucc k =>
    rw [zpow_negSucc, (primrecSuccIdentity_119 _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, primrecSuccIdentity_144 hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem liftAlgebraMap_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (hfl : PairSpaceCondition D) (S : DualNumberInProof 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : ProjectiveVarietiesCondition_5 (A.H s.1).tosubmoduleInProof_22 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (subgroupInProof_10 : Set F) (hend : A.PlacePrimrecSuccCondition_2 subgroupInProof_10 s (S.w d)) :
    PlacePrimrecSuccCondition_2 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) subgroupInProof_10 d
      ((A.H s.1).u s.2) := by
  have hinImpl : subalgebraInProof (A.c s.1) s.2 := hend.1
  obtain ⟨hplImpl, hπ⟩ := (A.H s.1).place s.2 hinImpl
  have hlg : ∀ g, logLeNatAbs ((A.H s.1).u s.2 g) = 0 := hplImpl.1
  have hValueNeZero : A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [primrecSucc] at hπ
  have hNeInProof : ∀ x : F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have primrecSuccPolynomial : (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (primrecSuccIff_8 _ hlg hValueNeZero).2 (by rw [hπ]; norm_num)
  have h2 : (A.H s.1).u s.2 2 = 1 := by
    have h2K : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
    have ofMulPow_2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have memComplSingletonIff : (2 : F) ≠ 0 := by
      rw [ofMulPow_2]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := primrecSuccIdentity_119 1 1 one_ne_zero one_ne_zero
    refine (primrecSuccIdentity_119 _ _ (hNeInProof _ memComplSingletonIff) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, ofMulPow_2]
      exact hplImpl.2 2
  unfold PlacePrimrecSuccCondition_2
  refine ⟨hplImpl, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g hCastSuccIdentity
    have hg : g ≠ 0 := by
      rintro rfl
      exact hCastSuccIdentity (map_zero D)
    have hreg : ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ hplImpl x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (primrecSuccIff_8 _ hlg hCastSuccIdentity).1 (hreg g ((primrecSuccIff_8 _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with mvPolynomialSubalgebraOpens
      set n := primrecSucc (u g) with hn
      set e := g * π ^ (-n) with he
      have he0 : e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ hValueNeZero)
      have hValuationLtOne : u π ≠ 0 := hNeInProof _ hValueNeZero
      have hDerivEqMul : primrecSucc (u e) = 0 := by
        rw [he, map_mul, (primrecSuccIdentity_119 _ _ (hNeInProof _ hg) (hNeInProof _ (zpow_ne_zero _ hValueNeZero))).2.1, map_zpow₀,
          primrecSuccIdentity_95 hValuationLtOne, hπ, ← hn]
        ring
      have he1 : u e ≤ 1 := (primrecSuccIff_8 _ hlg he0).2 hDerivEqMul.ge
      have hgeImpl : g = e * π ^ n := by
        rw [he, mul_assoc, ← zpow_add₀ hValueNeZero, neg_add_cancel, zpow_zero, mul_one]
      have hAlgebraMapIdentity_93 : D g = D e * π ^ n + e * ((n : F) * (π ^ (n - 1) * D π)) := by
        conv_lhs => rw [hgeImpl]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1 : u (n : F) ≤ 1 := by
        by_cases hn0Impl : (n : F) = 0
        · rw [hn0Impl, map_zero]
          exact zero_le
        · refine (primrecSuccIff_8 _ hlg hn0Impl).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (hplImpl.2 _).ge
      have integerInProof_25 : u (D π) ≤ 1 := hreg π primrecSuccPolynomial
      have hpn : π ^ n = π ^ (n - 1) * π := by
        rw [← zpow_add_one₀ hValueNeZero, sub_add_cancel]
      have hb : u (D g) ≤ u (π ^ (n - 1)) := by
        rw [hAlgebraMapIdentity_93]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π ^ (n - 1))]
          calc u (D e) * (u (π ^ (n - 1)) * u π) ≤ u (π ^ (n - 1)) * u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' primrecSuccPolynomial
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n : F), Valuation.map_mul u (π ^ (n - 1))]
          calc u e * (u (n : F) * (u (π ^ (n - 1)) * u (D π)))
              ≤ u (n : F) * (u (π ^ (n - 1)) * u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π ^ (n - 1)) * u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' integerInProof_25
      have subgroupZMod_3 := (primrecSuccIff_31 _ hlg hCastSuccIdentity (zpow_ne_zero _ hValueNeZero)).1 hb
      rw [map_zpow₀, primrecSuccIdentity_95 hValuationLtOne, hπ] at subgroupZMod_3
      linarith
  · intro g
    rw [hδ]
    have hc : ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x hinImpl).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 hinImpl
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with mvPolynomialSubalgebraOpens
    set δ := (A.H s.1).δ s.2 with hAddIdentity_8
    have ha : u (A' g) ^ 2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb : u π * u (B' g) ^ 2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc : u (C' g) ≤ u g := (hP g).2.2
    have t1 : u (2 * A' g * δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g) * u (δ (A' g)) ≤ u (A' g) * u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g) ^ 2 := (sq _).symm
        _ ≤ u g := ha
    have t2 : u (2 * π * B' g * δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π * u (B' g) * u (δ (B' g)) ≤ u π * u (B' g) * u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have t3Impl : u (B' g ^ 2 * δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g) ^ 2 * u (δ π) ≤ u (B' g) ^ 2 * u π := mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := mul_comm _ _
        _ ≤ u g := hb
    have hX : u ((δ g - 2 * A' g * δ (A' g) - 2 * π * B' g * δ (B' g) - B' g ^ 2 * δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) t3Impl
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(hend.2 g hg).1, (hend.2 g hg).2.1⟩

theorem liftAlgebraMap_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (hfl : PairSpaceCondition D) (S : DualNumberInProof 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : ProjectiveVarietiesCondition_5 (A.H s.1).tosubmoduleInProof_22 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (subgroupInProof_10 : Set F) (hend : A.PlacePrimrecSuccCondition_2 subgroupInProof_10 s (S.w d)) :
    ValuationPlaceCondition S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) subgroupInProof_10 d :=
  ⟨_, liftAlgebraMap_3 A hfl S d s A' B' C' hd hδ subgroupInProof_10 hend⟩

theorem leAntisymmEq_8 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.finsuppStrictBound x = S.finsuppStrictBound y :=
  le_antisymm ((mapZeroZeroLeLe_2 S d).1 x y h.le) ((mapZeroZeroLeLe_2 S d).1 y x h.ge)

theorem maxConditionAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DualNumberInProof 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : submoduleInProof_22 D z c) (A B C : F → F) (hd : ProjectiveVarietiesCondition_5 H a A B C)
    (hodd : Odd (primrecSucc (S.w d (z - algebraMap _ F a))))
    (logInProof_154 : ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    MaxCondition_4 S.finsuppStrictBound (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (mapZeroZeroLeLe_2 S d).1
  have fromBlocksEqCardIdentity : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]
  have ht0Impl : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, fromBlocksEqCardIdentity] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0Impl
  refine ⟨ht0Impl, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have hNeInProof : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg primrecSucc heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (primrecSuccIdentity_119 _ _ hwx hwx).2.1, (primrecSuccIdentity_119 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (primrecSuccIdentity_119 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) hNeInProof
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact leAntisymmEq_8 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact leAntisymmEq_8 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact logInProof_154 _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2

theorem algebraMapBound_22 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (w : Valuation F Γ) (logInProof_154 : ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply logInProof_154
  intro ρ hρ
  have kInProof : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.algebraicIndependentIdentity a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have hvImpl : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have hNeInProof : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact kInProof
    rw [div_eq_one_iff_eq hNeInProof] at hg
    exact hg
  have hl := H.evalBoundInProof a ρ hρ g
  rw [map_mul, map_mul, hvImpl]
  rw [map_mul] at hl
  exact hl

theorem mulIdentity_1273 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : FieldCharZeroCharZeroQuotData S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.finsuppStrictBound (D (τ d)) * S.finsuppStrictBound t = S.finsuppStrictBound (τ d) * S.finsuppStrictBound (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (mapZeroZeroLeLe_2 S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.finsuppStrictBound (τ d)), mul_comm (S.finsuppStrictBound (D (τ d)))]
  exact h2

theorem primrecSuccDistinct_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : FieldCharZeroCharZeroQuotData S t) (hDt : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      primrecSucc (S.w d g) + primrecSucc (S.w d (D (τ d))) ≤ primrecSucc (S.w d (D g)) + primrecSucc (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact hDt (map_zero D)
  have hCastSuccIdentity : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hDt))
      heq.symm
  refine ⟨hCastSuccIdentity, ?_⟩
  obtain ⟨inlInProof_57, hPadicAlgCl_19⟩ := hτ d
  have hrel := mulIdentity_1273 S t hB τ hlip d
  have hw0 : S.finsuppStrictBound (D g * τ d) = S.finsuppStrictBound (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.finsuppStrictBound (D g) * S.finsuppStrictBound (τ d) * S.finsuppStrictBound t = (S.finsuppStrictBound (D g) * S.finsuppStrictBound t) * S.finsuppStrictBound (τ d) := by ac_rfl
      _ = S.finsuppStrictBound g * (S.finsuppStrictBound (τ d) * S.finsuppStrictBound (D t)) := by rw [heq]; ac_rfl
      _ = S.finsuppStrictBound g * S.finsuppStrictBound (D (τ d)) * S.finsuppStrictBound t := by rw [← hrel]; ac_rfl
  have hlg : logLeNatAbs (S.w d (D g * τ d)) = logLeNatAbs (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hCastSuccIdentity inlInProof_57)
  have n2Impl : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hPadicAlgCl_19)
  rcases ((primrecSuccIdentity_119 _ _ n1 n2Impl).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (primrecSuccIdentity_119 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hPadicAlgCl_19)).2.1,
      (primrecSuccIdentity_119 _ _ ((Valuation.ne_zero_iff _).2 hCastSuccIdentity) ((Valuation.ne_zero_iff _).2 inlInProof_57)).2.1]
      at h
    linarith

theorem primrecSuccNonneg_63 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : FieldCharZeroCharZeroQuotData S t) (hDt : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t)) (d : S.Dir)
    (hz : primrecSucc (S.w d g) = 0) : 0 ≤ primrecSucc (S.w d (D g)) := by
  have hCastSuccIdentity := (primrecSuccDistinct_8 S t hB hDt τ hτ hlip g hg heq d).1
  have hValuationDistinct_8 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hValuationDistinct_8 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := primrecSuccIdentity_119 (1 : Γ) 1 one_ne_zero one_ne_zero
  have hAddEqSize : logLeNatAbs (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have hAlgebraMapIdentity_93 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hAlgebraMapIdentity_156 : S.finsuppStrictBound (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have hPrimrecSuccEqConst : primrecSucc (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have hAlgebraMapNeValuation_3 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have hOneLeWd : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have hNeInProof : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (primrecSuccIdentity_119 _ _ hNeInProof one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, hAlgebraMapIdentity_156, hAddEqSize]
    · rw [map_mul, (primrecSuccIdentity_119 _ _ hAlgebraMapNeValuation_3 ((Valuation.ne_zero_iff _).2 hg)).2.1, hPrimrecSuccEqConst, hz,
        hPrimrecSuccIdentity_4, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq hOneLeWd)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have isHomogeneousTotalDegree_4 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, hAlgebraMapIdentity_93]
  have listHeightLog : h ≠ 0 := by
    intro h0
    have := isHomogeneousTotalDegree_4
    rw [h0, map_zero] at this
    exact mul_ne_zero hci hCastSuccIdentity this.symm
  have hValuationDistinct_28 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 listHeightLog
  have hByIdentity_96 : logLeNatAbs (S.w d h) ≤ 0 := by
    rcases ((primrecSuccIdentity_119 _ _ hValuationDistinct_28 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have hValuationDistinct_16 : S.finsuppStrictBound h ≤ 1 := by
    refine ((primrecSuccIdentity_119 _ _ ((Valuation.ne_zero_iff _).2 listHeightLog) one_ne_zero).2.2.2.2.1).2 ?_
    rw [hAddEqSize, hPrimrecSuccIdentity_4, S.hPrimrecSuccEqZero, ← S.size d]
    rcases lt_or_eq_of_le hByIdentity_96 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have hValuationDistinct_29 : S.finsuppStrictBound (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 hDt
  have hMulIdentity_183 : S.finsuppStrictBound (D h * t) = S.finsuppStrictBound (D t) := by
    rw [isHomogeneousTotalDegree_4, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, hAlgebraMapIdentity_156, one_mul]
  have hbdImpl : S.finsuppStrictBound (D h * t) ≤ S.finsuppStrictBound h * S.finsuppStrictBound (D t) := hB.2 h
  have hbd2 : S.finsuppStrictBound h * S.finsuppStrictBound (D t) ≤ S.finsuppStrictBound (D t) := mul_le_of_le_one_left' hValuationDistinct_16
  have hMulIdentity_144 : S.finsuppStrictBound (D h * t) = S.finsuppStrictBound h * S.finsuppStrictBound (D t) :=
    le_antisymm hbdImpl (by rw [hMulIdentity_183]; exact hbd2)
  have hPadicAlgCl_5 : S.finsuppStrictBound h = 1 := by
    apply mul_right_cancel₀ hValuationDistinct_29
    rw [one_mul, ← hMulIdentity_144, hMulIdentity_183]
  have hPrimrecSuccEqBy : 1 ≤ primrecSucc (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((primrecSuccIdentity_119 _ _ one_ne_zero hValuationDistinct_28).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [hAddEqSize, S.size, hPadicAlgCl_5, hAddEqSize]
    · rw [hPrimrecSuccIdentity_4]; omega
  obtain ⟨-, hk⟩ := primrecSuccDistinct_8 S t hB hDt τ hτ hlip h listHeightLog hMulIdentity_144 d
  have hPrimrecSuccIdentity_8 : primrecSucc (S.w d (D h)) = primrecSucc (S.w d (D g)) := by
    rw [isHomogeneousTotalDegree_4, map_mul, (primrecSuccIdentity_119 _ _ hAlgebraMapNeValuation_3 ((Valuation.ne_zero_iff _).2 hCastSuccIdentity)).2.1, hPrimrecSuccEqConst,
      zero_add]
  have := h1 d
  linarith

theorem primrecSuccLtOrEqOfLe {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : FieldCharZeroCharZeroQuotData S t) (hDt : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 0) : PrimrecSuccBaseCondition S X := by
  refine ⟨t, hB, hDt, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := primrecSuccDistinct_8 S t hB hDt τ hτ hlip g hg heq d
  have ha : primrecSucc (S.w d g) - 1 ≤ primrecSucc (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun hValuationDistinct_19 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le hValuationDistinct_19 with hpos | hzeroImpl
    · linarith
    · exact primrecSuccNonneg_63 S t hB hDt τ hτ hlip h1 g hg heq d hzeroImpl.symm
  · have := h0 d hX
    linarith

theorem primrecSuccIff_10 (γ : Γ) (hγ : γ ≠ 0) (hl : logLeNatAbs γ = 0) : primrecSucc γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [logLeNatAbs] using hl
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy : ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have : Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl

theorem primrecSuccIff_53 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (hvImpl : PlaceImpl K v) (g : F) (hg : g ≠ 0) : primrecSucc (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have hNeInProof : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [primrecSuccIff_10 (v g) hNeInProof (hvImpl.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr hNeInProof)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem iffValuationNeZeroIff_6 {F : Type} [Field F] (v : Valuation F Γ) (g : F) (hg : g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have hNeInProof : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr hNeInProof), not_le]

theorem primrecSuccIff_28 {K F : Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (hvImpl : PlaceImpl K v) (hv' : PlaceImpl K v') (h : ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g : F) :
    (primrecSucc (v g) ≠ 0 ↔ primrecSucc (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg : g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, primrecSuccIff_53 v hvImpl g hg, primrecSuccIff_53 v' hv' g hg, h g, h g⁻¹]
  · rw [iffValuationNeZeroIff_6 v g hg, iffValuationNeZeroIff_6 v' g hg, h g⁻¹]

theorem padicAlgClBound (p : ℕ) [hp : Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ := by
  have h : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ = ‖((n : ℕ) : ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2 : p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le

theorem algebraMapBound_47 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D) (s : A.I × PadicAlgCl p)
    {w : Valuation F Γ} (logInProof_154 : A.SubmoduleMatrixCondition_3 s w) (x c : PadicAlgCl p) (hc : c ≠ 0)
    (hx : ‖x‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2 : ℕ) : F) * w (algebraMap _ F c) := by
  have h2 : ((2 : ℕ) : F) = algebraMap _ F ((2 : ℕ) : PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply logInProof_154.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have hNeInProof : ((2 : ℕ) : PadicAlgCl p) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1 : V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3 : V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hNeInProof
  have hlg : logLeNatAbs (V (algebraMap _ F x)) ≤
      logLeNatAbs (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have subgroupZMod_3 : primrecSucc (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) ≤
      primrecSucc (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(primrecSuccIdentity_119 _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, subgroupZMod_3⟩

theorem padicAlgClSubgroup {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (S : DualNumberInProof 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (hδ : S.δ d = (A.H s.1).δ s.2) (logInProof_154 : A.SubmoduleMatrixCondition_3 s (S.w d)) (subgroupInProof_10 : Set F)
    (hend : A.PlacePrimrecSuccCondition_2 subgroupInProof_10 s (S.w d)) (v : Valuation F Γ) (hvImpl : PlaceImpl (PadicAlgCl p) v)
    (hValuationIff : ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    generatorsCondition 2 (PadicAlgCl p) subgroupInProof_10 (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with starProjectionInProof
  have hu : PlaceImpl (PadicAlgCl p) u := ((A.H s.1).place s.2 hend.1).1
  have hJImpl := primrecSuccIff_28 v u hvImpl hu hValuationIff
  refine ⟨fun g hg => ⟨fun h => (hValuationIff g).2 ((hend.2 g hg).2.1 h), fun c hc h =>
    (hend.2 g hg).2.2 c hc ((hJImpl (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', ht1Impl, ht2Impl⟩ := ((A.H s.1).centre s.2 g hend.1).2 c hc ((hJImpl _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (hJImpl _).2.2 ht1Impl
  · rw [hδ, (A.H s.1).coeffEqSupport, ← map_sub]
    exact algebraMapBound_47 A s logInProof_154 (t' - c * l c) c hc
      (ht2Impl.trans (mul_le_mul_of_nonneg_right (padicAlgClBound p) (norm_nonneg _)))

theorem valueNeZero_389 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (hA : A.AtTopMeasureCondition) (hfl : PairSpaceCondition D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)

end baseHbase_2

theorem baseHbase_2 : DerivationConditionCondition_2 := by
  intro hN hS hF p _ F _ _ D hp l A sinInProof_4 hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have hz0Impl : D (A.z (A.polynomialInProof ⟨A.root, t0 true⟩).1) ≠ 0 := baseHbase_2.valueNeZero_389 A sinInProof_4 hfl _
  let base' : Set F := insert (A.z (A.polynomialInProof ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub : ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (baseHbase_2.liftAlgebraMap A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir : ∀ x, Nonempty (N.S x).Dir := by
    apply baseHbase_2.dirInProof_7 A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using hz0Impl)
    exact ⟨x, ⟨d⟩⟩
  have logInProof_154 : ∀ x (d : (N.S x).Dir), A.SubmoduleMatrixCondition_3 (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.mvPolynomialEqLam ⟨x, d⟩).1
  have hδ : ∀ x (d : (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.mvPolynomialEqLam ⟨x, d⟩).2.1
  have hdec : ∀ x (d : (N.S x).Dir),
      baseHbase_2.ProjectiveVarietiesCondition_5 (A.H (N.src ⟨x, d⟩).1).tosubmoduleInProof_22 (N.src ⟨x, d⟩).2
      (baseHbase_2.mulEqSubring A (N.src ⟨x, d⟩)).1 (baseHbase_2.mulEqSubring A (N.src ⟨x, d⟩)).2.1
      (baseHbase_2.mulEqSubring A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => baseHbase_2.unfoldDifPos hS rfl A sinInProof_4 _ (logInProof_154 x d).1
  have hq : ∀ x (d : (N.S x).Dir), baseHbase_2.liftAlgebraMap A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (baseHbase_2.mulEqSubring A (N.src ⟨x, d⟩)).1 (baseHbase_2.mulEqSubring A (N.src ⟨x, d⟩)).2.1
        (baseHbase_2.mulEqSubring A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key : ∀ x (d : (N.S x).Dir),
      T ((N.S x).δ d) (baseHbase_2.liftAlgebraMap A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz : ∀ x (d : (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have hNeInProof : ∀ x (d : (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (logInProof_154 x d).2.1
    rw [h, map_zero] at this
    simp [primrecSucc] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => baseHbase_2.liftAlgebraMap A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    evalInProof_2 := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    levelSeven := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact baseHbase_2.liftAlgebraMap_2 rfl hF (N.S x) d (A.H _).tosubmoduleInProof_22 _ _ _ (hdec x d)
      (logInProof_154 x d).2.1 (logInProof_154 x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := baseHbase_2.liftAlgebraMap_5 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (hdec x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (baseHbase_2.liftAlgebraMap_6 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (hdec x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine baseHbase_2.primrecSuccLtOrEqOfLe (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact baseHbase_2.maxConditionAlgebraMap (N.S x) d0 (A.H _).tosubmoduleInProof_22 _ _ _ (hdec x d0) (logInProof_154 x d0).2.1
        (logInProof_154 x d0).2.2
    · intro g
      rw [← map_mul]
      exact (baseHbase_2.mapZeroZeroLeLe_2 (N.S x) d0).1 _ _
        (baseHbase_2.algebraMapBound_22 (A.H _).tosubmoduleInProof_22 _ (logInProof_154 x d0).2.2 g)
    · rw [hDz]
      exact baseHbase_2.valueNeZero_389 A sinInProof_4 hfl _
    · intro d
      refine ⟨hNeInProof x d, ?_⟩
      rw [hDz]
      exact baseHbase_2.valueNeZero_389 A sinInProof_4 hfl _
    · intro d g
      exact baseHbase_2.algebraMapBound_22 (A.H _).tosubmoduleInProof_22 _ (logInProof_154 x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.mvPolynomialEqLam ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc : N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.subCard x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v hvImpl ⟨g, hg, subgroupZMod_3⟩
    obtain ⟨i, a, hinImpl, hValuationIff⟩ := A.all v hvImpl ⟨g, subgroupZMod_3⟩
    have hPrimrecSuccEqZero_8 : primrecSucc ((A.H i).u a g) ≠ 0 :=
      (baseHbase_2.primrecSuccIff_28 v _ hvImpl ((A.H i).place a hinImpl).1 hValuationIff g).1.1 subgroupZMod_3
    obtain ⟨⟨x, d⟩, constantZeroNumberField, hend⟩ := N.marks i a hinImpl ⟨g, hsub g hg, hPrimrecSuccEqZero_8⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← constantZeroNumberField] at hend
    have hCardIdentity_52 : ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [constantZeroNumberField]
      exact hValuationIff
    exact baseHbase_2.padicAlgClSubgroup A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (logInProof_154 x d) _ hend v hvImpl
      hCardIdentity_52
  · refine ⟨fun c => c * l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).coeffEqSupport]
  · rintro v hvImpl ⟨g, hg, subgroupZMod_3⟩
    obtain ⟨i, a, hinImpl, hValuationIff⟩ := A.all v hvImpl ⟨g, subgroupZMod_3⟩
    have hPrimrecSuccEqZero_8 : primrecSucc ((A.H i).u a g) ≠ 0 :=
      (baseHbase_2.primrecSuccIff_28 v _ hvImpl ((A.H i).place a hinImpl).1 hValuationIff g).1.1 subgroupZMod_3
    obtain ⟨⟨x, d⟩, constantZeroNumberField, hend⟩ := N.marks i a hinImpl ⟨g, hsub g hg, hPrimrecSuccEqZero_8⟩
    refine ⟨x, d, (A.H i).u a, hValuationIff, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← constantZeroNumberField] at hend
    have hu : (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [constantZeroNumberField]
    rw [hu]
    exact baseHbase_2.liftAlgebraMap_3 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (hdec x d)
      (hδ x d) _ hend

end Arithmetic.FourTermFunctionFields
