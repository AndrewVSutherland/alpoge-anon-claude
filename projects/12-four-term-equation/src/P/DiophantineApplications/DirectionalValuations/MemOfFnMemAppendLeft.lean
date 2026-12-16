import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace resolveLeft_2

variable {F : Type} [Field F]

def subringInProof_17 (L : List F) (B : ℕ) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i}

lemma gNeZero_5 {L : List F} {B : ℕ} {g : F} (hg : g ∈ subringInProof_17 L B) : g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h

lemma subringInclusion_4 {L : List F} {B B' : ℕ} (h : B ≤ B') : subringInProof_17 L B ⊆ subringInProof_17 L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩

lemma subringSubsetUnivImage {L : List F} {B : ℕ} (h : B ≤ 400) : subringInProof_17 L B ⊆ univImage 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩

lemma subringMembership_82 (L : List F) : (1 : F) ∈ subringInProof_17 L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩

lemma xMemSubring_3 {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) : x ∈ subringInProof_17 L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have : j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma mulMemSubring_2 {L : List F} {B1Impl B2Impl : ℕ} {g h : F} (hg : g ∈ subringInProof_17 L B1Impl) (hh : h ∈ subringInProof_17 L B2Impl) :
    g * h ∈ subringInProof_17 L (B1Impl + B2Impl) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

lemma subringMembership_115 {L : List F} {B : ℕ} {g : F} (hg : g ∈ subringInProof_17 L B) : g⁻¹ ∈ subringInProof_17 L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

variable (L : List F) (w w' : Valuation F Γ)

def R (B : ℕ) (x x' : Γ) : Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ subringInProof_17 L B, x = w g ∧ x' = w' g

def UnivImageCondition : Prop := ∀ g ∈ univImage 400 L, (w g ≤ 1 ↔ w' g ≤ 1)

variable {L w w'}

lemma addLeAddRightLe {B B' : ℕ} (h : B ≤ B') {x x' : Γ} (hx : R L w w' B x x') : R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, subringInclusion_4 h hg, rfl, rfl⟩

lemma matrixEqOne_45 : R L w w' 0 1 1 := Or.inr ⟨1, subringMembership_82 L, by simp, by simp⟩

lemma inrInProof_36 {x : F} (hx : x ∈ L) : R L w w' 1 (w x) (w' x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, xMemSubring_3 hx h0, rfl, rfl⟩

lemma mulMemAdd_3 {B1Impl B2Impl : ℕ} {x x' y y' : Γ} (hx : R L w w' B1Impl x x') (hy : R L w w' B2Impl y y') :
    R L w w' (B1Impl + B2Impl) (x * y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g * h, mulMemSubring_2 hg hh, by simp, by simp⟩

lemma inrSubringMembership {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, subringMembership_115 hg, by simp, by simp⟩

lemma divEqMulInv_3 {B1Impl B2Impl : ℕ} {x x' y y' : Γ} (hx : R L w w' B1Impl x x') (hy : R L w w' B2Impl y y') :
    R L w w' (B1Impl + B2Impl) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mulMemAdd_3 hx (inrSubringMembership hy)

lemma succPowSucc_5 {B : ℕ} {x x' : Γ} (n : ℕ) (hx : R L w w' B x x') :
    R L w w' (n * B) (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using (matrixEqOne_45 : R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact mulMemAdd_3 ih hx

lemma matrixEqZero_22 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [gNeZero_5 hg]

lemma iffKeySubringMembership (hA : UnivImageCondition L w w') {B1Impl B2Impl : ℕ} (hB : B1Impl + B2Impl ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B1Impl x x') (hy : R L w w' B2Impl y y') : x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [gNeZero_5 hg]
  have h0 := gNeZero_5 hh
  have key := hA (g * h⁻¹) (subringSubsetUnivImage hB (mulMemSubring_2 hg (subringMembership_115 hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key

lemma iffNotLe_4 (hA : UnivImageCondition L w w') {B1Impl B2Impl : ℕ} (hB : B1Impl + B2Impl ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B1Impl x x') (hy : R L w w' B2Impl y y') : x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, iffKeySubringMembership hA (by omega) hy hx]

lemma arrIdentityIdentity (hA : UnivImageCondition L w w') {B1Impl B2Impl : ℕ} (hB : B1Impl + B2Impl ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B1Impl x x') (hy : R L w w' B2Impl y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, iffKeySubringMembership hA hB hx hy, iffKeySubringMembership hA (by omega) hy hx]

lemma maxInProof_97 {B : ℕ} {x x' y y' : Γ} (hxy : x ≤ y ↔ x' ≤ y')
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx

lemma maxInProof_100 (hA : UnivImageCondition L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') :=
  maxInProof_97 (iffKeySubringMembership hA hB hx hy) hx hy

lemma minInProof_10 (hA : UnivImageCondition L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (min x y) (min x' y') := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((iffKeySubringMembership hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((iffKeySubringMembership hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy

lemma idealIdentity_64 (hA : UnivImageCondition L w w') {B : ℕ} (hB : B + B ≤ 400) {ι : Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf : ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle : ∀ d, f' d ≤ f' c := fun d =>
    (iffKeySubringMembership hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c

lemma reduceIteInProof {B : ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') {a a' b b' : Γ}
    (ha : R L w w' B a a') (hb : R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h : p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb

lemma prodUnivFour_2 {B : ℕ} (f f' : Fin 4 → Γ) (hf : ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B + B + B + B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact mulMemAdd_3 (mulMemAdd_3 (mulMemAdd_3 (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma propextEq {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a ↔ Q a) (h : ∃ a, P a)
    (h' : ∃ a, Q a) : h.choose = h'.choose := by
  have : P = Q := funext fun a => propext (hPQ a)
  subst this; rfl

section memOfFn

variable {K : Type} [Field K] [Algebra K F]

def TwoFamGenSymData (D : Derivation K F F) (δ : F → F) (L : List F) (v : Fin 4 → F) : Prop :=
  ∀ i j k, v i ∈ L ∧ v i + v j ∈ L ∧ subringIdentity D (v i / v j) ∈ L ∧ jjImpl D δ (v i / v k) (v j / v k) ∈ L

variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}

lemma TwoFamGenSymData.comp {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v) (f : Fin 4 → Fin 4) : TwoFamGenSymData D δ L (v ∘ f) :=
  fun i j k => hvImpl (f i) (f j) (f k)

lemma TwoFamGenSymData.toFunInvFun {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v) (i : Fin 3) : TwoFamGenSymData D δ L (toFunInvFun i v) :=
  hvImpl.comp (Equiv.swap 1 i.succ)

omit [Field F] in
lemma equivIdentity_13 (v : Fin 4 → F) : existsFrameFlat v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

lemma TwoFamGenSymData.existsFrameFlat {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v) : TwoFamGenSymData D δ L (existsFrameFlat v) := by
  rw [equivIdentity_13]; exact hvImpl.comp _

variable (hA : UnivImageCondition L w w') {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v)
include hA hvImpl

lemma unfoldIdealIdentity_2 : R L w w' 1 (maxCoordinateValuation w v) (maxCoordinateValuation w' v) := by
  unfold maxCoordinateValuation; exact idealIdentity_64 hA (by norm_num) _ _ fun i => inrInProof_36 (hvImpl i i i).1

lemma unfoldMapMul_5 (i j : Fin 4) : R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact addLeAddRightLe (by norm_num) (divEqMulInv_3 (mulMemAdd_3 (mulMemAdd_3 (inrInProof_36 (hvImpl i j i).1) (inrInProof_36 (hvImpl j i i).1))
    (succPowSucc_5 7 (inrInProof_36 (hvImpl i j i).2.2.1))) (succPowSucc_5 2 (unfoldIdealIdentity_2 hA hvImpl)))

lemma unfoldIdealIdentity_3 : R L w w' 11 (maxWronskianRatio D w v) (maxWronskianRatio D w' v) := by
  unfold maxWronskianRatio; exact idealIdentity_64 hA (by norm_num) _ _ fun c => unfoldMapMul_5 hA hvImpl c.1 c.2

lemma nonnegativeInProof_4 : R L w w' 11 (pairedWronskianRatio D w v) (pairedWronskianRatio D w' v) := by
  unfold pairedWronskianRatio; exact maxInProof_100 hA (by norm_num) (unfoldMapMul_5 hA hvImpl 0 1) (unfoldMapMul_5 hA hvImpl 2 3)

lemma unfoldMapMul_3 : R L w w' 15 (matrixIdentityEqToP D w δ v) (matrixIdentityEqToP D w' δ v) := by
  unfold matrixIdentityEqToP; simp only [map_mul, map_pow, map_prod]
  exact addLeAddRightLe (by norm_num) (divEqMulInv_3 (mulMemAdd_3 (prodUnivFour_2 _ _ fun i => inrInProof_36 (hvImpl i i i).1)
    (succPowSucc_5 7 (inrInProof_36 (hvImpl 1 2 3).2.2.2))) (succPowSucc_5 4 (unfoldIdealIdentity_2 hA hvImpl)))

lemma unfoldMin_2 : R L w w' 2 (smallerPairValuationRatio w v) (smallerPairValuationRatio w' v) := by
  unfold smallerPairValuationRatio
  exact addLeAddRightLe (by norm_num) (divEqMulInv_3 (minInProof_10 hA (by norm_num)
    (maxInProof_100 hA (by norm_num) (inrInProof_36 (hvImpl 0 0 0).1) (inrInProof_36 (hvImpl 1 1 1).1))
    (maxInProof_100 hA (by norm_num) (inrInProof_36 (hvImpl 2 2 2).1) (inrInProof_36 (hvImpl 3 3 3).1))) (unfoldIdealIdentity_2 hA hvImpl))

lemma genIff : CondSuccCondition D w v ↔ CondSuccCondition D w' v := by
  unfold CondSuccCondition
  rw [iffNotLe_4 hA (by norm_num) (nonnegativeInProof_4 hA hvImpl) (unfoldIdealIdentity_3 hA hvImpl),
    iffNotLe_4 hA (by norm_num) (inrInProof_36 (hvImpl 0 1 0).2.1) (inrInProof_36 (hvImpl 1 1 1).1),
    iffNotLe_4 hA (by norm_num) (inrInProof_36 (hvImpl 0 1 0).2.1) (inrInProof_36 (hvImpl 3 3 3).1)]

lemma maxNonnegative_7 (hj : nonnegativeMaxNonnegative D δ v ∈ L) : R L w w' 15 (maxNonnegative D w δ v) (maxNonnegative D w' δ v) := by
  unfold maxNonnegative
  refine reduceIteInProof (genIff hA hvImpl) ?_ (reduceIteInProof (arrIdentityIdentity hA (by norm_num) (inrInProof_36 (hvImpl 0 0 0).1)
    (unfoldIdealIdentity_2 hA hvImpl)) (unfoldMapMul_3 hA hvImpl) (unfoldMapMul_3 hA hvImpl.existsFrameFlat))
  simp only [map_mul, map_pow, map_prod]
  exact addLeAddRightLe (by norm_num) (mulMemAdd_3 (mulMemAdd_3 (prodUnivFour_2 _ _ fun i => inrInProof_36 (hvImpl i i i).1)
    (succPowSucc_5 7 (inrInProof_36 hj))) (succPowSucc_5 3 (unfoldIdealIdentity_2 hA hvImpl)))

end memOfFn

lemma maxInProof_79 {L : List F} {w w' : Valuation F Γ} {B : ℕ} {a1 a2 a3 a4Impl b1Impl b2Impl b3Impl b4Impl : Γ}
    (r1 : R L w w' B a1 b1Impl) (r2 : R L w w' B a2 b2Impl) (addBound : R L w w' B a3 b3Impl)
    (zMod_4 : R L w w' B a4Impl b4Impl) (h12 : a1 ≤ a2 ↔ b1Impl ≤ b2Impl) (ltTransPolynomialIdentityLt : a3 ≤ a4Impl ↔ b3Impl ≤ b4Impl)
    (h13 : a1 ≤ a3 ↔ b1Impl ≤ b3Impl) (depCondition_6 : a1 ≤ a4Impl ↔ b1Impl ≤ b4Impl) (h23 : a2 ≤ a3 ↔ b2Impl ≤ b3Impl)
    (zModCastHom_3 : a2 ≤ a4Impl ↔ b2Impl ≤ b4Impl) :
    R L w w' B (max (max a1 a2) (max a3 a4Impl)) (max (max b1Impl b2Impl) (max b3Impl b4Impl)) := by
  refine maxInProof_97 ?_ (maxInProof_97 h12 r1 r2) (maxInProof_97 ltTransPolynomialIdentityLt addBound zMod_4)
  have e12Impl : (max a1 a2 = a2 ∧ max b1Impl b2Impl = b2Impl) ∨ (max a1 a2 = a1 ∧ max b1Impl b2Impl = b1Impl) := by
    by_cases c : a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have hMaxEqBy_6 : (max a3 a4Impl = a4Impl ∧ max b3Impl b4Impl = b4Impl) ∨ (max a3 a4Impl = a3 ∧ max b3Impl b4Impl = b3Impl) := by
    by_cases c : a3 ≤ a4Impl
    · exact Or.inl ⟨max_eq_right c, max_eq_right (ltTransPolynomialIdentityLt.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (ltTransPolynomialIdentityLt.mpr h))⟩
  rcases e12Impl with ⟨h1, h1Impl⟩ | ⟨h1, h1Impl⟩ <;> rcases hMaxEqBy_6 with ⟨h3, h3Impl⟩ | ⟨h3, h3Impl⟩ <;>
    rw [h1, h1Impl, h3, h3Impl] <;> assumption

lemma powIff_55 (T E S J : Γ) :
    (T ^ 7 * E ^ 2 / S ^ 5) ^ 7 ≤ (S * E) ^ 6 * J ^ 8 ↔ T ^ 49 * E ^ 8 / S ^ 41 ≤ J ^ 8 := by
  by_cases hE : E = 0
  · subst hE; simp
  by_cases hS : S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1 : (T ^ 7 * E ^ 2) ^ 7 = T ^ 49 * E ^ 8 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2 : (S * E) ^ 6 * J ^ 8 * (S ^ 5) ^ 7 = J ^ 8 * S ^ 41 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, show S ^ 41 = S ^ 6 * S ^ (5 * 7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]

lemma powIff_66 (P J : Γ) : P ^ 6 * J ^ 8 ≤ J ^ 14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases hJImpl : J = 0
  · subst hJImpl; simp
  rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 hJImpl)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [hJImpl]

lemma powIff_38 (B J : Γ) : B ^ 7 ≤ J ^ 14 ↔ B ≤ J ^ 2 := by
  rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]

lemma powIff_32 (A B : Γ) : A ^ 7 ≤ B ^ 7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

section CorollariesCondition_43

variable {K : Type} [Field K] [Algebra K F]
variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}
variable (hA : UnivImageCondition L w w')
include hA

lemma maxNonnegative_4 {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v) (hj : nonnegativeMaxNonnegative D δ v ∈ L) :
    R L w w' 322 (maxNonnegative_2 D w δ v) (maxNonnegative_2 D w' δ v) := by
  have hE := unfoldIdealIdentity_3 hA hvImpl
  have hN := nonnegativeInProof_4 hA hvImpl
  have hS := unfoldMin_2 hA hvImpl
  have hJImpl := maxNonnegative_7 hA hvImpl hj
  have hT := divEqMulInv_3 (inrInProof_36 (w := w) (w' := w') (hvImpl 0 1 0).2.1) (unfoldIdealIdentity_2 hA hvImpl)
  have hB := divEqMulInv_3 (mulMemAdd_3 (succPowSucc_5 7 hT) (succPowSucc_5 2 hE)) (succPowSucc_5 5 hS)
  have hSE := mulMemAdd_3 hS hE
  have hQ := divEqMulInv_3 (mulMemAdd_3 (succPowSucc_5 49 hT) (succPowSucc_5 8 hE)) (succPowSucc_5 41 hS)
  unfold maxNonnegative_2
  refine maxInProof_79 (addLeAddRightLe (by norm_num) (succPowSucc_5 7 (mulMemAdd_3 hE hN))) (addLeAddRightLe (by norm_num) (succPowSucc_5 7 hB))
    (addLeAddRightLe (by norm_num) (mulMemAdd_3 (succPowSucc_5 6 hSE) (succPowSucc_5 8 hJImpl))) (addLeAddRightLe (by norm_num) (succPowSucc_5 14 hJImpl))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [powIff_32, powIff_32]; exact iffKeySubringMembership hA (by norm_num) (mulMemAdd_3 hE hN) hB
  · rw [powIff_66, powIff_66]; exact or_congr (matrixEqZero_22 hJImpl) (iffKeySubringMembership hA (by norm_num) hSE hJImpl)
  · exact iffKeySubringMembership hA (by norm_num) (succPowSucc_5 7 (mulMemAdd_3 hE hN)) (mulMemAdd_3 (succPowSucc_5 6 hSE) (succPowSucc_5 8 hJImpl))
  · exact iffKeySubringMembership hA (by norm_num) (succPowSucc_5 7 (mulMemAdd_3 hE hN)) (succPowSucc_5 14 hJImpl)
  · rw [powIff_55, powIff_55]; exact iffKeySubringMembership hA (by norm_num) hQ (succPowSucc_5 8 hJImpl)
  · rw [powIff_38, powIff_38]; exact iffKeySubringMembership hA (by norm_num) hB (succPowSucc_5 2 hJImpl)

lemma iffUnfoldExistsCongr {u : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L u) : NonnegativeMaxNonnegativeCondition D w u ↔ NonnegativeMaxNonnegativeCondition D w' u := by
  unfold NonnegativeMaxNonnegativeCondition
  exact exists_congr fun i => iffNotLe_4 hA (by norm_num) (nonnegativeInProof_4 hA (hvImpl.toFunInvFun i)) (unfoldIdealIdentity_3 hA hvImpl)

lemma unfoldDifPos_2 {u : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L u) (hj : ∀ i, nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ L) :
    R L w w' 322 (dEqAdd D w δ u) (dEqAdd D w' δ u) := by
  unfold dEqAdd
  by_cases h : NonnegativeMaxNonnegativeCondition D w u
  · have h' := (iffUnfoldExistsCongr hA hvImpl).mp h
    rw [dif_pos h, dif_pos h',
      propextEq (fun i => iffNotLe_4 hA (by norm_num) (nonnegativeInProof_4 hA (hvImpl.toFunInvFun i)) (unfoldIdealIdentity_3 hA hvImpl)) h h']
    exact maxNonnegative_4 hA (hvImpl.toFunInvFun _) (hj _)
  · have h' : ¬ NonnegativeMaxNonnegativeCondition D w' u := fun h' => h ((iffUnfoldExistsCongr hA hvImpl).mpr h')
    rw [dif_neg h, dif_neg h']
    exact addLeAddRightLe (by norm_num) (succPowSucc_5 14 (maxInProof_100 hA (by norm_num)
      (addLeAddRightLe (by norm_num : 11 ≤ 15) (unfoldIdealIdentity_3 hA hvImpl))
      (idealIdentity_64 hA (by norm_num) _ _ fun k => unfoldMapMul_3 hA (hvImpl.comp (Equiv.swap 0 k)))))

lemma iffGenIffUnfold {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v) (E : F) :
    GamEquivCondition D w δ q v E ↔ GamEquivCondition D w' δ q v E := by
  have h2 : ∀ i, (CondSuccCondition D w (toFunInvFun i v) ↔ CondSuccCondition D w' (toFunInvFun i v)) :=
    fun i => genIff hA (hvImpl.toFunInvFun i)
  unfold GamEquivCondition
  rw [genIff hA hvImpl, arrIdentityIdentity hA (by norm_num) (inrInProof_36 (hvImpl 0 0 0).1) (unfoldIdealIdentity_2 hA hvImpl),
    iffNotLe_4 hA (by norm_num) (inrInProof_36 (hvImpl 0 0 0).1) (unfoldIdealIdentity_2 hA hvImpl),
    arrIdentityIdentity hA (by norm_num) (inrInProof_36 (hvImpl 2 2 2).1) (unfoldIdealIdentity_2 hA hvImpl),
    arrIdentityIdentity hA (by norm_num) (inrInProof_36 (hvImpl 3 3 3).1) (unfoldIdealIdentity_2 hA hvImpl)]
  simp only [h2]

omit hA in
lemma mapDivInr {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v) {E : F} (hE : GamEquivCondition D w δ q v E)
    (hm : ∀ x ∈ gamEquiv D δ q v, x ∈ L) : R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact addLeAddRightLe (by norm_num) (divEqMulInv_3 (inrInProof_36 (hm _ (by simp [gamEquiv]))) (inrInProof_36 (hvImpl 0 0 0).1))
  · simp only [map_div₀]
    exact addLeAddRightLe (by norm_num) (divEqMulInv_3 (inrInProof_36 (hm _ (by simp [gamEquiv]))) (inrInProof_36 (hvImpl 0 0 0).1))
  · exact addLeAddRightLe (by norm_num) (inrInProof_36 (hm _ (by simp [gamEquiv])))

omit hA in
lemma unfoldMapPow {v : Fin 4 → F} (hvImpl : TwoFamGenSymData D δ L v) {E : F} (hE : R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (isUnitIffEval w v E) (isUnitIffEval w' v E) := by
  unfold isUnitIffEval; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact addLeAddRightLe (by norm_num) (succPowSucc_5 7 (divEqMulInv_3 (mulMemAdd_3 (succPowSucc_5 2 (prodUnivFour_2 _ _ fun i =>
    inrInProof_36 (hvImpl i i i).1)) (succPowSucc_5 7 hE)) (inrInProof_36 (hvImpl 0 0 0).1)))

end CorollariesCondition_43

section Final

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

lemma valueNeZero_157 (w : Valuation F Γ) {v : Fin 4 → F} (hv0Impl : ∀ i, v i ≠ 0) : maxCoordinateValuation w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ maxCoordinateValuation w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (hv0Impl 0) (le_zero_iff.mp this)

lemma valueNeZero_266 (w : Valuation F Γ) {v : Fin 4 → F} (hv0Impl : ∀ i, v i ≠ 0)
    (hm : ∃ i j, D (v i / v j) ≠ 0) : maxWronskianRatio D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp : pp D w v i j ≠ 0 := by
    unfold pp
    have hom : subringIdentity D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (hv0Impl i) (hv0Impl j))
    refine div_ne_zero ?_ (pow_ne_zero _ (valueNeZero_157 w hv0Impl))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hv0Impl i) (hv0Impl j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))

lemma valueNeZero_392 (w : Valuation F Γ) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) : dEqAdd D w δ u ≠ 0 := by
  unfold dEqAdd
  split_ifs with h
  · set s := Equiv.swap (1 : Fin 4) h.choose.succ
    have hv0Impl : ∀ i, toFunInvFun h.choose u i ≠ 0 := fun i => hu.ne _
    have hm : ∃ i j, D (toFunInvFun h.choose u i / toFunInvFun h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
      exact ⟨s i, s j, by simpa [toFunInvFun, s] using hij⟩
    have h01Impl : toFunInvFun h.choose u 0 + toFunInvFun h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p : ∀ i, 0 < w (toFunInvFun h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (hv0Impl i))
    have hS : smallerPairValuationRatio w (toFunInvFun h.choose u) ≠ 0 := by
      unfold smallerPairValuationRatio
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (valueNeZero_157 w hv0Impl)
    have hX : ((w (toFunInvFun h.choose u 0 + toFunInvFun h.choose u 1) / maxCoordinateValuation w (toFunInvFun h.choose u)) ^ 7 *
        maxWronskianRatio D w (toFunInvFun h.choose u) ^ 2 / smallerPairValuationRatio w (toFunInvFun h.choose u) ^ 5) ^ 7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr h01Impl) (valueNeZero_157 w hv0Impl))) (pow_ne_zero _ (valueNeZero_266 w hv0Impl hm)))
        (pow_ne_zero _ hS))
    unfold maxNonnegative_2
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (valueNeZero_266 w hu.ne hu.atTopAlgebraMap))
      (le_max_left _ _)).ne'

omit [Field F] in
lemma mem_ofFn' {n : ℕ} (f : Fin n → F) (i : Fin n) : f i ∈ List.ofFn f := by
  simp

lemma unfoldMemAppendLeft (u : Fin 4 → F) : TwoFamGenSymData D δ (rangeEqTop D δ u) u := by
  intro i j k
  unfold rangeEqTop
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)

lemma arithmeticMemR_3 (u : Fin 4 → F) (i : Fin 3) : nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ rangeEqTop D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => nonnegativeMaxNonnegative D δ (toFunInvFun i u)) i)

lemma univImageInclusion_2 (L M : List F) : univImage 400 L ⊆ univImage 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h : j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f : ℕ → F := fun j => if h : j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1 : ∏ i, L.get i ^ e i = ∏ i : Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2 : ∏ j : Fin (L ++ M).length, (L ++ M).get j ^
        (if h : j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j : Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]

end Final

section SubgroupCoreConditionCondition

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

abbrev ComputableLangCondition (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) : List F :=
  rangeEqTop D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => gamEquiv D δ q (u ∘ σ)

lemma memAppendLeftEquivMem {u : Fin 4 → F} {w w' : Valuation F Γ} (hA : UnivImageCondition (ComputableLangCondition D δ q u) w w') (k : Fin 4) :
    (normedFieldEqNorm D w δ q u k = 0 ∧ normedFieldEqNorm D w' δ q u k = 0) ∨
      ∃ g ∈ univImageUniv D δ q u, normedFieldEqNorm D w δ q u k = w g ∧ normedFieldEqNorm D w' δ q u k = w' g := by
  have hvImpl : TwoFamGenSymData D δ (ComputableLangCondition D δ q u) u := fun i j k =>
    let h := unfoldMemAppendLeft (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm : ∀ (σ : Equiv.Perm (Fin 4)), ∀ x ∈ gamEquiv D δ q (u ∘ σ), x ∈ ComputableLangCondition D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP : ∀ c : Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ GamEquivCondition D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (iffGenIffUnfold hA (hvImpl.comp c.1) c.2)
  have hR : R (ComputableLangCondition D δ q u) w w' 161 (normedFieldEqNorm D w δ q u k) (normedFieldEqNorm D w' δ q u k) := by
    unfold normedFieldEqNorm
    by_cases h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← propextEq hP h h']
      exact unfoldMapPow (hvImpl.comp _) (mapDivInr (hvImpl.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, subringSubsetUnivImage (by norm_num) hg, h1, h2⟩

end SubgroupCoreConditionCondition

end resolveLeft_2

open resolveLeft_2 in
theorem resolveLeft_2 : SubmonoidEndCondition_2 := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, univImageInclusion_2 _ _, fun hA k => memAppendLeftEquivMem hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (unfoldDifPos_2 (L := rangeEqTop D δ u) hA (unfoldMemAppendLeft u) (arithmeticMemR_3 u)).resolve_left
    fun h => valueNeZero_392 w hu h.1
  exact ⟨g, subringSubsetUnivImage (by norm_num) hg, h1, h2⟩

end Arithmetic.LevelSeven
