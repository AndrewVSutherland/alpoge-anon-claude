import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace smallSwapBound

theorem valuationIffComap {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (u : Fin 4 → F) (S : DualNumberInProof 2 K F D)

theorem primrecSuccIdentity_11 (g : F) (h : ∀ d, valuationIdentity_5 u S d ≤ primrecSucc (S.w d g)) : Sub u S :=
  ⟨fun d => primrecSucc (S.w d g), S.fin g, h, (S.sum g).le⟩

theorem normLtOne_7 (d : S.Dir) {a b : F} (h : S.finsuppStrictBound a < S.finsuppStrictBound b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0 : S.finsuppStrictBound a ≠ 0 := by simpa using ha
  have hb0Impl : S.finsuppStrictBound b ≠ 0 := by simpa using hb
  have hlg : logLeNatAbs (S.finsuppStrictBound a) < logLeNatAbs (S.finsuppStrictBound b) := by
    have := (valuationIffComap hb0Impl ha0).not.mp (not_le.mpr h)
    rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (valuationIffComap (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'

theorem maxLeAdd (d : S.Dir) (g : F) (hg : g ≠ 0)
    (hR : dEqAdd D (S.w d) (S.δ d) u ≠ 0) (hlg : logLeNatAbs (S.w d g) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u))
    (hle : S.w d g ≤ dEqAdd D (S.w d) (S.δ d) u) : valuationIdentity_5 u S d ≤ primrecSucc (S.w d g) := by
  rcases (valuationIffComap (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h

theorem oneStrictBound_13 (d : S.Dir) : S.w d 2 < 1 := by
  have := normLtOne_7 S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this

theorem subInProof_175 (hR : ∀ d, dEqAdd D (S.w d) (S.δ d) u ≠ 0)
    (hC : ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u))
    (g : F) (hg : g ≠ 0) (hg0 : logLeNatAbs (S.finsuppStrictBound g) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u))
    (hle : ∀ d, S.w d g ≤ dEqAdd D (S.w d) (S.δ d) u) : Sub u S :=
  primrecSuccIdentity_11 u S g fun d => maxLeAdd u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)

end

theorem primrecSuccEqZero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (g : F) (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) (d : S.Dir) : primrecSucc (S.w d g) = 0 := by
  have hs := S.sum g
  have hf : (Function.support fun d => primrecSucc (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra hNeInProof
  have hd : d ∈ hf.toFinset := by simpa using hNeInProof
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos : 0 < primrecSucc (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm hNeInProof)
  omega

def V {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Γ :=
  w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 *
    max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) ^ 14

def galInProof_2 {F : Type} [Field F] (u : Fin 4 → F) (η : F) (m : Fin 4) : F :=
  η ^ 98 * ((u 0 + u 1) * (u 0 + u 2) * (u 0 + u 3)) ^ 28 * (u 0 + u m) ^ 14

def DepTauCardDepData {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → w (u 0 + u k) = maxCoordinateValuation w u) ∧
  (∀ k l : Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
    w (subringIdentity D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l))) ∧
  (∀ k l : Fin 4, k ≠ l → (w (u k) < maxCoordinateValuation w u ∨ w (u l) < maxCoordinateValuation w u) → pp D w u k l < maxWronskianRatio D w u)

def MatrixDerivationCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) → ∀ (σ : Perm (Fin 4)) (d : S.Dir),
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (u ∘ σ)) < S.finsuppStrictBound (η * u 0) ^ 2

theorem mulOneOneMulLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem valueEqZero_963 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this

theorem addNegCancelValuationLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, valueEqZero_963 hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (mulOneOneMulLe hA))

theorem subringIdentityIdentity_38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    jjImpl D δ g h = (δ g / g * subringIdentity D h - δ h / h * subringIdentity D g) / 2 := by
  unfold jjImpl symbol subringIdentity
  field_simp

theorem subringIdentityIdentity_50 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_197 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem mulBoundInProof_435 {F : Type} [Field F] {w : Valuation F Γ} (memComplSingletonIff : w 2 ≠ 0) {e x : F}
    (he : w e ≤ w 2) : w (e / 2 * x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr memComplSingletonIff)).mpr he)

theorem subBound_79 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {A : F} (hA0Impl : A ≠ 0) : w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e : δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1 * δ A - A * δ (-1)) + A * δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA0Impl
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (addNegCancelValuationLe hA) zero_le

theorem subBound_80 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {A B : F} (hA0Impl : A ≠ 0) (hB0 : B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B hA0Impl, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr hA0Impl)] at h
  have e : δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A * δ A - A * δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h

theorem addBound_656 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {A : F} (hA0Impl : A ≠ 0) : w (δ (1 / A) / (1 / A) + δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 hA0Impl, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr hA0Impl), mul_one] at h
  have e : δ (1 / A) / (1 / A) + δ A / A = δ 1 - (δ 1 - 1 / A * δ A - A * δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (mulOneOneMulLe hA) h)


theorem subLeMax_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : w 2 ≠ 0)
    {A B : F} (hA0Impl : A ≠ 0) (hB0 : B ≠ 0) :
    w (jjImpl D δ (-A) (-B) - jjImpl D δ A B) ≤ max (w (subringIdentity D A)) (w (subringIdentity D B)) := by
  have e : jjImpl D δ (-A) (-B) - jjImpl D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2 * subringIdentity D B - (δ (-B) / (-B) - δ B / B) / 2 * subringIdentity D A := by
    rw [subringIdentityIdentity_38 D δ (neg_ne_zero.mpr hA0Impl) (neg_ne_zero.mpr hB0),
      subringIdentityIdentity_38 D δ hA0Impl hB0,
      subringIdentityIdentity_50, subringIdentityIdentity_50]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (mulBoundInProof_435 memComplSingletonIff (subBound_79 hA hA0Impl)).trans (le_max_right _ _)
  · exact (mulBoundInProof_435 memComplSingletonIff (subBound_79 hA hB0)).trans (le_max_left _ _)

theorem unfoldSymbolEq_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ h g = -jjImpl D δ g h := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring

theorem subLeMax_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : w 2 ≠ 0)
    {A B : F} (hA0Impl : A ≠ 0) (hB0 : B ≠ 0) :
    w (jjImpl D δ (B / A) (1 / A) - jjImpl D δ A B) ≤ max (w (subringIdentity D A)) (w (subringIdentity D B)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB0 hA0Impl
  have hAddEqAddMem : 1 / A ≠ 0 := one_div_ne_zero hA0Impl
  have e : jjImpl D δ (B / A) (1 / A) - jjImpl D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2 * subringIdentity D A)
        - (δ (1 / A) / (1 / A) + δ A / A) / 2 * subringIdentity D B
        + (δ (1 / A) / (1 / A) + δ A / A) / 2 * subringIdentity D A := by
    rw [subringIdentityIdentity_38 D δ hBA hAddEqAddMem, subringIdentityIdentity_38 D δ hA0Impl hB0,
      subringIdentityIdentity_197 D hB0 hA0Impl, subringIdentityIdentity_197 D one_ne_zero hA0Impl]
    have : subringIdentity D 1 = 0 := by simp [subringIdentity]
    rw [this]
    ring
  rw [e]
  have t1 := mulBoundInProof_435 (x := subringIdentity D A) memComplSingletonIff (subBound_80 hA hA0Impl hB0)
  have t2 := mulBoundInProof_435 (x := subringIdentity D B) memComplSingletonIff (addBound_656 hA hA0Impl)
  have t3Impl := mulBoundInProof_435 (x := subringIdentity D A) memComplSingletonIff (addBound_656 hA hA0Impl)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact t3Impl.trans (le_max_left _ _)

theorem subLeMax_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (jjImpl D δ (b / a) (c / a) - jjImpl D δ (a / c) (b / c)) ≤
      max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c))) := by
  have h := subLeMax_45 D hA memComplSingletonIff (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1 : b / c / (a / c) = b / a := by field_simp
  have e2 : 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h

theorem powIdentity_794 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (hF : BoundMaxOfFnData w δ q) (memComplSingletonIff : w 2 ≠ 0) {A B : F} (hA0Impl : A ≠ 0) (hB0 : B ≠ 0)
    (subringIdentity_60 : w (subringIdentity D A) < w (jjImpl D δ A B)) (hPrimrecSuccEqZero_14 : w (subringIdentity D B) < w (jjImpl D δ A B)) :
    w (natDegreeIdentity D δ q (-A) (-B)) = w (jjImpl D δ A B) ^ 2 := by
  have hj : w (jjImpl D δ (-A) (-B)) = w (jjImpl D δ A B) := by
    have h := subLeMax_36 D hA memComplSingletonIff hA0Impl hB0
    have hlt : w (jjImpl D δ (-A) (-B) - jjImpl D δ A B) < w (jjImpl D δ A B) := h.trans_lt (max_lt subringIdentity_60 hPrimrecSuccEqZero_14)
    have : jjImpl D δ (-A) (-B) = jjImpl D δ A B + (jjImpl D δ (-A) (-B) - jjImpl D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have j2Impl : ∀ x : F, w x < w (jjImpl D δ A B) → w x ^ 2 < w (jjImpl D δ A B) ^ 2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold natDegreeIdentity
  rw [subringIdentityIdentity_50, subringIdentityIdentity_50, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hA0Impl))).trans_lt (j2Impl _ hPrimrecSuccEqZero_14)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (j2Impl _ subringIdentity_60)
  · rw [map_mul, sq]
    exact mul_lt_mul'' subringIdentity_60 hPrimrecSuccEqZero_14 zero_le zero_le

theorem valuationMapNegEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (jjImpl D δ h g) = w (jjImpl D δ g h) := by
  rw [unfoldSymbolEq_11, Valuation.map_neg]

theorem transLtMaxLtEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hPrimrecSuccEqZero_4 : w (subringIdentity D (a / c)) < w (jjImpl D δ (a / c) (b / c)))
    (hobImpl : w (subringIdentity D (b / c)) < w (jjImpl D δ (a / c) (b / c))) :
    w (jjImpl D δ (b / a) (c / a)) = w (jjImpl D δ (a / c) (b / c)) := by
  have hlt := (subLeMax_23 D hA memComplSingletonIff ha hb hc).trans_lt (max_lt hPrimrecSuccEqZero_4 hobImpl)
  have : jjImpl D δ (b / a) (c / a) =
      jjImpl D δ (a / c) (b / c) + (jjImpl D δ (b / a) (c / a) - jjImpl D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]

theorem dirEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : w 2 ≠ 0)
    {u : Fin 4 → F} (hNeInProof : ∀ i, u i ≠ 0) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hom : ∀ i j, i ≠ j → w (subringIdentity D (u i / u j)) < w (jjImpl D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1 : x' ≠ y') (h2 : x' ≠ z') (h3 : y' ≠ z') :
    w (jjImpl D δ (u x' / u z') (u y' / u z')) = w (jjImpl D δ (u x / u z) (u y / u z)) := by
  have c1 : w (jjImpl D δ (u y / u x) (u z / u x)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    transLtMaxLtEq D hA memComplSingletonIff (hNeInProof x) (hNeInProof y) (hNeInProof z) (hom x z hxz) (hom y z hyz)
  have c2 : w (jjImpl D δ (u z / u y) (u x / u y)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    (transLtMaxLtEq D hA memComplSingletonIff (hNeInProof y) (hNeInProof z) (hNeInProof x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0 : w (jjImpl D δ (u y / u z) (u x / u z)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    valuationMapNegEq_3 D w δ _ _
  have s1 : w (jjImpl D δ (u x / u y) (u z / u y)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    (valuationMapNegEq_3 D w δ _ _).trans c2
  have s2 : w (jjImpl D δ (u z / u x) (u y / u x)) = w (jjImpl D δ (u x / u z) (u y / u z)) :=
    (valuationMapNegEq_3 D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction

theorem subringIdentityStrictBound_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (G : F)
    (h : maxWronskianRatio D w u < w ((∏ i, u i) * G ^ 7) / maxCoordinateValuation w u ^ 4) :
    ∀ i j, i ≠ j → w (subringIdentity D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < maxCoordinateValuation w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp : pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP : w (∏ i, u i) ≤ w (u i) * w (u j) * maxCoordinateValuation w u ^ 2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (maxCoordinateValuation w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1 : w ((∏ i, u i) * G ^ 7) / maxCoordinateValuation w u ^ 4 ≤
      w (u i) * w (u j) * maxCoordinateValuation w u ^ 2 * w (subringIdentity D (u i / u j)) ^ 7 / maxCoordinateValuation w u ^ 4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2 : w (u i) * w (u j) * maxCoordinateValuation w u ^ 2 * w (subringIdentity D (u i / u j)) ^ 7 / maxCoordinateValuation w u ^ 4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)

theorem unfoldLeAntisymmEq_14 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {f : Fin 4 → Fin 4} (hf : Function.Bijective f) : maxCoordinateValuation w (u ∘ f) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')

theorem sumCompOff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : SubMatrixRelEqCases D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩

theorem unfoldEqInProof_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) (a b : Fin 4) : pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [unfoldLeAntisymmEq_14 w u hf]
  rfl

theorem unfoldSubringIdentityEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hNeInProof : ∀ i, u i ≠ 0)
    (a b : Fin 4) : pp D w u a b = pp D w u b a := by
  unfold pp
  have e : subringIdentity D (u b / u a) = -subringIdentity D (u a / u b) := by
    rw [subringIdentityIdentity_197 D (hNeInProof b) (hNeInProof a), subringIdentityIdentity_197 D (hNeInProof a) (hNeInProof b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]

theorem unfoldLeAntisymmEq_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : maxWronskianRatio D w (u ∘ f) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [unfoldEqInProof_41 D w u hf]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [unfoldEqInProof_41 D w u hf, ha, hb]

theorem nonnegativeEqMax_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) :
    pairedWronskianRatio D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold pairedWronskianRatio
  rw [unfoldEqInProof_41 D w u hf, unfoldEqInProof_41 D w u hf]

theorem cDistinct_11 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem nonnegativeStrictBound_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hNeInProof : ∀ i, u i ≠ 0)
    (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (π : Perm (Fin 4)) : ¬ pairedWronskianRatio D w (u ∘ π) < maxWronskianRatio D w u := by
  intro hlt
  have inj := π.injective
  have hj := cDistinct_11 (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [nonnegativeEqMax_3 D w u π.bijective] at hlt
  have valuationLtOne_3 : ∀ a b x y : Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact unfoldSubringIdentityEq_3 D w hNeInProof _ _
  have t0 : pairedWronskianRatio D w (toFunInvFun 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show toFunInvFun 0 u = u ∘ swap (1 : Fin 4) 1 from rfl,
      nonnegativeEqMax_3 D w u (swap (1 : Fin 4) 1).bijective]
    simp
  have t1 : pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show toFunInvFun 1 u = u ∘ swap (1 : Fin 4) 2 from rfl,
      nonnegativeEqMax_3 D w u (swap (1 : Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2 : pairedWronskianRatio D w (toFunInvFun 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show toFunInvFun 2 u = u ∘ swap (1 : Fin 4) 3 from rfl,
      nonnegativeEqMax_3 D w u (swap (1 : Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, unfoldSubringIdentityEq_3 D w hNeInProof 2 1]
  apply hZImpl
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [valuationLtOne_3 _ _ _ _ hab, valuationLtOne_3 _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩

theorem mDistinct_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (l : Fin 4)
    (hl : w (u l) = maxCoordinateValuation w u) : ∃ m, m ≠ l ∧ w (u m) = maxCoordinateValuation w u := by
  by_contra h
  push Not at h
  have hlt : ∀ m ∈ Finset.univ.erase l, w (u m) < maxCoordinateValuation w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e : u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0 : maxCoordinateValuation w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this

theorem dirNe_2 : ∀ k l m : Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide

theorem yIdentity_68 (σ : Perm (Fin 4)) (y : Fin 4) (hy : y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all

theorem injectiveInProof_218 {l k x m : Fin 4} (h1 : l ≠ k) (h2 : l ≠ x) (h3 : l ≠ m) (h4 : k ≠ x)
    (h5 : k ≠ m) (h6Impl : x ≠ m) : Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem swapBound_3 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (hw : ∀ g, primrecSucc (w g) = 0)
    (finrankLog_3 : SubmoduleCondition D w δ q u) (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (hO : ¬ ArithmeticLevelSevenCondition w u) :
    ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u := by
  obtain ⟨⟨-, -, dualInProof_80, -⟩, -⟩ := hL
  have hNeInProof := hu.ne
  have memComplSingletonIff : w 2 ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J : Fin 4 → F := fun k => jjImpl D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk : ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) = w ((∏ i, u i) * J k ^ 7) / maxCoordinateValuation w u ^ 4 := by
    intro k
    have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold matrixIdentityEqToP
    rw [unfoldLeAntisymmEq_14 w u (swap 0 k).bijective, hp]
  have hn0Impl : maxCoordinateValuation w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => matrixIdentityEqToP D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have hbig : maxWronskianRatio D w u < matrixIdentityEqToP D w δ (u ∘ swap 0 k) := hk0Impl.trans_le (hk mvPolynomialInProof (Finset.mem_univ _))
  have hom := subringIdentityStrictBound_12 D w u hNeInProof (J k) (by rw [← hjk]; exact hbig)
  by_cases hfull : w (u k) = maxCoordinateValuation w u
  · have algebraMapInProof_146 : (swap (0 : Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0 : w ((u ∘ swap 0 k) 0) = maxCoordinateValuation w u := by simpa [algebraMapInProof_146] using hfull
    have hIs : GamEquivCondition D w δ q (u ∘ swap 0 k) (prodMemF D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show toFunInvFun i (u ∘ swap 0 k) = u ∘ ((swap (1 : Fin 4) i.succ).trans (swap 0 k)) from rfl,
          unfoldLeAntisymmEq_46 D w u ((swap (1 : Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact nonnegativeStrictBound_4 D w hNeInProof hZImpl _ this
      · rw [unfoldLeAntisymmEq_14 w u (swap 0 k).bijective]
        exact h0
    have hlowImpl := finrankLog_3 (swap 0 k) _ hIs
    have hCardLeR : dEqAdd D w δ u = matrixIdentityEqToP D w δ (u ∘ swap 0 k) ^ 14 := by
      rw [dEqAdd, dif_neg hZImpl]
      congr 1
      apply le_antisymm
      · exact max_le hbig.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => matrixIdentityEqToP D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have hform : w (prodMemF D δ q (u ∘ swap 0 k)) = w (J k) ^ 2 := by
      unfold prodMemF
      rw [neg_div, neg_div]
      exact powIdentity_794 D hA hF memComplSingletonIff (div_ne_zero (hNeInProof _) (hNeInProof _))
        (div_ne_zero (hNeInProof _) (hNeInProof _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have hnuImpl : isUnitIffEval w (u ∘ swap 0 k) (prodMemF D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        matrixIdentityEqToP D w δ (u ∘ swap 0 k) ^ 14 := by
      have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold isUnitIffEval
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [hform, h0]
      field_simp
    rw [hCardLeR, hnuImpl] at hlowImpl
    exact lt_irrefl _ hlowImpl
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = maxCoordinateValuation w u := hl.symm
    obtain ⟨m, hml, hm⟩ := mDistinct_5 hu w l hl'
    have hlk : l ≠ k := fun h => hfull (h ▸ hl')
    have hmkImpl : m ≠ k := fun h => hfull (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := dirNe_2 k l m
    have hfi := injectiveInProof_218 hlk hxl.symm hml.symm hxk.symm hmkImpl.symm hxm
    have hf : Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover : ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK : w (u k * jjImpl D δ (u k / u m) (u x / u m) + u l * jjImpl D δ (u l / u m) (u x / u m)) ≤
        w (u m * subringIdentity D (u x / u m)) :=
      (dualInProof_80 K F D (u ∘ ![l, k, x, m]) (sumCompOff hu hf) w δ q h2 hA hF
        (by rw [unfoldLeAntisymmEq_14 w u hf]; exact hm)).1
    have hV : w (jjImpl D δ (u l / u m) (u x / u m)) = w (J k) :=
      dirEq_3 D hA memComplSingletonIff hNeInProof (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (yIdentity_68 (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (yIdentity_68 (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (yIdentity_68 (swap 0 k) m (by rw [swap_apply_left]; exact hmkImpl))
        hxl.symm hml.symm hxm
    have hV0 : 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt : w (u m * subringIdentity D (u x / u m)) < w (u l * jjImpl D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr hn0Impl)
    have heq : w (u k * jjImpl D δ (u k / u m) (u x / u m)) =
        w (u l * jjImpl D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e : u k * jjImpl D δ (u k / u m) (u x / u m) = -(u l * jjImpl D δ (u l / u m) (u x / u m)) +
          (u k * jjImpl D δ (u k / u m) (u x / u m) + u l * jjImpl D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV : w (J k) < w (jjImpl D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < maxCoordinateValuation w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) hfull
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (subringIdentity D (u i / u j)) <
        w (jjImpl D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have hAlgebraMapNeZero : ∀ i : Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0 : Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have hJlImpl : w (J l) = w (jjImpl D δ (u k / u m) (u x / u m)) :=
      dirEq_3 D hA memComplSingletonIff hNeInProof hxk.symm hmkImpl.symm hxm hom'
        (cover _ (hAlgebraMapNeZero _ (by decide)))
        (cover _ (hAlgebraMapNeZero _ (by decide)))
        (cover _ (hAlgebraMapNeZero _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP : 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => hNeInProof i))
    have hlt2 : matrixIdentityEqToP D w δ (u ∘ swap 0 k) < matrixIdentityEqToP D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, hJlImpl, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 hn0Impl)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr hlt2)

theorem mulLtG {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    {g : Γ} (hx : w x ≤ g) (hg : g ≠ 0) : w (2 * x) < g := by
  rw [map_mul]
  calc w 2 * w x ≤ w 2 * g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2

theorem bLtC_2 {a b c : Γ} (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_left h zero_le

theorem addLtN_4 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (h01Impl : w (V 0 + V 1) < N) (hAddSubgroupBound : w (V 0 + V 2) < N)
    (h12 : w (V 1 + V 2) < N) : ∀ i j, w (V i + V j) < N := by
  have hii : ∀ i, w (V i + V i) < N := fun i => by
    rw [← two_mul]; exact mulLtG w h2 (hV i).le hN
  have hAddNeZero_2 : w (V 0 + V 3) < N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13 : w (V 1 + V 3) < N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg]; exact hAddSubgroupBound
  have h23 : w (V 2 + V 3) < N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg]; exact h01Impl
  have h10Impl : w (V 1 + V 0) < N := by rw [add_comm]; exact h01Impl
  have memComplSingletonIff : w (V 2 + V 0) < N := by rw [add_comm]; exact hAddSubgroupBound
  have hPowBound_74 : w (V 3 + V 0) < N := by rw [add_comm]; exact hAddNeZero_2
  have h21 : w (V 2 + V 1) < N := by rw [add_comm]; exact h12
  have h31 : w (V 3 + V 1) < N := by rw [add_comm]; exact h13
  have h32 : w (V 3 + V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption

theorem addIdentity_1016 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V P : Fin 4 → F) (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (hdimLe : P 3 = 0)
    (hR1 : V 0 * P 0 + V 1 * P 1 + V 2 * P 2 = 0)
    (hp0 : w (P 0) = ε) (hp : ∀ i, w (P i) ≤ ε) (hR2Impl : w (P 1 - P 2 + P 0) < ε)
    (hZ1 : ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2 : ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO : ∃ i j, ¬ w (V i + V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k + V l) = N ∧
      w ((P k - P l) - η * (V k + V l)) < w (η * (V k + V l)) := by
  have hMulNonnegIdentity_2 : N * ε ≠ 0 := mul_ne_zero hN hε
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have inlInr : 0 < N := zero_lt_iff.mpr hN
  have hle : ∀ i j, w (V i + V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2 + P 0 with he
  have hX : w ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) < N * ε := by
    rw [show (V 1 + V 2) * P 2 + (V 0 + V 1) * P 0 = 2 * (V 1 * P 0) - V 1 * e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (mulLtG w h2 ?_ hMulNonnegIdentity_2) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left hR2Impl inlInr
  have hprodImpl : ∀ a b : F, w a < N → w b ≤ ε → w (a * b) < N * ε := fun a b ha hb => by
    rw [map_mul]
    calc w a * w b ≤ w a * ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N * ε := mul_lt_mul_of_pos_right ha hε0
  have hfull : ∀ a b : F, w a = N → w (a * b) < N * ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact bLtC_2 h
  have h12 : w (V 1 + V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have h01Impl : w (V 0 + V 1) < N := by
      have : w ((V 0 + V 1) * P 0) < N * ε := by
        rw [show (V 0 + V 1) * P 0 =
          ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 1 + V 2) * P 2 by ring]
        exact Valuation.map_sub_lt w hX (hprodImpl _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have hAddSubgroupBound : w (V 0 + V 2) < N := by
      rw [show V 0 + V 2 = (V 0 + V 1) - (V 1 + V 2) + 2 * V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w h01Impl h12)
        (mulLtG w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (addLtN_4 w h2 V N hN hV hs h01Impl hAddSubgroupBound h12 i j)
  have hAddSubgroupBound : w (V 0 + V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun hAddSubgroupBound => ?_)
    have hs2Impl : w (P 2 + P 0) < ε := by
      refine hfull (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * (P 2 + P 0) = ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0)
        - (V 0 + V 2) * P 0 + 2 * (V 2 * P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (hprodImpl _ _ hAddSubgroupBound (hp 0))) ?_
      exact mulLtG w h2 (by rw [map_mul, hV, hp0]) hMulNonnegIdentity_2
    have ha : w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2 + P 0) - 2 * P 2 by ring]
      exact Valuation.map_sub_lt w hs2Impl (mulLtG w h2 (hp 2) hε)
    have hb : w (P 1 - P 3) < ε := by
      rw [hdimLe, sub_zero, show P 1 = e + (P 2 + P 0) - 2 * P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w hR2Impl hs2Impl)
        (mulLtG w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have h01Impl : w (V 0 + V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun h01Impl => ?_)
    have hb : w (P 2) < ε := by
      refine hfull (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * P 2 =
        ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 0 + V 1) * P 0 by ring]
      exact Valuation.map_sub_lt w hX (hprodImpl _ _ h01Impl (hp 0))
    have ha : w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2 * P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (mulLtG w h2 (hp 0) hε) hR2Impl) hb
    exact absurd hZ1 (not_le.mpr (max_lt ha (by rw [hdimLe, sub_zero]; exact hb)))
  have hAddNeZero_2 : w (V 0 + V 3) = N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13 : w (V 1 + V 3) = N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg, hAddSubgroupBound]
  have h23 : w (V 2 + V 3) = N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg, h01Impl]
  have hAddDistinct_20 : V 0 + V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at hAddNeZero_2; exact hN hAddNeZero_2.symm
  refine ⟨P 0 / (V 0 + V 3), ?_⟩
  set η := P 0 / (V 0 + V 3) with antidiagonalTupleInProof_5
  have hValueNonneg_21 : P 0 = η * (V 0 + V 3) := by rw [antidiagonalTupleInProof_5, div_mul_cancel₀ _ hAddDistinct_20]
  have hMulEqMapDiv : w η * N = ε := by rw [antidiagonalTupleInProof_5, map_div₀, hAddNeZero_2, hp0, div_mul_cancel₀ _ hN]
  have hsm2 : ∀ x : F, w x = N → w (2 * (η * x)) < ε := fun x hx =>
    mulLtG w h2 (by rw [map_mul, hx, hMulEqMapDiv]) hε
  have hAddEqBy_98 : w ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) < ε := by
    rw [show (P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3)) = -(2 * (η * V 2)) - e by
      rw [he]; linear_combination hValueNonneg_21 + η * hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact hsm2 _ (hV 2)) hR2Impl
  have hQ : w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ N * N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have hd1Impl : w (P 1 - η * (V 1 + V 3)) < ε := by
    refine hfull (V 1 + V 2) _ h12 ?_
    rw [show (V 1 + V 2) * (P 1 - η * (V 1 + V 3)) =
      2 * (η * (V 0 * V 1 + V 0 * V 2 + V 1 * V 2))
        - V 2 * ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by
      linear_combination hR1 - V 0 * hValueNonneg_21 - η * (V 0 + V 1 + V 2) * hs]
    refine Valuation.map_sub_lt w (mulLtG w h2 ?_ hMulNonnegIdentity_2) ?_
    · rw [map_mul]
      calc w η * w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ w η * (N * N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N * ε := by rw [← mul_assoc, hMulEqMapDiv, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left hAddEqBy_98 inlInr
  have hd2Impl : w (P 2 - η * (V 2 + V 3)) < ε := by
    rw [show P 2 - η * (V 2 + V 3) = (P 1 - η * (V 1 + V 3)) +
      ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by ring]
    exact Valuation.map_add_lt w hd1Impl hAddEqBy_98
  have hd : ∀ k, w (P k - η * (V k + V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η * (V 0 + V 3)) < ε
      rw [← hValueNonneg_21, sub_self, map_zero]; exact hε0
    · exact hd1Impl
    · exact hd2Impl
    · show w (P 3 - η * (V 3 + V 3)) < ε
      rw [hdimLe, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact hsm2 _ (hV 3)
  have hsum : ∀ k l, k ≠ l → w (V k + V l) = N := by
    have h10Impl : w (V 1 + V 0) = N := by rw [add_comm]; exact h01Impl
    have memComplSingletonIff : w (V 2 + V 0) = N := by rw [add_comm]; exact hAddSubgroupBound
    have hPowBound_74 : w (V 3 + V 0) = N := by rw [add_comm]; exact hAddNeZero_2
    have h21 : w (V 2 + V 1) = N := by rw [add_comm]; exact h12
    have h31 : w (V 3 + V 1) = N := by rw [add_comm]; exact h13
    have h32 : w (V 3 + V 2) = N := by rw [add_comm]; exact h23
    intro k l existsDenCast
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl existsDenCast | assumption
  intro k l existsDenCast
  refine ⟨hsum k l existsDenCast, ?_⟩
  rw [map_mul, hsum k l existsDenCast, hMulEqMapDiv]
  rw [show (P k - P l) - η * (V k + V l) = (P k - η * (V k + V 3)) - (P l - η * (V l + V 3))
    - 2 * (η * V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (hsm2 _ (hV l))

theorem subringIdentityIdentity_94 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul]
  field_simp

theorem nIdentity_52 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ)
    (hvImpl : ∀ i, w (v i) = N) : maxCoordinateValuation w v = N := by
  simp only [maxCoordinateValuation, hvImpl]; exact Finset.sup_const Finset.univ_nonempty N

theorem subringIdentityIdentity_238 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hvImpl : ∀ i, w (v i) = N)
    (i j : Fin 4) : pp D w v i j = w (subringIdentity D (v i / v j)) ^ 7 := by
  rw [pp, nIdentity_52 w v N hvImpl, map_mul, map_mul, hvImpl, hvImpl, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]

theorem powIdentity_1006 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0)
    (hvImpl : ∀ i, w (v i) = N) : matrixIdentityEqToP D w δ v = w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  rw [matrixIdentityEqToP, nIdentity_52 w v N hvImpl, map_mul, map_prod, Valuation.map_pow]
  simp only [hvImpl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)

theorem powLeMax_51 {ε a b : Γ} (h : ε ≤ max a b) : ε ^ 7 ≤ max (a ^ 7) (b ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)

theorem powStrictBound_156 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {M g : Γ}
    (hM : M ≤ g) (hg : g ≠ 0) : w 2 * M ^ 2 < g ^ 2 :=
  calc w 2 * M ^ 2 ≤ w 2 * g ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2

theorem finCasesTryLe {ε : Γ} (W : Fin 4 → Fin 4 → Γ) (h10Impl : W 1 0 = W 0 1)
    (memComplSingletonIff : W 2 0 = W 0 2) (hPowBound_74 : W 3 0 = W 0 3) (h21 : W 2 1 = W 1 2) (h31 : W 3 1 = W 1 3)
    (h32 : W 3 2 = W 2 3) (t0 : ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1 : ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2 : ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (sumBound : a ≠ d)
    (hbc : b ≠ c) (hbdImpl : b ≠ d) (hcd : c ≠ d) : ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, h10Impl, memComplSingletonIff, hPowBound_74, h21, h31, h32] at *) <;> tauto

theorem subringIdentityStrictBound_3 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q)
    (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hfull : ∀ k, w (u k) = N)
    (hmax : ∀ i j, w (subringIdentity D (u i / u j)) ≤ ε)
    (hjj : ∀ i j, i ≠ 3 → j ≠ 3 → w (jjImpl D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (permInProof_12 : ∀ σ : Perm (Fin 4), w (prodMemF D δ q (u ∘ σ)) < ε ^ 2) (σ : Perm (Fin 4))
    (hEqInProof_48 : σ 3 = 3) (hσ2 : w (subringIdentity D (u (σ 2) / u 3)) = ε) :
    w (subringIdentity D (u (σ 0) / u (σ 1)) + subringIdentity D (u (σ 2) / u 3)) < ε := by
  have hvImpl : ∀ i, w ((u ∘ σ) i) = N := fun i => hfull _
  have aevalElim_16 : SubMatrixRelEqCases D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) aevalElim_16 w δ q h2 hA hF
    (by rw [nIdentity_52 w _ N hvImpl]; exact hvImpl 3)).2
  have hNeInProof : ∀ x : Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans hEqInProof_48.symm))
  have hs1 : size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, hEqInProof_48]
    exact max_le (hjj _ _ (hNeInProof 1 (by decide)) (hNeInProof 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0 : size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, hEqInProof_48]
    exact max_le (hjj _ _ (hNeInProof 0 (by decide)) (hNeInProof 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (powStrictBound_156 w h2 (max_le (max_le
    (by rw [hvImpl]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [hvImpl]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, hvImpl]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (prodMemF D δ q (u ∘ σ)) < ε ^ 2 := permInProof_12 σ
  have hB' : w (prodMemF D δ q ((u ∘ σ) ∘ swap 0 1)) < ε ^ 2 := by
    have e : (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ * swap (0 : Fin 4) 1 : Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact permInProof_12 _
  have hsq : ∀ (x : F) (y : F), w x = N → w y < ε ^ 2 → w (x ^ 2 * y) < (N * ε) ^ 2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (hvImpl 1) hA')
    (hsq _ _ (hvImpl 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom : w (subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, hEqInProof_48]; exact hσ2
  have hg : gam D (u ∘ σ) = subringIdentity D (u (σ 0) / u (σ 1)) + subringIdentity D (u (σ 2) / u 3) := by
    simp only [gam, Function.comp_apply, hEqInProof_48]
  rw [map_mul, map_mul, map_mul, hvImpl, hvImpl, hom, hg,
    show (N * ε) ^ 2 = N * N * ε * ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact bLtC_2 hlt

theorem existsHfullValuation (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (hw : ∀ g, primrecSucc (w g) = 0)
    (finrankLog_3 : SubmoduleCondition D w δ q u) (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (hO : ¬ ArithmeticLevelSevenCondition w u)
    (hJImpl : ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (hfull : ∀ k, w (u k) = maxCoordinateValuation w u) :
    ∃ η, DepTauCardDepData D w u η := by
  set N := maxCoordinateValuation w u with hXIdentity_2
  have hN : N ≠ 0 := by rw [← hfull 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have inlInr : 0 < N := zero_lt_iff.mpr hN
  have subringIdentityIdentity_16 : ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i) - subringIdentity D (u j) := fun i j =>
    subringIdentityIdentity_94 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (subringIdentity D (u i / u 3))) Finset.univ_nonempty
  set ε := w (subringIdentity D (u m / u 3)) with univErase_21
  have hmax : ∀ i j, w (subringIdentity D (u i / u j)) ≤ ε := by
    intro i j
    rw [show subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) by
      rw [subringIdentityIdentity_16, subringIdentityIdentity_16, subringIdentityIdentity_16]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have hShapeEqMulPow : ∀ σ : Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => hfull _
  have hpp : ∀ v : Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (subringIdentity D (v i / v j)) ^ 7 :=
    fun v hvImpl => subringIdentityIdentity_238 D w v N hN hvImpl
  have hPowIdentity_511 : ∀ σ : Perm (Fin 4), maxWronskianRatio D w (u ∘ σ) ≤ ε ^ 7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (hShapeEqMulPow σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep : maxWronskianRatio D w u = ε ^ 7 := by
    apply le_antisymm (hPowIdentity_511 1)
    rw [univErase_21, ← hpp u hfull m 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have hCardLeR : dEqAdd D w δ u = (ε ^ 7) ^ 14 := by
    unfold dEqAdd; rw [dif_neg hZImpl, max_eq_left (Finset.sup_le fun k _ => hJImpl k), hep]
  have hε : ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [hCardLeR, h] at this; simp at this
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have dirInProof_13 : ∀ i : Fin 3, ε ≤ max (w (subringIdentity D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (subringIdentity D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => hZImpl ⟨i, h⟩
    have hvImpl : ∀ j, w (toFunInvFun i u j) = N := fun j => hfull _
    rw [pairedWronskianRatio, hpp _ hvImpl, hpp _ hvImpl, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num : 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num : 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have hMulMemAdjoin : ∀ a b, w (subringIdentity D (u a / u b)) = w (subringIdentity D (u b / u a)) := fun a b => by
    rw [subringIdentityIdentity_16, subringIdentityIdentity_16, Valuation.map_sub_swap]
  have hSwapIdentity_5 : ∀ (i : Fin 3) (a b c d : Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (subringIdentity D (u a / u b)) ∨ ε ≤ w (subringIdentity D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := dirInProof_13 i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have pairInProof_27 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (subringIdentity D (u a / u b))) (w (subringIdentity D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 h6Impl =>
    le_max_iff.mpr (finCasesTryLe (fun a b => w (subringIdentity D (u a / u b))) (hMulMemAdjoin 1 0) (hMulMemAdjoin 2 0)
      (hMulMemAdjoin 3 0) (hMulMemAdjoin 2 1) (hMulMemAdjoin 3 1) (hMulMemAdjoin 3 2) (hSwapIdentity_5 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (hSwapIdentity_5 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := hSwapIdentity_5 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [hMulMemAdjoin 2 1] at h)
      a b c d h1 h2 h3 h4 h5 h6Impl)
  have valuationAlgebraMap_5 : ∀ σ : Perm (Fin 4), ∀ i : Fin 3, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro σ i hLogBound
    have hvImpl : ∀ j, w (toFunInvFun i (u ∘ σ) j) = N := fun j => hfull _
    have h1 := hLogBound.1
    rw [pairedWronskianRatio, hpp _ hvImpl, hpp _ hvImpl] at h1
    have h2' : maxWronskianRatio D w (toFunInvFun i (u ∘ σ)) ≤ ε ^ 7 := hPowIdentity_511 ((swap 1 i.succ).trans σ)
    set π : Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := pairInProof_27 (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (powLeMax_51 hp))
  have permInProof_12 : ∀ σ : Perm (Fin 4), w (prodMemF D δ q (u ∘ σ)) < ε ^ 2 := by
    intro σ
    have hlowImpl := finrankLog_3 σ (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨valuationAlgebraMap_5 σ, Or.inl ⟨by rw [nIdentity_52 w _ N (hShapeEqMulPow σ)]; exact hShapeEqMulPow σ 0, rfl⟩⟩)
    have hx : w ((∏ i, (u ∘ σ) i) ^ 2 * (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0)
        = w (prodMemF D δ q (u ∘ σ)) ^ 7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [hShapeEqMulPow σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1 : (w (prodMemF D δ q (u ∘ σ)) ^ 7) ^ 7 = w (prodMemF D δ q (u ∘ σ)) ^ 49 := by
      rw [← pow_mul]
    have e2 : (ε ^ 7) ^ 14 = (ε ^ 2) ^ 49 := by rw [← pow_mul, ← pow_mul]
    rw [hCardLeR, isUnitIffEval, hx, e1, e2] at hlowImpl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hlowImpl
  have hSwap : ∀ k, w (jjImpl D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := hJImpl k
    rw [powIdentity_1006 D w δ (u ∘ swap 0 k) N hN (fun i => hfull _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hSubIdentity_40 : ∀ g h, jjImpl D δ h g = - jjImpl D δ g h := by
    intro g h; simp only [jjImpl, symbol]; ring
  have hjj : ∀ i j, i ≠ 3 → j ≠ 3 → w (jjImpl D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0 : w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := hSwap 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1 : w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := hSwap 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2 : w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := hSwap 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have b0Impl : w (jjImpl D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [hSubIdentity_40, Valuation.map_neg]
    have b1Impl : w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [hSubIdentity_40, Valuation.map_neg]
    have b2Impl : w (jjImpl D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [hSubIdentity_40, Valuation.map_neg]
    have hd : ∀ g, w (jjImpl D δ g g) ≤ ε := fun g => by simp [jjImpl, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have hgam := subringIdentityStrictBound_3 hL D u hu w δ q h2 hA hF N ε hN hε hfull hmax hjj permInProof_12
  have hMBound : m ≠ 3 := by
    rintro rfl; apply hε; rw [univErase_21, div_self (hu.ne 3)]; simp [subringIdentity]
  obtain ⟨τ, hInrEqLog_2, inlInProof_57, hdiagInProof⟩ : ∃ τ : Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm hMBound), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have hHfullIdentity : ∀ i, w ((u ∘ τ) i) = N := fun i => hfull _
  have hs : (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have coneInProof_46 : ∀ k, subringIdentity D ((u ∘ τ) k / (u ∘ τ) 3) = subringIdentity D ((u ∘ τ) k) - subringIdentity D ((u ∘ τ) 3) :=
    fun k => subringIdentityIdentity_16 (τ k) (τ 3)
  have hdimLe : subringIdentity D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [coneInProof_46, sub_self]
  have hR1 : (u ∘ τ) 0 * subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3) + (u ∘ τ) 1 * subringIdentity D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2 * subringIdentity D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have hVLeK : ∀ k, (u ∘ τ) k * subringIdentity D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [subringIdentity, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD : D ((u ∘ τ) 0) + D ((u ∘ τ) 1) + D ((u ∘ τ) 2) + D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [coneInProof_46, coneInProof_46, coneInProof_46]
    linear_combination hVLeK 0 + hVLeK 1 + hVLeK 2 + hD - subringIdentity D ((u ∘ τ) 3) * hs + hVLeK 3
  have hp0 : w (subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, inlInProof_57, hInrEqLog_2]
    exact univErase_21.symm
  have hR2Impl : w (subringIdentity D ((u ∘ τ) 1 / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have ackBound_4 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 := by decide
    have realInProof_37 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 := by decide
    have impCastHomEq : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 := by decide
    have hPowEqOne_3 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 := by decide
    have h := hgam (τ * (swap 0 1 * swap 1 2)) (by rw [Perm.mul_apply, hPowEqOne_3, hInrEqLog_2])
      (by rw [Perm.mul_apply, impCastHomEq, inlInProof_57])
    simp only [Perm.mul_apply, ackBound_4, realInProof_37, impCastHomEq, inlInProof_57] at h
    have e : subringIdentity D ((u ∘ τ) 1 / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + subringIdentity D ((u ∘ τ) 0 / (u ∘ τ) 3) = subringIdentity D (u (τ 1) / u (τ 2)) + subringIdentity D (u m / u 3) := by
      simp only [Function.comp_apply, inlInProof_57, hInrEqLog_2, subringIdentityIdentity_16]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (subringIdentity D ((u ∘ τ) a / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (subringIdentity D ((u ∘ τ) c / (u ∘ τ) 3) - subringIdentity D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 h6Impl
    have := pairInProof_27 (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne h6Impl)
    simp only [Function.comp_apply, subringIdentityIdentity_16] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have hO' : ∃ i j, ¬ w ((u ∘ τ) i + (u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, hdiagInProof] using this
  obtain ⟨η, hη⟩ := addIdentity_1016 w h2 (u ∘ τ) (fun k => subringIdentity D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε hHfullIdentity hs hdimLe hR1 hp0 (fun i => hmax _ _) hR2Impl
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hO'
  refine ⟨η, ?_⟩
  unfold DepTauCardDepData
  refine ⟨fun k hk => ?_, fun k l existsDenCast _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, hdiagInProof] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne existsDenCast)).2
    simp only [Function.comp_apply, hdiagInProof] at this
    rwa [subringIdentityIdentity_16 k, subringIdentityIdentity_16 l, sub_sub_sub_cancel_right, ← subringIdentityIdentity_16 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (hfull _) (ne_of_lt h)

theorem subringIdentityDerivationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (k l : Fin 4) : pp D w u k l = pp D w u l k := by
  have h : subringIdentity D (u l / u k) = -subringIdentity D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]

theorem addIdentity_1191 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (a : Fin 4) (hfull : ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u)
    (ha : w (u a) < maxCoordinateValuation w u) (k : Fin 4) (hk : k ≠ 0) : w (u 0 + u k) = maxCoordinateValuation w u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key : ∀ x y, w x < maxCoordinateValuation w u → w y = maxCoordinateValuation w u → w (x + y) = maxCoordinateValuation w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have keyImpl : ∀ x y z, x = -(y + z) → w y < maxCoordinateValuation w u → w z = maxCoordinateValuation w u → w x = maxCoordinateValuation w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have lamInProof_97 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases lamInProof_97 k with rfl | rfl | rfl | rfl <;> rcases lamInProof_97 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (hfull _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (hfull _ (by decide)))
    | exact keyImpl _ _ (u 3) (by linear_combination h4) ha (hfull 3 (by decide))
    | exact keyImpl _ _ (u 2) (by linear_combination h4) ha (hfull 2 (by decide))
    | exact keyImpl _ _ (u 1) (by linear_combination h4) ha (hfull 1 (by decide))

theorem iNeSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (h2 : w 2 < 1) (x : Fin 4 → F) (N : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (hNeInProof : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) = N) (h2' : w (x 2) = N) (h3 : w (x 3) = N)
    (hM : subringIdentity D (x 1 / x 2) ≠ 0)
    (hp : w (x 0 * subringIdentity D (x 0 / x 3)) < N * w (subringIdentity D (x 1 / x 2))) :
    ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (subringIdentity D (x i / x j) - subringIdentity D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) <
        w (subringIdentity D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) := by
  set f : Fin 4 → F := fun i => D (x i) / x i with hfdefImpl
  have hom : ∀ i j, subringIdentity D (x i / x j) = f i - f j := by
    intro i j
    have hi := hNeInProof i
    have hj := hNeInProof j
    simp only [subringIdentity, hfdefImpl, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [hfdefImpl]
    field_simp [hNeInProof i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : N ≠ 0 := by
    rw [← h1]
    simpa using hNeInProof 1
  have hNpos : 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have hMPos : 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM : 0 < N * w (f 1 - f 2) := mul_pos hNpos hMPos
  have hSmallIdentity_2 : ∀ g, w g ≤ N * w (f 1 - f 2) → w (2 * g) < N * w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2 * w g ≤ w 2 * (N * w (f 1 - f 2)) := by gcongr
      _ < 1 * (N * w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum : ∀ y z, w y = N → w z < N → w (y + z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs : ∀ i j y z, x i + x j = -(y + z) → w y = N → w z < N → w (x i + x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12 : w (x 1 + x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13 : w (x 1 + x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23 : w (x 2 + x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have hMaxEqLeMaxRight_4 : x 1 + x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have torsionPoints_9 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a - b) < N * w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have hMulStrictBound_6 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a + b) < N * w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA : w (x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) < N * w (f 1 - f 2) := by
    refine torsionPoints_9 _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 hMPos
  have hle : ∀ y, w y = N → w ((f 1 - f 2) * y) ≤ N * w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have hle2 : w (x 2 * (f 1 - f 2)) ≤ N * w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key : ∀ i j, w (x i + x j) = N → ∀ E, (f i - f j) * (x 1 + x 2) -
      (f 1 - f 2) * (x i + x j) = E → w E < N * w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j)) <
        w ((f 1 - f 2) / (x 1 + x 2) * (x i + x j)) := by
    intro i j hij E hE hNormLeMul
    have hT : f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j) = E / (x 1 + x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ hNpos,
      mul_comm]
    exact hNormLeMul
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx)
      (hMulStrictBound_6 _ _ hA (hSmallIdentity_2 _ hle2))
  ·
    have e : x 2 + x 1 = x 1 + x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2 * ((f 1 - f 2) * (x 1 + x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact hSmallIdentity_2 _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx) hA
  ·
    have e : x 3 + x 1 = x 1 + x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3) + 2 * (x 2 * (f 1 - f 2))) -
        2 * ((f 1 - f 2) * (x 1 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine torsionPoints_9 _ _ ?_ (hSmallIdentity_2 _ (hle _ h13))
    rw [Valuation.map_neg]
    exact hMulStrictBound_6 _ _ hA (hSmallIdentity_2 _ hle2)
  ·
    have e : x 3 + x 2 = x 2 + x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) - 2 * ((f 1 - f 2) * (x 2 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine torsionPoints_9 _ _ ?_ (hSmallIdentity_2 _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA

theorem mulStrictBound_19 {s X N M : Γ} (hs : s < N) (h : s * X ^ 7 < N * M ^ 7) :
    s * X < N * M := by
  by_contra hc
  rw [not_lt] at hc
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h1 : (N * M) ^ 7 ≤ s ^ 6 * (s * X ^ 7) := by
    calc (N * M) ^ 7 ≤ (s * X) ^ 7 := pow_le_pow_left' hc 7
      _ = s ^ 6 * (s * X ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * X ^ 7) ≤ N ^ 6 * (s * X ^ 7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3 : N ^ 6 * (s * X ^ 7) < N ^ 6 * (N * M ^ 7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4 : N ^ 6 * (N * M ^ 7) = (N * M) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))

theorem xIdentity_202 : ∀ a b c d x : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem dirNe_3 : ∀ a : Fin 4, ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide

theorem bDistinct_5 : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

theorem valueEqZero_967 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (k : Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, subringIdentity, div_self (hu k)]

theorem subringIdentityIdentity_92 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (h2 : w 2 < 1) (a : Fin 4)
    (hfull : ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u) (ha : w (u a) < maxCoordinateValuation w u)
    (hp : ∀ j, j ≠ a → pp D w u a j < maxWronskianRatio D w u) :
    ∃ η, ∀ k l : Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
      w (subringIdentity D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l)) := by
  have hNeInProof := hu.ne
  have hN : maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have hNpos : 0 < maxCoordinateValuation w u := pos_iff_ne_zero.mpr hN
  have hsn : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨b0Impl, c0, h1, h2, h3⟩ := dirNe_3 a
    exact ⟨(b0Impl, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin 4 × Fin 4 => w (subringIdentity D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := bDistinct_5 a b c hba hca hbc
  have hep : 0 < maxWronskianRatio D w u := by
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    have pEqZero_2 : subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hNeInProof i) (hNeInProof j))
    have hpp : pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (hNeInProof i) (hNeInProof j)) (pow_ne_zero 7 pEqZero_2))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : maxWronskianRatio D w u = pp D w u i j := hij
  have hia : i ≠ a := by
    rintro rfl
    by_cases hj : j = i
    · subst hj
      rw [valueEqZero_967 D w u hNeInProof] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have hjaImpl : j ≠ a := by
    rintro rfl
    rw [subringIdentityDerivationEq D w u hNeInProof] at hij'
    exact (hp i hia).ne hij'.symm
  have hii : i ≠ j := by
    rintro rfl
    rw [valueEqZero_967 D w u hNeInProof] at hij'
    exact hep.ne' hij'
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (subringIdentity D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, hfull k hk, hfull l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle : maxWronskianRatio D w u ≤ w (subringIdentity D (u b / u c)) ^ 7 := by
    rw [hij', hfp i j hia hjaImpl]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, hjaImpl, hii⟩) 7
  have hM : subringIdentity D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact xIdentity_202 a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd : w (u a * subringIdentity D (u a / u d)) < maxCoordinateValuation w u * w (subringIdentity D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, hfull d hda, div_lt_iff₀ (pow_pos hNpos 2)] at h1
    rw [map_mul]
    refine mulStrictBound_19 ha ?_
    refine (mul_lt_mul_iff_of_pos_right hNpos).mp ?_
    calc w (u a) * w (subringIdentity D (u a / u d)) ^ 7 * maxCoordinateValuation w u
        = w (u a) * maxCoordinateValuation w u * w (subringIdentity D (u a / u d)) ^ 7 := by
          ac_rfl
      _ < w (subringIdentity D (u b / u c)) ^ 7 * maxCoordinateValuation w u ^ 2 := h1
      _ = maxCoordinateValuation w u * w (subringIdentity D (u b / u c)) ^ 7 * maxCoordinateValuation w u := by
          rw [pow_two]
          ac_rfl
  have core := iNeSubringIdentity D w h2 ![u a, u b, u c, u d] (maxCoordinateValuation w u) hsum
    (fun i => by fin_cases i <;> simp [hNeInProof]) ha (hfull b hba) (hfull c hca) (hfull d hda)
    hM hpd
  refine ⟨subringIdentity D (u b / u c) / (u b + u c), fun k l existsDenCast hk hl => ?_⟩
  have hka : k ≠ a := fun h => (h ▸ ha).ne hk
  have hla : l ≠ a := fun h => (h ▸ ha).ne hl
  rcases xIdentity_202 a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases xIdentity_202 a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) existsDenCast
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))

theorem powStrictBound_61 {s N Y Z : Γ} (hs : s < N) (hZImpl : 0 < s * Z ^ 7)
    (h : N * Y ≤ s * Z) : N * Y ^ 7 < s * Z ^ 7 := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h6Impl : s ^ 6 < N ^ 6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1 : N ^ 6 * (N * Y ^ 7) ≤ s ^ 6 * (s * Z ^ 7) := by
    calc N ^ 6 * (N * Y ^ 7) = (N * Y) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s * Z) ^ 7 := pow_le_pow_left' h 7
      _ = s ^ 6 * (s * Z ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * Z ^ 7) < N ^ 6 * (s * Z ^ 7) := mul_lt_mul_of_pos_right h6Impl hZImpl
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le

theorem subringIdentityStrictBound_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) (N E : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (hNeInProof : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) < N) (h2 : w (x 2) = N) (h3 : w (x 3) = N)
    (hE : 0 < E) (hle : ∀ i j, w (x i * x j * subringIdentity D (x i / x j) ^ 7) ≤ E * N ^ 2) :
    w (x 0 * x 1 * subringIdentity D (x 0 / x 1) ^ 7) < E * N ^ 2 ∧
      w (x 2 * x 3 * subringIdentity D (x 2 / x 3) ^ 7) < E * N ^ 2 := by
  set f : Fin 4 → F := fun i => D (x i) / x i with hfdefImpl
  have hom : ∀ i j, subringIdentity D (x i / x j) = f i - f j := by
    intro i j
    have hi := hNeInProof i
    have hj := hNeInProof j
    simp only [subringIdentity, hfdefImpl, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [hfdefImpl]
    field_simp [hNeInProof i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : 0 < N := lt_of_le_of_lt zero_le h0
  have primesInProof_23 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hrel : x 3 * (f 3 - f 2) = -(x 0 * (f 0 - f 2) + x 1 * (f 1 - f 2)) := by
    linear_combination hf - f 2 * hx
  have hptImpl : ∀ t : Fin 4, w (x t * x 2 * subringIdentity D (x t / x 2) ^ 7) =
      w (x t) * N * w (f t - f 2) ^ 7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub : f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have hmxImpl : w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key : ∀ t s : Fin 4, w (x t) < N → w (x s) < N → w (x 0) * w (x 1) = w (x t) * w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0 * x 1 * (f 0 - f 1) ^ 7) < E * N ^ 2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have : w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using hNeInProof t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have h0Impl : w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [h0Impl, zero_pow (by norm_num), mul_zero]
        exact primesInProof_23
      calc w (x t) * w (x s) * w (f 0 - f 1) ^ 7 ≤ w (x t) * w (x s) * w (f t - f 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s) * (w (x t) * w (f t - f 2) ^ 7) := by ac_rfl
        _ < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (hptImpl t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (hmxImpl.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (hmxImpl.trans (max_le le_rfl h))
  ·
    have hmxImpl : w (x 3 * (f 3 - f 2)) ≤
        max (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23 : w (x 2 * x 3 * (f 2 - f 3) ^ 7) = N * (N * w (f 3 - f 2) ^ 7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key : ∀ t : Fin 4, w (x t) < N → w (x 3 * (f 3 - f 2)) ≤ w (x t * (f t - f 2)) →
        w (x 2 * x 3 * (f 2 - f 3) ^ 7) < E * N ^ 2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have hz' : w (x t) * w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have : w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact primesInProof_23
      have hs := powStrictBound_61 ht (pos_iff_ne_zero.mpr hz) hle'
      calc N * (N * w (f 3 - f 2) ^ 7) < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (hptImpl t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) with h | h
    · exact key 1 h1 (hmxImpl.trans (max_le h le_rfl))
    · exact key 0 h0 (hmxImpl.trans (max_le le_rfl h))

theorem unfoldLeAntisymmEq_31 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))

theorem swapIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (x y : Fin 4) :
    pp D w (toFunInvFun i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold toFunInvFun
  rw [pp, unfoldLeAntisymmEq_31]
  rfl

theorem valuePos_183 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) :
    0 < maxWronskianRatio D w u := by
  have hNeInProof := hu.ne
  have hN : maxCoordinateValuation w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = maxCoordinateValuation w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (hNeInProof 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
  have pEqZero_2 : subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hNeInProof i) (hNeInProof j))
  have hpp : pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (hNeInProof i) (hNeInProof j)) (pow_ne_zero 7 pEqZero_2))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))

theorem cDistinct_18 : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide

theorem swapIdentity_13 : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i : Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide

theorem hNposLtOfLeOfLt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) {a b : Fin 4}
    (hab : a ≠ b) (ha : w (u a) < maxCoordinateValuation w u) (hb : w (u b) < maxCoordinateValuation w u) : False := by
  have hNeInProof := hu.ne
  have hNpos : 0 < maxCoordinateValuation w u := lt_of_le_of_lt zero_le ha
  have hle : ∀ k, w (u k) ≤ maxCoordinateValuation w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := cDistinct_18 a b hab
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact xIdentity_202 a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : maxCoordinateValuation w u = w (u m) := hm
  have hallImpl : ¬ (w (u c) < maxCoordinateValuation w u ∧ w (u d) < maxCoordinateValuation w u) := by
    rintro ⟨hc, hd⟩
    rcases xIdentity_202 a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc : w (u c) = maxCoordinateValuation w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => hallImpl ⟨hc, ?_⟩)
    have e : u d = -(u a + u b + u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd : w (u d) = maxCoordinateValuation w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => hallImpl ⟨?_, hd⟩)
    have e : u c = -(u a + u b + u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := valuePos_183 D u hu w
  have hSubringIdentityIdentity_30 : ∀ p q : Fin 4, w (u p * u q * subringIdentity D (u p / u q) ^ 7) ≤ maxWronskianRatio D w u * maxCoordinateValuation w u ^ 2 :=
    fun p q => (div_le_iff₀ (pow_pos hNpos 2)).mp
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := subringIdentityStrictBound_2 D w (u ∘ ![a, b, c, d]) (maxCoordinateValuation w u) (maxWronskianRatio D w u)
    (by simpa using hsum) (fun i => hNeInProof _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => hSubringIdentityIdentity_30 _ _)
  have hAB' : pp D w u a b < maxWronskianRatio D w u := by
    rw [pp, div_lt_iff₀ (pow_pos hNpos 2)]
    simpa using hAB
  have hSubsemiringDepIdentity : pp D w u c d < maxWronskianRatio D w u := by
    rw [pp, div_lt_iff₀ (pow_pos hNpos 2)]
    simpa using hCD
  have hP : ∀ x y : Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < maxWronskianRatio D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [subringIdentityDerivationEq D w u hNeInProof]
      exact hAB'
    · exact hSubsemiringDepIdentity
    · rw [subringIdentityDerivationEq D w u hNeInProof]
      exact hSubsemiringDepIdentity
  obtain ⟨i, h01Impl, h23⟩ := swapIdentity_13 a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine hZImpl ⟨i, ?_⟩
  show max (pp D w (toFunInvFun i u) 0 1) (pp D w (toFunInvFun i u) 2 3) < maxWronskianRatio D w u
  rw [swapIdentity_7, swapIdentity_7]
  exact max_lt (hP _ _ h01Impl) (hP _ _ h23)

theorem dirEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) (x y : Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, unfoldLeAntisymmEq_31]
  rfl

theorem unfoldLeAntisymmEq_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ ρ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [dirEq_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [dirEq_2] using this

theorem nonnegativeStrictBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (ρ : Perm (Fin 4)) : ¬ pairedWronskianRatio D w (u ∘ ρ) < maxWronskianRatio D w u := by
  intro h
  have hNeInProof := hu.ne
  have h01Impl : pp D w u (ρ 0) (ρ 1) < maxWronskianRatio D w u :=
    lt_of_le_of_lt (by rw [← dirEq_2]; exact le_max_left _ _) h
  have h23 : pp D w u (ρ 2) (ρ 3) < maxWronskianRatio D w u :=
    lt_of_le_of_lt (by rw [← dirEq_2]; exact le_max_right _ _) h
  have hP : ∀ x y : Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < maxWronskianRatio D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h01Impl
    · rw [subringIdentityDerivationEq D w u hNeInProof]
      exact h01Impl
    · exact h23
    · rw [subringIdentityDerivationEq D w u hNeInProof]
      exact h23
  have hinj : ∀ x y : Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, hMapDivIdentity, hMulEqZeroIdentity_2⟩ := swapIdentity_13 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine hZImpl ⟨i, ?_⟩
  show max (pp D w (toFunInvFun i u) 0 1) (pp D w (toFunInvFun i u) 2 3) < maxWronskianRatio D w u
  rw [swapIdentity_7, swapIdentity_7]
  exact max_lt (hP _ _ hMapDivIdentity) (hP _ _ hMulEqZeroIdentity_2)

theorem powIdentity_543 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (hJImpl : ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) :
    dEqAdd D w δ u = maxWronskianRatio D w u ^ 14 := by
  unfold dEqAdd
  rw [dif_neg hZImpl, max_eq_left (Finset.sup_le fun k _ => hJImpl k)]

theorem prodLtPow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (finrankLog_3 : SubmoduleCondition D w δ q u) (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (hJImpl : ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u)
    (σ : Perm (Fin 4)) (hσ : w (u (σ 0)) = maxCoordinateValuation w u) :
    w ((∏ i, u i) ^ 2 * prodMemF D δ q (u ∘ σ) ^ 7) < maxWronskianRatio D w u ^ 2 * maxCoordinateValuation w u ^ 8 := by
  have hNeInProof := hu.ne
  have hN : 0 < maxCoordinateValuation w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hNeInProof _))
  have hIs : GamEquivCondition D w δ q (u ∘ σ) (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [unfoldLeAntisymmEq_31]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e : toFunInvFun i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
    rw [e, unfoldLeAntisymmEq_13] at h1
    exact nonnegativeStrictBound_7 D u hu w hZImpl _ h1
  have hl := finrankLog_3 σ _ hIs
  rw [powIdentity_543 D u w δ hZImpl hJImpl, isUnitIffEval, show maxWronskianRatio D w u ^ 14 = (maxWronskianRatio D w u ^ 2) ^ 7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have hprodImpl : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hprodImpl] at hl'
  have hu0 : w ((u ∘ σ) 0) = maxCoordinateValuation w u := hσ
  have e2 : (∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
      (∏ i, u i) ^ 2 * prodMemF D δ q (u ∘ σ) ^ 7 / (u ∘ σ) 0 ^ 8 := by
    have := hNeInProof (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'

def subringIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B C : F) : F :=
  δ A / A * subringIdentity D B - δ B / B * subringIdentity D A + δ B / B * subringIdentity D C - δ C / C * subringIdentity D B +
    δ C / C * subringIdentity D A - δ A / A * subringIdentity D C

theorem subringIdentityLeMax_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≠ 0)
    {A B C : F} (hA0Impl : A ≠ 0) (hB0 : B ≠ 0) (hC0Impl : C ≠ 0) :
    w (jjImpl D δ (A / C) (B / C) - subringIdentity_46 D δ A B C / 2) ≤
      max (w (subringIdentity D (A / C))) (w (subringIdentity D (B / C))) := by
  have memComplSingletonIff : (2 : F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set E1Impl := δ A - A / C * δ C - C * δ (A / C) with hToNatLeRfl
  set E2 := δ B - B / C * δ C - C * δ (B / C) with dirInProof_20
  have hE1 : w E1Impl ≤ w 2 * w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A hC0Impl, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr hC0Impl)] at this
    simpa [hToNatLeRfl] using this
  have hE2Impl : w E2 ≤ w 2 * w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B hC0Impl, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr hC0Impl)] at this
    simpa [dirInProof_20] using this
  have hidImpl : jjImpl D δ (A / C) (B / C) - subringIdentity_46 D δ A B C / 2 =
      (-(E1Impl / A) * subringIdentity D (B / C) + E2 / B * subringIdentity D (A / C)) / 2 := by
    have hdA : δ (A / C) = (δ A - A / C * δ C - E1Impl) / C := by
      rw [hToNatLeRfl]
      field_simp
      ring
    have hdB : δ (B / C) = (δ B - B / C * δ C - E2) / C := by
      rw [dirInProof_20]
      field_simp
      ring
    simp only [jjImpl, symbol, subringIdentity_46, subringIdentity, Derivation.leibniz_div, smul_eq_mul, hdA, hdB]
    field_simp
    ring
  rw [hidImpl, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w E1Impl / w A * w (subringIdentity D (B / C)) ≤ w 2 * w (subringIdentity D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hA0Impl))]
          exact hE1
      _ ≤ max (w (subringIdentity D (A / C))) (w (subringIdentity D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B * w (subringIdentity D (A / C)) ≤ w 2 * w (subringIdentity D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact hE2Impl
      _ ≤ max (w (subringIdentity D (A / C))) (w (subringIdentity D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _

theorem pNeSwap_2 : ∀ m p a j : Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide

theorem subringIdentityLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≠ 0)
    (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (Ω : Γ) (mvPowerSeriesPderiv : ∀ x y, w (subringIdentity D (u x / u y)) ≤ Ω)
    (m p a j : Fin 4) (hpmImpl : p ≠ m) (ham : a ≠ m) (hjm : j ≠ m) (hpa : p ≠ a) (hpj : p ≠ j)
    (haj : a ≠ j)
    (hjk : w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (jjImpl D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have hExpBound_9 : ∀ A B C : Fin 4, w (jjImpl D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (subringIdentity_46 D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := subringIdentityLeMax_17 D w δ hA h2 (hNeInProof A) (hNeInProof B) (hNeInProof C)
    have e : subringIdentity_46 D δ (u A) (u B) (u C) / 2 = jjImpl D δ (u A / u C) (u B / u C) -
        (jjImpl D δ (u A / u C) (u B / u C) - subringIdentity_46 D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (mvPowerSeriesPderiv _ _) (mvPowerSeriesPderiv _ _))))
  have hw : ∀ x : F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ : w (subringIdentity_46 D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases pNeSwap_2 m p a j hpmImpl ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := hExpBound_9 _ _ _ hjk
    · exact hh
    · rwa [show subringIdentity_46 D δ (u a) (u j) (u p) = subringIdentity_46 D δ (u p) (u a) (u j) by
        unfold subringIdentity_46; ring] at hh
    · rwa [show subringIdentity_46 D δ (u j) (u p) (u a) = subringIdentity_46 D δ (u p) (u a) (u j) by
        unfold subringIdentity_46; ring] at hh
    · rwa [show subringIdentity_46 D δ (u a) (u p) (u j) = -subringIdentity_46 D δ (u p) (u a) (u j) by
        unfold subringIdentity_46; ring, hw] at hh
    · rwa [show subringIdentity_46 D δ (u p) (u j) (u a) = -subringIdentity_46 D δ (u p) (u a) (u j) by
        unfold subringIdentity_46; ring, hw] at hh
    · rwa [show subringIdentity_46 D δ (u j) (u a) (u p) = -subringIdentity_46 D δ (u p) (u a) (u j) by
        unfold subringIdentity_46; ring, hw] at hh
  have hn := subringIdentityLeMax_17 D w δ hA h2 (hNeInProof p) (hNeInProof a) (hNeInProof j)
  have e : jjImpl D δ (u p / u j) (u a / u j) = subringIdentity_46 D δ (u p) (u a) (u j) / 2 +
      (jjImpl D δ (u p / u j) (u a / u j) - subringIdentity_46 D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (mvPowerSeriesPderiv _ _) (mvPowerSeriesPderiv _ _))))

theorem subringIdentityIdentity_242 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (h / g) = -subringIdentity D (g / h) := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem equivSumComp_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem xEqY_73 : ∀ k l a j : Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y : Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 h6Impl x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

theorem prodEqPow_10 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (a : Fin 4)
    (hfull : ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u) : w (∏ i, u i) = w (u a) * maxCoordinateValuation w u ^ 3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => hfull k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem gamUnfold {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (N Ω : Γ)
    (h2 : w 2 < 1) (hN : 0 < N) (mvPowerSeriesPderiv : 0 < Ω)
    (h0 : w (v 0) = N) (h1 : w (v 1) = N) (h3 : w (v 3) = N)
    (subringIdentity_63 : w (subringIdentity D (v 2 / v 3)) = Ω) (subringIdentity_62 : w (subringIdentity D (v 0 / v 1)) < Ω)
    (subringIdentity_61 : w (subringIdentity D (v 1 / v 3)) ≤ Ω) (subringIdentity_64 : w (subringIdentity D (v 0 / v 3)) ≤ Ω)
    (hj1 : w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0 : w (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (hh1Impl : w (prodMemF D δ q v) < Ω ^ 2) (listHeightLog : w (prodMemF D δ q (v ∘ swap 0 1)) < Ω ^ 2)
    (hK : w (v 1 ^ 2 * prodMemF D δ q v + v 0 ^ 2 * prodMemF D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * subringIdentity D (v 2 / v 3) * gam D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * subringIdentity D (v 2 / v 3))) ^ 2) :
    False := by
  have hgam : w (gam D v) = Ω := by
    unfold gam
    rw [w.map_add_eq_of_lt_right (subringIdentity_62.trans_eq subringIdentity_63.symm), subringIdentity_63]
  have hP : w (v 0 * v 1 * subringIdentity D (v 2 / v 3) * gam D v) = (N * Ω) ^ 2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, subringIdentity_63, hgam, pow_two]
    ac_rfl
  have hX1 : w (v 1 ^ 2 * prodMemF D δ q v) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left hh1Impl (pow_pos hN 2)
  have hClosedBallMembership : w (v 0 ^ 2 * prodMemF D δ q (v ∘ swap 0 1)) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left listHeightLog (pow_pos hN 2)
  have hLHS : w (v 1 ^ 2 * prodMemF D δ q v + v 0 ^ 2 * prodMemF D δ q (v ∘ swap 0 1) -
      v 0 * v 1 * subringIdentity D (v 2 / v 3) * gam D v) = (N * Ω) ^ 2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 hClosedBallMembership).trans_eq hP.symm), hP]
  have hs1 : size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le subringIdentity_61 subringIdentity_63.le)
  have hs0 : size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le subringIdentity_64 subringIdentity_63.le)
  have hM : max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * subringIdentity D (v 2 / v 3))) ≤ N * Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, subringIdentity_63]
  have hlt : w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * subringIdentity D (v 2 / v 3))) ^ 2 <
      (N * Ω) ^ 2 :=
    calc _ ≤ w 2 * (N * Ω) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1 * (N * Ω) ^ 2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN mvPowerSeriesPderiv) 2)
      _ = (N * Ω) ^ 2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)

theorem ltOfLeOfLtZeroLeLt_6 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q)
    (finrankLog_3 : SubmoduleCondition D w δ q u) (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u)
    (hJImpl : ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (a : Fin 4)
    (hfull : ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u) (ha : w (u a) < maxCoordinateValuation w u) (j : Fin 4)
    (hj : j ≠ a) : pp D w u a j < maxWronskianRatio D w u := by
  have hNeInProof := hu.ne
  have hN : 0 < maxCoordinateValuation w u := lt_of_le_of_lt zero_le ha
  have hep := valuePos_183 D u hu w
  have hua : 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hNeInProof a))
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hRootNeValuation : w 2 ≠ 0 := (w.ne_zero_iff).mpr ofMulPow_2
  obtain ⟨maxNonnegative, hjs, hjmax⟩ := (Finset.univ.filter fun i : Fin 4 => i ≠ a).exists_max_image
    (fun i => w (subringIdentity D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs hjmax
  have hmono : ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a maxNonnegative := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hfull i hi, hfull maxNonnegative hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (hjmax i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (subringIdentity D (u a / u maxNonnegative)) with spaceBall
  have hE : maxWronskianRatio D w u * maxCoordinateValuation w u ≤ w (u a) * Ω ^ 7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, hfull maxNonnegative hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc maxWronskianRatio D w u * maxCoordinateValuation w u * maxCoordinateValuation w u = maxWronskianRatio D w u * maxCoordinateValuation w u ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a) * maxCoordinateValuation w u * Ω ^ 7 := h1
      _ = w (u a) * Ω ^ 7 * maxCoordinateValuation w u := by ac_rfl
  have hValuePos_45 : 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (subringIdentity D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, hfull k hk, hfull l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have hSubringIdentityEqBy_4 : ∀ k l, k ≠ a → l ≠ a → w (subringIdentity D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1 : w (subringIdentity D (u k / u l)) ^ 7 * maxCoordinateValuation w u < Ω ^ 7 * maxCoordinateValuation w u := by
      calc w (subringIdentity D (u k / u l)) ^ 7 * maxCoordinateValuation w u ≤ maxWronskianRatio D w u * maxCoordinateValuation w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a) * Ω ^ 7 := hE
        _ < maxCoordinateValuation w u * Ω ^ 7 := mul_lt_mul_of_pos_right ha (pow_pos hValuePos_45 7)
        _ = Ω ^ 7 * maxCoordinateValuation w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have hSubringIdentityEqBy_26 : ∀ x y, w (subringIdentity D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy]
        simp [subringIdentity, div_self (hNeInProof a)]
      · rw [hx]
        exact hjmax y hy
    · by_cases hy : y = a
      · rw [hy, subringIdentityIdentity_242 D (hNeInProof a) (hNeInProof x), Valuation.map_neg]
        exact hjmax x hx
      · exact (hSubringIdentityEqBy_4 x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, existsDenCast⟩ := cDistinct_18 a maxNonnegative (Ne.symm hjs)
  have hprodImpl := prodEqPow_10 w u a hfull
  have hMDistinct_2 : ∀ m, m ≠ a →
      w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := hJImpl m
    rw [matrixIdentityEqToP, unfoldLeAntisymmEq_31, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, hprodImpl] at h1
    have h2' : w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 *
        (w (u a) * maxCoordinateValuation w u ^ 3) ≤ Ω ^ 7 * (w (u a) * maxCoordinateValuation w u ^ 3) := by
      calc _ = w (u a) * maxCoordinateValuation w u ^ 3 *
            w (jjImpl D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 :=
            mul_comm _ _
        _ ≤ maxWronskianRatio D w u * maxCoordinateValuation w u ^ 4 := h1
        _ = maxWronskianRatio D w u * maxCoordinateValuation w u * maxCoordinateValuation w u ^ 3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a) * Ω ^ 7 * maxCoordinateValuation w u ^ 3 := mul_le_mul' hE le_rfl
        _ = Ω ^ 7 * (w (u a) * maxCoordinateValuation w u ^ 3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := subringIdentityLe D w δ hA hRootNeValuation u hNeInProof Ω hSubringIdentityEqBy_26 k l a maxNonnegative existsDenCast.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (hMDistinct_2 k hka)
  have hjk := subringIdentityLe D w δ hA hRootNeValuation u hNeInProof Ω hSubringIdentityEqBy_26 l k a maxNonnegative existsDenCast hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (hMDistinct_2 l hla)
  have coneInProof_47 : ∀ σ : Perm (Fin 4), w (u (σ 0)) = maxCoordinateValuation w u → w (prodMemF D δ q (u ∘ σ)) < Ω ^ 2 := by
    intro σ hσ
    have h1 := prodLtPow D u hu w δ q finrankLog_3 hZImpl hJImpl σ hσ
    rw [map_mul, map_pow, map_pow, hprodImpl] at h1
    have h3 : w (prodMemF D δ q (u ∘ σ)) ^ 7 * (w (u a) * maxCoordinateValuation w u ^ 3) ^ 2 <
        (Ω ^ 2) ^ 7 * (w (u a) * maxCoordinateValuation w u ^ 3) ^ 2 := by
      calc _ = (w (u a) * maxCoordinateValuation w u ^ 3) ^ 2 * w (prodMemF D δ q (u ∘ σ)) ^ 7 := mul_comm _ _
        _ < maxWronskianRatio D w u ^ 2 * maxCoordinateValuation w u ^ 8 := h1
        _ = (maxWronskianRatio D w u * maxCoordinateValuation w u ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a) * Ω ^ 7 * maxCoordinateValuation w u ^ 3) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            calc maxWronskianRatio D w u * maxCoordinateValuation w u ^ 4 = maxWronskianRatio D w u * maxCoordinateValuation w u * maxCoordinateValuation w u ^ 3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a) * Ω ^ 7 * maxCoordinateValuation w u ^ 3 := mul_le_mul' hE le_rfl
        _ = (Ω ^ 2) ^ 7 * (w (u a) * maxCoordinateValuation w u ^ 3) ^ 2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := xEqY_73 k l a maxNonnegative existsDenCast hka hkj hla hlj (Ne.symm hjs)
  have hi2Impl := xEqY_73 l k a maxNonnegative existsDenCast.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi2Impl) with hσ2
  have e0 : (u ∘ σ1) 0 = u k := rfl
  have e1 : (u ∘ σ1) 1 = u l := rfl
  have e2 : (u ∘ σ1) 2 = u a := rfl
  have e3Impl : (u ∘ σ1) 3 = u maxNonnegative := rfl
  have hSwapIdentity_4 : (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (equivSumComp_7 D u hu σ1) w δ q h2 hA hF
    (by rw [unfoldLeAntisymmEq_31, e3Impl]; exact hfull maxNonnegative hjs)).2
  rw [hSwapIdentity_4] at hK
  refine gamUnfold D w δ q (u ∘ σ1) (maxCoordinateValuation w u) Ω h2 hN hValuePos_45
    (by rw [e0]; exact hfull k hka) (by rw [e1]; exact hfull l hla) (by rw [e3Impl]; exact hfull maxNonnegative hjs)
    (by rw [e2, e3Impl]) (by rw [e0, e1]; exact hSubringIdentityEqBy_4 k l hka hla) (by rw [e1, e3Impl]; exact hSubringIdentityEqBy_26 _ _)
    (by rw [e0, e3Impl]; exact hSubringIdentityEqBy_26 _ _) (by rw [e1, e2, e3Impl]; exact hjl)
    (by rw [e0, e2, e3Impl]; exact hjk) (coneInProof_47 σ1 (hfull k hka)) ?_ hK
  rw [hSwapIdentity_4]
  exact coneInProof_47 σ2 (hfull l hla)

theorem existsLeSupMemUniv (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (hw : ∀ g, primrecSucc (w g) = 0)
    (finrankLog_3 : SubmoduleCondition D w δ q u) (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (hO : ¬ ArithmeticLevelSevenCondition w u)
    (hJImpl : ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (finsuppSingle_53 : ¬ ∀ k, w (u k) = maxCoordinateValuation w u) :
    ∃ η, DepTauCardDepData D w u η := by
  have hle : ∀ k, w (u k) ≤ maxCoordinateValuation w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < maxCoordinateValuation w u := by
    by_contra h
    push Not at h
    exact finsuppSingle_53 fun k => le_antisymm (hle k) (h k)
  have hfull : ∀ k, k ≠ a → w (u k) = maxCoordinateValuation w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => hNposLtOfLeOfLt D u hu w hZImpl hk hk' ha)
  have hp := ltOfLeOfLtZeroLeLt_6 hL D u hu w δ q h2 hA hF finrankLog_3 hZImpl hJImpl a hfull ha
  obtain ⟨η, hη⟩ := subringIdentityIdentity_92 D u hu w h2 a hfull ha hp
  refine ⟨η, fun k hk => addIdentity_1191 w u hu.eq a hfull ha k hk, hη, ?_⟩
  intro k l existsDenCast hKlEqLog
  have hka : k = a ∨ l = a := by
    rcases hKlEqLog with h | h
    · exact Or.inl (by_contra fun h' => h.ne (hfull k h'))
    · exact Or.inr (by_contra fun h' => h.ne (hfull l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm existsDenCast)
  · rw [subringIdentityDerivationEq D w u hu.ne]
    exact hp k existsDenCast

theorem mulZeroZeroMulLe_2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem mulBoundInProof_319 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos : 0 < w (g * h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'

theorem symbolLeMul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (hmxImpl : w (subringIdentity D x) ≤ m) (subringIdentity_57 : w (subringIdentity D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1 * x) / (-1 * x) - δ x / x) * subringIdentity D y -
        (δ (-1 * y) / (-1 * y) - δ y / y) * subringIdentity D x := by
    simp only [symbol, subringIdentity, neg_one_mul, map_neg]
    field_simp
    ring
  have hl : ∀ z : F, z ≠ 0 → w (δ (-1 * z) / (-1 * z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := mulBoundInProof_319 hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2 : w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (mulZeroZeroMulLe_2 hA).2
    have e2 : δ (-1 * z) / (-1 * z) - δ z / z =
        (δ (-1 * z) / (-1 * z) - δ (-1) / (-1) - δ z / z) + δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) subringIdentity_57
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) hmxImpl

theorem symbolLeMul_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (hmxImpl : w (subringIdentity D x) ≤ m) (subringIdentity_65 : w (subringIdentity D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x)) * subringIdentity D x +
        (δ (1 / x) / (1 / x) + δ x / x) * subringIdentity D (y / x)) := by
    simp only [symbol, subringIdentity, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha : w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := mulBoundInProof_319 hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1 : δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb : w (δ (1 / x) / (1 / x) + δ x / x) ≤ w 2 := by
    have h1 := mulBoundInProof_319 hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2 : w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (mulZeroZeroMulLe_2 hA).1
    have e1 : δ (1 / x) / (1 / x) + δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha hmxImpl
  · rw [map_mul]
    exact mul_le_mul' hb subringIdentity_65

theorem subLeM_2 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0) {a b : F}
    {m : Γ} (h : w (a - b) ≤ w 2 * m) : w (a / 2 - b / 2) ≤ m := by
  have hpos : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h

theorem dirNe {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs : ∀ a b c, P a b c → P b a c)
    (hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0 : P 1 2 3) (h1 : P 0 2 3) (h2 : P 1 0 3) (h3 : P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have powEqDet : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have k1Impl := hc a b c hab hbc hac h
    have k2Impl := hc b c a hbc hac.symm hab.symm k1Impl
    exact ⟨hs a b c h, k1Impl, k2Impl, hs c a b k2Impl, hs b c a k1Impl⟩
  obtain ⟨a0, b0Impl, c0, d0, e0⟩ := powEqDet 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, b1Impl, c1, d1, e1⟩ := powEqDet 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, b2Impl, c2, d2, e2⟩ := powEqDet 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, b3Impl, c3Impl, d3, e3Impl⟩ := powEqDet 1 2 0 (by decide) (by decide) (by decide) h3
  clear powEqDet hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption

theorem hfullCharZero (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (finrankLog_3 : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u)
    (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (η : F) (hS : DepTauCardDepData D S.finsuppStrictBound u η)
    (hJImpl : ∀ k, matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ swap 0 k) ≤ maxWronskianRatio D S.finsuppStrictBound u) : MatrixDerivationCondition D S q u η := by
  intro hfull σ d
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨N, hNdImpl⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound u = N := ⟨_, rfl⟩
  have hf : ∀ k, S.finsuppStrictBound (u k) = N := fun k => (hfull k).trans hNdImpl
  have hN : N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, hmdImpl⟩ : ∃ m, S.finsuppStrictBound η * N = m := ⟨_, rfl⟩
  have e4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1 : S.finsuppStrictBound (u 0 + u 1) = N := (hS.1 1 (by decide)).trans hNdImpl
  have s2 : S.finsuppStrictBound (u 0 + u 2) = N := (hS.1 2 (by decide)).trans hNdImpl
  have s3Impl : S.finsuppStrictBound (u 0 + u 3) = N := (hS.1 3 (by decide)).trans hNdImpl
  have hsum : ∀ a c : Fin 4, a ≠ c → S.finsuppStrictBound (u a + u c) = N := by
    have mulOneMonomialIdentityGt : S.finsuppStrictBound (u 1 + u 0) = N := by rw [add_comm]; exact s1
    have hAddEqAddComm_3 : S.finsuppStrictBound (u 2 + u 0) = N := by rw [add_comm]; exact s2
    have hAddEqAddComm_4 : S.finsuppStrictBound (u 3 + u 0) = N := by rw [add_comm]; exact s3Impl
    have hAddEqValuation_2 : S.finsuppStrictBound (u 1 + u 2) = N := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination e4, Valuation.map_neg]; exact s3Impl
    have hAddEqValuation_5 : S.finsuppStrictBound (u 1 + u 3) = N := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination e4, Valuation.map_neg]; exact s2
    have hAddEqValuation_4 : S.finsuppStrictBound (u 2 + u 3) = N := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination e4, Valuation.map_neg]; exact s1
    have hAddEqAddComm_6 : S.finsuppStrictBound (u 2 + u 1) = N := by rw [add_comm]; exact hAddEqValuation_2
    have hAddEqAddComm_2 : S.finsuppStrictBound (u 3 + u 1) = N := by rw [add_comm]; exact hAddEqValuation_5
    have f32 : S.finsuppStrictBound (u 3 + u 2) = N := by rw [add_comm]; exact hAddEqValuation_4
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom : ∀ a c : Fin 4, a ≠ c → S.finsuppStrictBound (subringIdentity D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (hfull a) (hfull c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, hmdImpl]
  have hm : m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (hfull 0) (hfull 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), hmdImpl] at h'
  have hnA : ∀ f : Fin 4 → Fin 4, maxCoordinateValuation S.finsuppStrictBound (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have hprodImpl : ∀ f : Fin 4 → Fin 4, S.finsuppStrictBound (∏ i, (u ∘ f) i) = N ^ 4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp : ∀ f : Fin 4 → Fin 4, Function.Injective f → ∀ i j : Fin 4, i ≠ j →
      pp D S.finsuppStrictBound (u ∘ f) i j = m ^ 7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have hDir : ∀ f : Fin 4 → Fin 4, ∀ i, pp D S.finsuppStrictBound (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, subringIdentity, div_self (hu.ne (f i))]
  have hep : ∀ f : Fin 4 → Fin 4, Function.Injective f → maxWronskianRatio D S.finsuppStrictBound (u ∘ f) = m ^ 7 := by
    intro f hfi
    unfold maxWronskianRatio
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc : c.1 = c.2
      · rw [hc, hDir]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound u = m ^ 7 := hep id Function.injective_id
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u = m ^ 98 := by
    unfold dEqAdd
    rw [dif_neg hZImpl, max_eq_left (Finset.sup_le fun k _ => hJImpl k), hValueNeZero_27, ← pow_mul]
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ¬ pairedWronskianRatio D S.finsuppStrictBound (u ∘ f) < maxWronskianRatio D S.finsuppStrictBound (u ∘ f) := by
    intro f hfi
    unfold pairedWronskianRatio
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk : ∀ k : Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := hJImpl k
    unfold matrixIdentityEqToP at h
    rw [hValueNeZero_27, hnA, map_mul, hprodImpl, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0 : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have colIdentityMemValuationSubring : S.finsuppStrictBound (jjImpl D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have BinaryPolynomialImpl : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have subIff : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have hMulMemAdjoin : ∀ a b c : Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.finsuppStrictBound (jjImpl D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e : jjImpl D S.δ0 (u b / u c) (u a / u c) = -jjImpl D S.δ0 (u a / u c) (u b / u c) := by
      simp only [jjImpl, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have hcyImpl : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.finsuppStrictBound (jjImpl D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.finsuppStrictBound (jjImpl D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx : u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy : u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1 : u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2 : u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := subLeM_2 (w := S.finsuppStrictBound) ofMulPow_2
      (symbolLeMul_5 D S.subgroupEquivIdentity hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have e3Impl : jjImpl D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (jjImpl D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          jjImpl D S.δ0 (u a / u c) (u b / u c)) + jjImpl D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [e3Impl]
    exact Valuation.map_add_le _ hd h
  have hP := dirNe
    (P := fun a b c => S.finsuppStrictBound (jjImpl D S.δ0 (u a / u c) (u b / u c)) ≤ m) hMulMemAdjoin hcyImpl P0 colIdentityMemValuationSubring BinaryPolynomialImpl subIff
  have hvImpl : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have hlowImpl : S.finsuppStrictBound (prodMemF D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    have hN' : ∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) (prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := finrankLog_3 σ _ hIs
    rw [hCardLeR] at h
    unfold isUnitIffEval at h
    have e : (∏ i, (u ∘ σ) i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
        prodMemF D S.δ0 q0 (u ∘ σ) ^ 7 * ((∏ i, (u ∘ σ) i) ^ 2 / (u ∘ σ) 0 ^ 8) := by
      field_simp [hvImpl 0]
    have e8 : (N ^ 4) ^ 2 / N ^ 8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, hprodImpl] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), e8, mul_one, ← pow_mul] at h
    have h' : S.finsuppStrictBound (prodMemF D S.δ0 q0 (u ∘ σ)) ^ 49 < (m ^ 2) ^ 49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hvImpl 1) (hvImpl 3)
  have hy : (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hvImpl 2) (hvImpl 3)
  have subringIdentity_59 : S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have hPrimrecSuccEqZero_6 : S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have hSubringIdentityIdentity_15 : ∀ z : F, subringIdentity D (-z) = subringIdentity D z := fun z => by simp [subringIdentity, neg_div_neg_eq]
  have hAlgebraMapIdentity_12 : S.finsuppStrictBound (jjImpl D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := subLeM_2 (w := S.finsuppStrictBound) ofMulPow_2 (symbolLeMul D S.subgroupEquivIdentity hx hy subringIdentity_59.le hPrimrecSuccEqZero_6.le)
    have hb : S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e : jjImpl D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (jjImpl D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have heightLeFinrank : size D S.finsuppStrictBound S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [hSubringIdentityIdentity_15, hSubringIdentityIdentity_15]
    exact max_le hAlgebraMapIdentity_12 (max_le subringIdentity_59.le hPrimrecSuccEqZero_6.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff : S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (u ∘ σ) - prodMemF D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    unfold prodMemF
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ^ 2
        ≤ S.finsuppStrictBound 2 * m ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' heightLeFinrank 2)
      _ < m ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) hsmImpl
  rw [map_mul, hf 0, hmdImpl]
  have e : prodMemF D (S.δ d) (q d) (u ∘ σ) =
      (prodMemF D (S.δ d) (q d) (u ∘ σ) - prodMemF D S.δ0 q0 (u ∘ σ)) + prodMemF D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff hlowImpl

theorem galIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ : F → F) (η : F) (hS : DepTauCardDepData D w u η)
    (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (hJImpl : ∀ k, matrixIdentityEqToP D w δ (u ∘ swap 0 k) ≤ maxWronskianRatio D w u) (m : Fin 4)
    (hm : m ≠ 0) : w (galInProof_2 u η m) = dEqAdd D w δ u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have pairInProof_27 : ∀ k l : Fin 4, k ≠ l → w (u k + u l) = maxCoordinateValuation w u := by
    have h1 : w (u 0 + u 1) = maxCoordinateValuation w u := hS.1 1 (by decide)
    have h2 : w (u 0 + u 2) = maxCoordinateValuation w u := hS.1 2 (by decide)
    have h3 : w (u 0 + u 3) = maxCoordinateValuation w u := hS.1 3 (by decide)
    have h12 : w (u 1 + u 2) = maxCoordinateValuation w u := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13 : w (u 1 + u 3) = maxCoordinateValuation w u := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23 : w (u 2 + u 3) = maxCoordinateValuation w u := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l existsDenCast
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl existsDenCast
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom : ∀ k l : Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
      w (subringIdentity D (u k / u l)) = w η * maxCoordinateValuation w u := by
    intro k l existsDenCast hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l existsDenCast hk hl), Valuation.map_mul, pairInProof_27 k l existsDenCast]
  have hDir_8 : ∀ k l : Fin 4, k ≠ l → w (u k) = maxCoordinateValuation w u → w (u l) = maxCoordinateValuation w u →
      pp D w u k l = (w η * maxCoordinateValuation w u) ^ 7 := by
    intro k l existsDenCast hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l existsDenCast hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have hDir_5 : ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, subringIdentity, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : maxCoordinateValuation w u = w (u i) := hi
  have hJDistinct_3 : ∃ j, j ≠ i ∧ w (u j) = maxCoordinateValuation w u := by
    by_contra hNeInProof
    push Not at hNeInProof
    have hlt : ∀ j ∈ Finset.univ.erase i, w (u j) < maxCoordinateValuation w u := fun j hj =>
      lt_of_le_of_ne (hle j) (hNeInProof j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he : u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < maxCoordinateValuation w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX : maxWronskianRatio D w u = (w η * maxCoordinateValuation w u) ^ 7 := by
    obtain ⟨j, hji, hj⟩ := hJDistinct_3
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : maxWronskianRatio D w u = pp D w u c.1 c.2 := hc
      by_cases h12 : c.1 = c.2
      · rw [hc', h12, hDir_5]
        exact zero_le
      by_cases hf : w (u c.1) = maxCoordinateValuation w u ∧ w (u c.2) = maxCoordinateValuation w u
      · rw [hc', hDir_8 _ _ h12 hf.1 hf.2]
      · have hsmImpl : w (u c.1) < maxCoordinateValuation w u ∨ w (u c.2) < maxCoordinateValuation w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 hsmImpl).ne'
    · rw [← hDir_8 j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR : dEqAdd D w δ u = maxWronskianRatio D w u ^ 14 := by
    unfold dEqAdd
    rw [dif_neg hZImpl, max_eq_left (Finset.sup_le fun k _ => hJImpl k)]
  rw [hR, hX]
  simp only [galInProof_2, Valuation.map_mul, Valuation.map_pow, pairInProof_27 0 1 (by decide),
    pairInProof_27 0 2 (by decide), pairInProof_27 0 3 (by decide), pairInProof_27 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]

theorem univIdentity_81 {k l m m' : Fin 4} (existsDenCast : k ≠ l) (injRingHom : k ≠ m) (hkm' : k ≠ m')
    (hlm : l ≠ m) (hLDistinct : l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ : Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [existsDenCast, injRingHom, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, hLDistinct]), Finset.card_pair hmm']
  rfl

theorem kDistinct_2 (k l : Fin 4) (h : k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide

theorem yNeAdd {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k l : Fin 4) (h : k ≠ l) :
    ∃ y : Fin 4, y ≠ 0 ∧ w (u k + u l) = w (u 0 + u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e : ∀ a b c d : F, a + b = -(c + d) → w (a + b) = w (c + d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)

theorem kNeMax {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (hNeInProof : ∀ i, u i ≠ 0) :
    ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
      (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 *
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) * maxCoordinateValuation w u ^ 2 ≤
        w (u k) * w (u l) * w (u k + u l) ^ 7 := by
  set A := maxCoordinateValuation w u with hA
  set S := max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with hS
  have hxA : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA : ∀ y, w (u 0 + u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA : S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1 : w (u 0 + u 1) ≤ S := le_max_left _ _
  have hs2Impl : w (u 0 + u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hEquivIdentity : w (u 0 + u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hA0Impl : A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNeInProof 0))) (hxA 0))
  have hprodImpl : ∀ y : Fin 4, y ≠ 0 →
      w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ w (u 0 + u y) * (A * A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0 + u 1) * (w (u 0 + u 2) * w (u 0 + u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0 + u 2) * (w (u 0 + u 1) * w (u 0 + u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0 + u 3) * (w (u 0 + u 1) * w (u 0 + u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1 : ∀ k l y : Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0 + u y) ≤ w (u l) →
      w (u k + u l) = A → ∃ k l : Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l y existsDenCast hk hy uniformPoints_2 ht
    refine ⟨k, l, existsDenCast, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, uniformPoints_2⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0 + u y) * (A * A)) ^ 2 * A * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hprodImpl y hy) 2) hSA) le_rfl
      _ = w (u 0 + u y) * w (u 0 + u y) * A ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l) * A * A ^ 7 := mul_le_mul' (mul_le_mul' uniformPoints_2 (hsA y)) le_rfl
      _ = A * w (u l) * A ^ 7 := by rw [mul_comm (w (u l)) A]
  have C2Impl : ∀ k l : Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k + u l) = S →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l existsDenCast hk hl ht
    refine ⟨k, l, existsDenCast, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP : w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ S * S * S :=
      mul_le_mul' (mul_le_mul' hs1 hs2Impl) hEquivIdentity
    calc _ ≤ (S * S * S) ^ 2 * S * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A * A * S ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two : ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt : ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w hA0Impl hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have existsDenCast : k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := kDistinct_2 k l existsDenCast
  have hU := univIdentity_81 existsDenCast h1 h2 h3 h4 h5
  have hAddIdentity_242 : u k + u l + u m + u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [existsDenCast, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht : w (u k + u l) = A
  · exact C1 k l 1 existsDenCast hk' (by decide) (hl ▸ hsA 1) ht
  have htlImpl : w (u k + u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm : w (u m + u m') = w (u k + u l) := by
    rw [show u m + u m' = -(u k + u l) by linear_combination hAddIdentity_242, Valuation.map_neg]
  obtain ⟨y, hy, hysImpl⟩ := yNeAdd w u hsum k l existsDenCast
  have R : ∀ a b : Fin 4, k ≠ a → l ≠ a → u k + u l + u a + u b = 0 →
      (Finset.univ : Finset (Fin 4)) = {k, l, a, b} → w (u k + u l) ≤ w (u a) →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro a b hka hla hab hValuationIdentity_41 addBoundCls
    by_cases hxa : w (u a) = A
    · have hb : w (u b) = A := by
        rw [show u b = -((u k + u l) + u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact htlImpl), hxa]
      have hallImpl : ∀ i, w (u i) = A := by
        intro i
        have hi : i ∈ ({k, l, a, b} : Finset (Fin 4)) := hValuationIdentity_41 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax : ∃ y : Fin 4, y ≠ 0 ∧ w (u 0 + u y) = S := by
        rcases max_choice (w (u 0 + u 2)) (w (u 0 + u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', hSubMembership⟩ := hmax
      exact C2Impl 0 y' hy'.symm (hallImpl 0) (hallImpl y') hSubMembership
    · have hApproxIdentity : w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have hAddIdentity_244 : w (u k + u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact hApproxIdentity), hk']
      exact C1 k a y hka hk' hy (hysImpl ▸ addBoundCls) hAddIdentity_244
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 hAddIdentity_242 hU h
  · exact R m' m h2 h4 (by linear_combination hAddIdentity_242) (by rw [hU, Finset.pair_comm]) h

theorem powBoundInProof_1077 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (η : F) (hS : DepTauCardDepData D S.finsuppStrictBound u η)
    (d : S.Dir) : V (S.w d) u η ≤ maxWronskianRatio D (S.w d) u ^ 14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hfull : ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0 + u y) ≤ S.w d (u i)) →
      S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (normLtOne_7 S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, existsDenCast, hk, hl, hP⟩ := kNeMax (S.w d) u hu.eq hu.ne
  have hom : S.w d (subringIdentity D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (normLtOne_7 S d (hS2 k l existsDenCast (hfull k hk) (hfull l hl)))
  have hpp : pp D (S.w d) u k l ≤ maxWronskianRatio D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have hA0Impl : (0 : Γ) < maxCoordinateValuation (S.w d) u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV : V (S.w d) u η = (S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) *
      S.w d (u 0 + u 3)) ^ 2 * max (S.w d (u 0 + u 1))
        (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))))) ^ 14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ hA0Impl]
  calc _ = S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) * S.w d (u 0 + u 3)) ^ 2 *
        max (S.w d (u 0 + u 1)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) *
          maxCoordinateValuation (S.w d) u ^ 2) := by ac_rfl
    _ ≤ S.w d η ^ 7 * (S.w d (u k) * S.w d (u l) * S.w d (u k + u l) ^ 7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl

theorem qLeP {p q r : Γ} (h : q ≤ max r p) (hr : r < q) : q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h

theorem maxBound_120 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    w g ≤ max (w (g + h)) (w h) := by
  have := w.map_sub (g + h) h
  rwa [add_sub_cancel_right] at this

theorem subLeMax_37 {F : Type} [Field F] (w : Valuation F Γ) (a b c : F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _

theorem powIdentity_1208 {N a e : Γ} (hN : N ≠ 0) (ha : a ≠ 0) (he : e ≠ 0) :
    N * a * (e * N) ^ 7 / N ^ 2 = e ^ 7 * N ^ 6 * a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem powIdentity_591 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    e ^ 98 * (x * N * N) ^ 28 * N ^ 14 = (e ^ 14 * x ^ 4 * N ^ 10) ^ 7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem powIdentity_970 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    (x / N) ^ 7 * (e ^ 7 * N ^ 6 * x) ^ 2 / (x / N) ^ 5 = e ^ 14 * x ^ 4 * N ^ 10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem powIdentity_522 {N z e : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) :
    N * (e * z) ^ 7 = e ^ 7 * z * (N * z ^ 6) ∧ z * (e * N) ^ 7 = e ^ 7 * z * (N * N ^ 6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel

theorem powBoundInProof_1112 {e N v v' : Γ} (hN : N ≠ 0) (h : v ≤ v') :
    (e * v) ^ 7 / N ^ 2 ≤ (e * v') ^ 7 / N ^ 2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl

theorem powBoundInProof_1722 {e N z p : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) (integerInProof_16 : z ≤ N)
    (hPowEqPolynomial_2 : z ≤ p) : N * N * ((e * z) ^ 7 / N ^ 2) ≤ N * p * ((e * N) ^ 7 / N ^ 2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1 : N * (e * z) ^ 7 ≤ z * (e * N) ^ 7 := by
    rw [(powIdentity_522 hN hz he).1, (powIdentity_522 hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' integerInProof_16 6) N) _
  calc N * ((e * z) ^ 7 / N ^ 2) = N * (e * z) ^ 7 / N ^ 2 := (mul_div_assoc _ _ _).symm
    _ ≤ z * (e * N) ^ 7 / N ^ 2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z * ((e * N) ^ 7 / N ^ 2) := mul_div_assoc _ _ _
    _ ≤ p * ((e * N) ^ 7 / N ^ 2) := mul_le_mul_left hPowEqPolynomial_2 _

theorem notLeAntisymm {a b c d x y z N : Γ} (ha : a ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1 : a ≤ max x b) (hBLeMax : b ≤ max x a) (hCLeMax : c ≤ max y a)
    (t3Impl : a ≤ max z d) (hDLeMax : d ≤ max z a) (argumentInProof_6 : b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA : a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := qLeP hBLeMax (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := qLeP hCLeMax (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := qLeP hDLeMax (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := qLeP t1 hx
  have hD := qLeP t3Impl hz
  rcases argumentInProof_6 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)

theorem powLeMax_39 {a b c d z N e : Γ} (hN : N ≠ 0) (he : e ≠ 0) (hz0Impl : z ≠ 0)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N) (hz : z < N)
    (t1 : a ≤ max z d) (t2 : d ≤ max z a) (t3Impl : b ≤ max z c) (univPiFinset : c ≤ max z b)
    (ltOfLeOfNeSubAddCancel : z ≤ max b c) (powBoundInProof_10 : z ≤ max a d) :
    a * c * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * d * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    a * d * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * c * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) := by
  have hC := powBoundInProof_1112 (e := e) hN hz.le
  have key : (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := qLeP t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := qLeP t3Impl (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := qLeP univPiFinset (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := qLeP t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp ltOfLeOfNeSubAddCancel with h | h
      · exact (powBoundInProof_1722 hN hz0Impl he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (powBoundInProof_1722 hN hz0Impl he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b * c * ((e * z) ^ 7 / N ^ 2) ≤ b * N * ((e * N) ^ 7 / N ^ 2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N * b * ((e * N) ^ 7 / N ^ 2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp powBoundInProof_10 with h | h
      · refine (powBoundInProof_1722 hN hz0Impl he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (powBoundInProof_1722 hN hz0Impl he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)

theorem notLtNotLeLe {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.finsuppStrictBound a ≤ S.finsuppStrictBound b :=
  not_lt.mp fun h' => not_le.mpr (normLtOne_7 S d h') h

theorem mulStrictBound_25 {a b N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0)
    (h : a < N ∨ b < N) : a * b < N * N := by
  have hp : 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)

theorem addLeM_8 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (C : Γ → Γ) (M : Γ)
    (h01Impl : w (u 0) * w (u 1) * C (w (u 0 + u 1)) ≤ M)
    (h23 : w (u 2) * w (u 3) * C (w (u 0 + u 1)) ≤ M)
    (hAddSubgroupBound : w (u 0) * w (u 2) * C (w (u 0 + u 2)) ≤ M)
    (h13 : w (u 1) * w (u 3) * C (w (u 0 + u 2)) ≤ M)
    (hAddNeZero_2 : w (u 0) * w (u 3) * C (w (u 0 + u 3)) ≤ M)
    (h12 : w (u 1) * w (u 2) * C (w (u 0 + u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k) * w (u l) * C (w (u k + u l)) ≤ M := by
  have epsInProof_12 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have hAddEqValuation : w (u 1 + u 3) = w (u 0 + u 2) := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg]
  have e12Impl : w (u 1 + u 2) = w (u 0 + u 3) := by
    rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l existsDenCast
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at existsDenCast ⊢)
  all_goals first
    | exact absurd rfl existsDenCast
    | exact h01Impl
    | exact hAddSubgroupBound
    | exact hAddNeZero_2
    | (rw [e12Impl]; exact h12)
    | (rw [hAddEqValuation]; exact h13)
    | (rw [epsInProof_12]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h01Impl)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hAddSubgroupBound)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hAddNeZero_2)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), e12Impl]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), hAddEqValuation]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), epsInProof_12]; exact h23)

theorem maxNonnegativeBound_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (η : F) (hS : DepTauCardDepData D S.finsuppStrictBound u η)
    (d : S.Dir) (hn : pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hN : ¬ CondSuccCondition D (S.w d) u) :
    V (S.w d) u η ≤ maxNonnegative_2 D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, frameInProof_2⟩ := hS
  by_cases hη : η = 0
  · have h0 : V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hNeInProof := hu.ne
  have hle0 : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hle : ∀ i, S.w d (u i) ≤ maxCoordinateValuation (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (u i))
  obtain ⟨j0Impl, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u i0) at hi0Impl
  change maxCoordinateValuation (S.w d) u = S.w d (u j0Impl) at hj0
  have hex : S.w d (u 0) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 1) = maxCoordinateValuation (S.w d) u ∨
      S.w d (u 2) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 3) = maxCoordinateValuation (S.w d) u := by
    fin_cases j0Impl
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0 : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai : ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (hNeInProof i)
  have hFractionalIdealDistinct : maxCoordinateValuation (S.w d) u ≠ 0 := hj0 ▸ hai j0Impl
  have hValuationDistinct_38 : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := hi0Impl ▸ (Valuation.ne_zero_iff _).mpr (hNeInProof i0)
  have hNpos : 0 < maxCoordinateValuation (S.w d) u ^ 2 := pow_pos (pos_iff_ne_zero.mpr hFractionalIdealDistinct) 2
  have hPowEqPowPos_11 : 0 < maxCoordinateValuation S.finsuppStrictBound u ^ 2 := pow_pos (pos_iff_ne_zero.mpr hValuationDistinct_38) 2
  have he : S.w d η ≠ 0 := hw0 _ hη
  have hX : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have hSubNeSubNeZero_3 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hSubNeSubNeZero_4 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hsum
  have hUnionIdentity_3 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hsum
  have epsInProof_12 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [hSubNeSubNeZero_3, Valuation.map_neg]
  have hAddEqValuation : S.w d (u 1 + u 3) = S.w d (u 0 + u 2) := by rw [hSubNeSubNeZero_4, Valuation.map_neg]
  have e12Impl : S.w d (u 1 + u 2) = S.w d (u 0 + u 3) := by rw [hUnionIdentity_3, Valuation.map_neg]
  have aIdentity_3 : S.finsuppStrictBound (u 0 + u 1) = maxCoordinateValuation S.finsuppStrictBound u := hS1 1 (by decide)
  have hByIdentity_129 : S.finsuppStrictBound (u 0 + u 2) = maxCoordinateValuation S.finsuppStrictBound u := hS1 2 (by decide)
  have hLeMaxOfLeRightIdentity : S.finsuppStrictBound (u 0 + u 3) = maxCoordinateValuation S.finsuppStrictBound u := hS1 3 (by decide)
  have hAddEqValuation_4 : S.finsuppStrictBound (u 2 + u 3) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hSubNeSubNeZero_3, Valuation.map_neg, aIdentity_3]
  have hAddEqValuation_5 : S.finsuppStrictBound (u 1 + u 3) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hSubNeSubNeZero_4, Valuation.map_neg, hByIdentity_129]
  have hAddEqValuation_2 : S.finsuppStrictBound (u 1 + u 2) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hUnionIdentity_3, Valuation.map_neg, hLeMaxOfLeRightIdentity]
  have hDir_9 : ∀ (g : F) k, S.finsuppStrictBound g = maxCoordinateValuation S.finsuppStrictBound u → S.w d g ≤ S.w d (u k) →
      S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := fun g k hg h =>
    le_antisymm (hle0 k) (hg ▸ notLtNotLeLe S d h)
  have hDir_32 : ∀ k, S.w d (u k) = maxCoordinateValuation (S.w d) u → S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := fun k h =>
    hDir_9 (u i0) k hi0Impl.symm (h ▸ hle i0)
  have nonnegativeLeMax : ∀ (g : F) k, S.finsuppStrictBound (g + u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound g < maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro g k hs hg
    have := S.finsuppStrictBound.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (hle0 k) (qLeP this hg)
  have hpp : ∀ k l, k ≠ l → S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u →
      pp D (S.w d) u k l = S.w d (u k) * S.w d (u l) *
        ((S.w d η * S.w d (u k + u l)) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2) := by
    intro k l existsDenCast hk hl
    have h := normLtOne_7 S d (hS2 k l existsDenCast hk hl)
    have hom : S.w d (subringIdentity D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have hDir_13 : ∀ k l, pp D (S.w d) u k l ≤ maxWronskianRatio D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨k1Impl, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change maxWronskianRatio D (S.w d) u = pp D (S.w d) u k1Impl l1 at hep
  have hAddEqCeilLtAddOne_5 : k1Impl ≠ l1 := by
    rintro rfl
    have h0 : pp D (S.w d) u k1Impl k1Impl = 0 := by
      simp [pp, subringIdentity, div_self (hNeInProof k1Impl)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have hDir_27 : S.finsuppStrictBound (u k1Impl) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u l1) = maxCoordinateValuation S.finsuppStrictBound u := by
    by_contra hc
    have hlt : S.finsuppStrictBound (u k1Impl) < maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u l1) < maxCoordinateValuation S.finsuppStrictBound u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (hle0 k1Impl) h)
      · exact Or.inr (lt_of_le_of_ne (hle0 l1) h)
    have h3 := frameInProof_2 k1Impl l1 hAddEqCeilLtAddOne_5 hlt
    obtain ⟨⟨k2Impl, l2Impl⟩, -, hValueNeZero_27⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
    change maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u k2Impl l2Impl at hValueNeZero_27
    rw [hValueNeZero_27] at h3
    simp only [pp] at h3
    have h4 := normLtOne_7 S d ((div_lt_div_iff_of_pos_right hPowEqPowPos_11).mp h3)
    have h5 : pp D (S.w d) u k1Impl l1 < pp D (S.w d) u k2Impl l2Impl := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right hNpos).mpr h4
    exact absurd (hep ▸ hDir_13 k2Impl l2Impl) (not_le.mpr h5)
  have hNN : max (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) *
      ((S.w d η * S.w d (u 0 + u 1)) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2) ≤ pairedWronskianRatio D (S.w d) u := by
    unfold pairedWronskianRatio
    by_cases hA : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u
    · by_cases hB : S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, epsInProof_12]
        rcases le_total (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt : S.finsuppStrictBound (u 2 * u 3) < S.finsuppStrictBound (u 0 * u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine mulStrictBound_25 (hle0 2) (hle0 3) hValuationDistinct_38 ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (hle0 2) h)
          · exact Or.inr (lt_of_le_of_ne (hle0 3) h)
        have h := normLtOne_7 S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB : S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (hle0 0) h
          exact ⟨nonnegativeLeMax _ 2 hByIdentity_129 h', nonnegativeLeMax _ 3 hLeMaxOfLeRightIdentity h'⟩
        · have h' := lt_of_le_of_ne (hle0 1) h
          exact ⟨nonnegativeLeMax _ 2 hAddEqValuation_2 h', nonnegativeLeMax _ 3 hAddEqValuation_5 h'⟩
      have hlt : S.finsuppStrictBound (u 0 * u 1) < S.finsuppStrictBound (u 2 * u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine mulStrictBound_25 (hle0 0) (hle0 1) hValuationDistinct_38 ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (hle0 0) h)
        · exact Or.inr (lt_of_le_of_ne (hle0 1) h)
      have h := normLtOne_7 S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, epsInProof_12]
      exact le_max_right _ _
  have hcontra : ∀ M, (∀ k l, k ≠ l → S.w d (u k) * S.w d (u l) *
      ((S.w d η * S.w d (u k + u l)) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2) ≤ M) →
      M ≤ pairedWronskianRatio D (S.w d) u → False := by
    intro M hM hMaxEqMaxLe
    have := hM k1Impl l1 hAddEqCeilLtAddOne_5
    rw [← hpp k1Impl l1 hAddEqCeilLtAddOne_5 hDir_27.1 hDir_27.2, ← hep] at this
    exact absurd (this.trans hMaxEqMaxLe) (not_le.mpr hn)
  have tr : ∀ k l, S.w d (u k) ≤ max (S.w d (u k + u l)) (S.w d (u l)) := fun k l =>
    maxBound_120 _ _ _
  have hPowEqBy_30 := tr 0 1
  have t10 : S.w d (u 1) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have hMaxLeIdentity_2 := tr 0 2
  have hTBound_5 : S.w d (u 2) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have hSumIdentity_21 := tr 0 3
  have hMaxEqBy_27 : S.w d (u 3) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have hMaxEqBy_13 : S.w d (u 2) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [epsInProof_12] at this
  have hMaxEqBy_15 : S.w d (u 3) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), epsInProof_12] at this
  have hMaxEqBy_5 : S.w d (u 1) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [hAddEqValuation] at this
  have hMaxEqBy_17 : S.w d (u 3) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), hAddEqValuation] at this
  have hMaxEqBy_8 : S.w d (u 1) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [e12Impl] at this
  have hMaxEqBy_19 : S.w d (u 2) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), e12Impl] at this
  have hGcdDvdRightIdentity_2 : S.w d (u 0 + u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← epsInProof_12]; exact (S.w d).map_add _ _
  have hMaxEqBy_12 : S.w d (u 0 + u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← hAddEqValuation]; exact (S.w d).map_add _ _
  have hMaxEqBy_30 : S.w d (u 0 + u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← e12Impl]; exact (S.w d).map_add _ _
  have matrixInProof_123 : S.w d (u 0 + u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have hMaxEqMapAdd : S.w d (u 0 + u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have hMaxEqMapAdd_2 : S.w d (u 0 + u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have hXLeMax : ∀ k, S.w d (u 0 + u k) ≤ maxCoordinateValuation (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have ht : ∀ k, k ≠ 0 → S.w d (2 * u 0) < S.w d (u 0 + u k) := by
    intro k hk
    apply normLtOne_7 S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (hNeInProof 0))) h2).trans_le (hle0 0)
  have m1 : S.w d (u 0 + u 1) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 1 = 2 * u 0 - (u 0 + u 2) - (u 0 + u 3) by linear_combination hsum]
    exact subLeMax_37 _ _ _ _
  have prodEqMul : S.w d (u 0 + u 2) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 2 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 3) by linear_combination hsum]
    exact subLeMax_37 _ _ _ _
  have maxLeMaxRightMap : S.w d (u 0 + u 3) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 2))) := by
    rw [show u 0 + u 3 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 2) by linear_combination hsum]
    exact subLeMax_37 _ _ _ _
  have argumentInProof_6 : S.w d (u 1) ≤ S.w d (u 0 + u 1) ∨ S.w d (u 3) ≤ S.w d (u 0 + u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := notLeAntisymm (hle 0) hex hPowEqBy_30 t10 hTBound_5 hSumIdentity_21 hMaxEqBy_27 argumentInProof_6
  have hAddIdentity_243 : S.w d (u 0 + u 2) < maxCoordinateValuation (S.w d) u → S.w d (u 0 + u 1) = maxCoordinateValuation (S.w d) u →
      S.w d (u 0 + u 3) = maxCoordinateValuation (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 1) = maxCoordinateValuation (S.w d) u ∨
        S.w d (u 3) = maxCoordinateValuation (S.w d) u ∨ S.w d (u 2) = maxCoordinateValuation (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have powEqDet := powLeMax_39 (e := S.w d η) hFractionalIdealDistinct he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz hMaxLeIdentity_2 hTBound_5 hMaxEqBy_5 hMaxEqBy_17 hMaxEqBy_12 hMaxEqMapAdd
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at powEqDet
    refine hcontra _ (addLeM_8 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2) _ ?_ ?_ powEqDet.2.2.1 powEqDet.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact powEqDet.1
    · simp only [h3]; exact powEqDet.2.1
    · rw [h1] at hNN; exact hNN
  have hAddIdentity_439 : S.w d (u 0 + u 3) < maxCoordinateValuation (S.w d) u → S.w d (u 0 + u 1) = maxCoordinateValuation (S.w d) u →
      S.w d (u 0 + u 2) = maxCoordinateValuation (S.w d) u → False := by
    intro hz h1 h2'
    have powEqDet := powLeMax_39 (e := S.w d η) hFractionalIdealDistinct he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz hSumIdentity_21 hMaxEqBy_27 hMaxEqBy_8 hMaxEqBy_19 hMaxEqBy_30 hMaxEqMapAdd_2
    refine hcontra _ (addLeM_8 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2) _ ?_ ?_ ?_ ?_ powEqDet.2.2.1 powEqDet.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact powEqDet.1
    · simp only [h2']; exact powEqDet.2.1
    · rw [h1] at hNN; exact hNN
  have hX2 : S.w d (u 0 + u 2) = maxCoordinateValuation (S.w d) u := by
    by_contra hRootNeValuation
    have hSmallIdentity_2 := lt_of_le_of_ne (hXLeMax 2) hRootNeValuation
    have hX1 : S.w d (u 0 + u 1) = maxCoordinateValuation (S.w d) u := by
      by_contra hZModNeNegNeZero
      have hOneNeZeroIdentity_2 := lt_of_le_of_ne (hXLeMax 1) hZModNeNegNeZero
      have hLtOfLeOfNeIdentity_4 : S.w d (u 0 + u 3) < maxCoordinateValuation (S.w d) u := by
        refine lt_of_le_of_ne (hXLeMax 3) fun h3 => ?_
        have := maxLeMaxRightMap.trans_lt (max_lt ((ht 1 (by decide)).trans hOneNeZeroIdentity_2) (max_lt hOneNeZeroIdentity_2 hSmallIdentity_2))
        exact absurd h3 this.ne
      exact hA1 ⟨hOneNeZeroIdentity_2, hSmallIdentity_2, hLtOfLeOfNeIdentity_4⟩
    have varsX : S.w d (u 0 + u 3) = maxCoordinateValuation (S.w d) u := by
      by_contra hNeZeroIffDistinct_3
      have hLtOfLeOfNeIdentity_4 := lt_of_le_of_ne (hXLeMax 3) hNeZeroIffDistinct_3
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans hSmallIdentity_2) (max_lt hSmallIdentity_2 hLtOfLeOfNeIdentity_4))
      exact absurd hX1 this.ne
    exact hAddIdentity_243 hSmallIdentity_2 hX1 varsX
  have varsX : S.w d (u 0 + u 3) = maxCoordinateValuation (S.w d) u := by
    by_contra hNeZeroIffDistinct_3
    have hLtOfLeOfNeIdentity_4 := lt_of_le_of_ne (hXLeMax 3) hNeZeroIffDistinct_3
    have hX1 : S.w d (u 0 + u 1) = maxCoordinateValuation (S.w d) u := by
      by_contra hZModNeNegNeZero
      have hOneNeZeroIdentity_2 := lt_of_le_of_ne (hXLeMax 1) hZModNeNegNeZero
      have := prodEqMul.trans_lt (max_lt ((ht 1 (by decide)).trans hOneNeZeroIdentity_2) (max_lt hOneNeZeroIdentity_2 hLtOfLeOfNeIdentity_4))
      exact absurd hX2 this.ne
    exact hAddIdentity_439 hLtOfLeOfNeIdentity_4 hX1 hX2
  have submoduleMatrix_8 : min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0 + u 1) := by
    rcases argumentInProof_6 with h | h
    · exact min_le_of_left_le (max_le (hPowEqBy_30.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (hMaxEqBy_13.trans (max_le le_rfl h)) h)
  have hDir_28 : ∀ k l, k ≠ l → S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u →
      S.w d (u k + u l) = maxCoordinateValuation (S.w d) u → S.w d (u k) = maxCoordinateValuation (S.w d) u →
      S.w d (u 0 + u 1) ≤ S.w d (u l) →
      S.w d η ^ 7 * maxCoordinateValuation (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ maxWronskianRatio D (S.w d) u := by
    intro k l existsDenCast hk hl hs hkN hExpLeMul_4
    calc S.w d η ^ 7 * maxCoordinateValuation (S.w d) u ^ 6 * S.w d (u 0 + u 1)
        ≤ S.w d η ^ 7 * maxCoordinateValuation (S.w d) u ^ 6 * S.w d (u l) := mul_le_mul_right hExpLeMul_4 _
      _ = S.w d (u k) * S.w d (u l) *
          ((S.w d η * S.w d (u k + u l)) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2) := by
        rw [hs, hkN, ← mul_div_assoc]
        exact (powIdentity_1208 hFractionalIdealDistinct (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l existsDenCast hk hl).symm
      _ ≤ maxWronskianRatio D (S.w d) u := hDir_13 k l
  have subNeZero : S.w d (u 1 + u 0) = S.w d (u 0 + u 1) := by rw [add_comm (u 1) (u 0)]
  have subNeZero_2 : S.w d (u 2 + u 0) = S.w d (u 0 + u 2) := by rw [add_comm (u 2) (u 0)]
  have hAddEqAddComm : S.w d (u 3 + u 0) = S.w d (u 0 + u 3) := by rw [add_comm (u 3) (u 0)]
  have e21 : S.w d (u 2 + u 1) = S.w d (u 0 + u 3) := by rw [add_comm (u 2) (u 1), e12Impl]
  have hPowEqZpowNeg : S.w d (u 3 + u 1) = S.w d (u 0 + u 2) := by rw [add_comm (u 3) (u 1), hAddEqValuation]
  have hC3 : S.w d η ^ 7 * maxCoordinateValuation (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ maxWronskianRatio D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp hGcdDvdRightIdentity_2 with h' | h'
      · exact hDir_28 0 2 (by decide) (hDir_32 0 h) (hDir_9 _ 2 aIdentity_3 h') hX2 h h'
      · exact hDir_28 0 3 (by decide) (hDir_32 0 h) (hDir_9 _ 3 aIdentity_3 h') varsX h h'
    · rcases le_max_iff.mp hGcdDvdRightIdentity_2 with h' | h'
      · exact hDir_28 1 2 (by decide) (hDir_32 1 h) (hDir_9 _ 2 aIdentity_3 h') (e12Impl.trans varsX) h h'
      · exact hDir_28 1 3 (by decide) (hDir_32 1 h) (hDir_9 _ 3 aIdentity_3 h') (hAddEqValuation.trans hX2) h h'
    · rcases le_max_iff.mp matrixInProof_123 with h' | h'
      · exact hDir_28 2 0 (by decide) (hDir_32 2 h) (hDir_9 _ 0 aIdentity_3 h') (subNeZero_2.trans hX2) h h'
      · exact hDir_28 2 1 (by decide) (hDir_32 2 h) (hDir_9 _ 1 aIdentity_3 h') (e21.trans varsX) h h'
    · rcases le_max_iff.mp matrixInProof_123 with h' | h'
      · exact hDir_28 3 0 (by decide) (hDir_32 3 h) (hDir_9 _ 0 aIdentity_3 h') (hAddEqAddComm.trans varsX) h h'
      · exact hDir_28 3 1 (by decide) (hDir_32 3 h) (hDir_9 _ 1 aIdentity_3 h') (hPowEqZpowNeg.trans hX2) h h'
  have hXRep_2 := hX 1 (by decide)
  have hByIdentity_585 : 0 < smallerPairValuationRatio (S.w d) u := by
    unfold smallerPairValuationRatio
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr hFractionalIdealDistinct)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have hscImpl : smallerPairValuationRatio (S.w d) u ≤ S.w d (u 0 + u 1) / maxCoordinateValuation (S.w d) u := by
    unfold smallerPairValuationRatio
    exact div_le_div₀ zero_le submoduleMatrix_8 (pos_iff_ne_zero.mpr hFractionalIdealDistinct) le_rfl
  have hV : V (S.w d) u η =
      (S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * maxCoordinateValuation (S.w d) u ^ 10) ^ 7 := by
    unfold V
    rw [hX2, varsX, max_self, max_eq_right (hXLeMax 1)]
    exact powIdentity_591 hFractionalIdealDistinct hXRep_2 he
  have hZImpl : S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * maxCoordinateValuation (S.w d) u ^ 10 ≤
      (S.w d (u 0 + u 1) / maxCoordinateValuation (S.w d) u) ^ 7 * maxWronskianRatio D (S.w d) u ^ 2 / smallerPairValuationRatio (S.w d) u ^ 5 := by
    rw [← powIdentity_970 hFractionalIdealDistinct hXRep_2 he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' hC3 2) _)
      (pow_pos hByIdentity_585 5) (pow_le_pow_left' hscImpl 5)
  unfold maxNonnegative_2
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' hZImpl 7

theorem mulStrictBound_23 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a * c < b * c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)

theorem mulStrictBound_29 {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  (mul_le_mul_right h2 a).trans_lt (mulStrictBound_23 hd h1)

theorem aLtB_18 {a b c : Γ} (h : a * c < b * c) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)

theorem aEqB_119 {a b c : Γ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h

theorem mapZeroValuationLe {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.finsuppStrictBound a ≤ S.finsuppStrictBound b := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg : logLeNatAbs (S.w d a) ≤ logLeNatAbs (S.w d b) := by
    rcases (valuationIffComap (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [valuationIffComap (by simpa using ha) (by simpa using hb), S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

theorem leSupMemUnivEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (finsuppStrictBound W : Valuation F Γ)
    (hdn : ∀ a b, W a ≤ W b → finsuppStrictBound a ≤ finsuppStrictBound b) (η : F) (hS : DepTauCardDepData D finsuppStrictBound u η)
    (h1 : W (u 0 + u 1) < W (u 1)) (h3 : W (u 0 + u 1) < W (u 3)) :
    (∀ k, finsuppStrictBound (u k) = maxCoordinateValuation finsuppStrictBound u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle : ∀ k, finsuppStrictBound (u k) ≤ maxCoordinateValuation finsuppStrictBound u := fun k =>
    Finset.le_sup (f := fun i => finsuppStrictBound (u i)) (Finset.mem_univ k)
  have hs1 : finsuppStrictBound (u 0 + u 1) = maxCoordinateValuation finsuppStrictBound u := hS.1 1 (by decide)
  have e0 : W (u 0) = W (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have : u 2 = -((u 0 + u 1) + u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1 : finsuppStrictBound (u 1) = maxCoordinateValuation finsuppStrictBound u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have f3Impl : finsuppStrictBound (u 3) = maxCoordinateValuation finsuppStrictBound u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have pairIdentity : finsuppStrictBound (u 0) = maxCoordinateValuation finsuppStrictBound u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2 : finsuppStrictBound (u 2) = maxCoordinateValuation finsuppStrictBound u := by
    rw [← f3Impl]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact pairIdentity
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact f3Impl

theorem subLtL {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {L : Γ}
    (hx : v x < L) (hy : v y < L) : v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem oneBound_336 {a c : Γ} (hc : c ≠ 0) (h : a ≤ c) : a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a * c⁻¹ ≤ c * c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc

theorem aLeB_42 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (mulStrictBound_23 hc h')

theorem powStrictBound_76 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact mulStrictBound_29 h h.le (zero_le.trans_lt h).ne'

theorem maxIdentity_279 {F : Type} [Field F] (finsuppStrictBound W : Valuation F Γ) (a b : F) {L : Γ}
    (ha : finsuppStrictBound a ≤ L) (hb : finsuppStrictBound b ≤ L) : ∃ z, W z = max (W a) (W b) ∧ finsuppStrictBound z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩

theorem subringIdentityIdentity_160 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem lStrictBound_3 {F : Type} [Field F] (finsuppStrictBound : Valuation F Γ) (h2 : finsuppStrictBound 2 < 1) {a : F}
    {L : Γ} (hL : L ≠ 0) (ha : finsuppStrictBound a ≤ finsuppStrictBound 2 * L) : finsuppStrictBound a < L :=
  ha.trans_lt (by simpa using mulStrictBound_23 hL h2)

theorem mapMulMulCommLt {F : Type} [Field F] (W : Valuation F Γ) {X Y c P Q z : F}
    (hX : X * z = c * P) (hY : Y * z = c * Q) (hc : c ≠ 0) (h : W P < W Q) : W X < W Y := by
  refine aLtB_18 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact mulStrictBound_23 (by simpa using hc) h

theorem addStrictBound_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (W : Valuation F Γ) (η : F)
    (hNeInProof : ∀ k, u k ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hom : ∀ k l, k ≠ l → W (subringIdentity D (u k / u l)) = W η * W (u k + u l))
    (hvImpl : ∀ k, W (u k) = W (u 1)) (h2u : W (2 * u 0) < W (u 0 + u 1))
    (hn : pairedWronskianRatio D W u < maxWronskianRatio D W u) : W (u 0 + u 1) < W (u 1 + u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have hEquivIdentity : W (u 0 + u 3) ≤ W (u 0 + u 1) := by
    have e : u 0 + u 3 = 2 * u 0 - (u 0 + u 1) + (u 1 + u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have pairInProof_27 : ∀ i j : Fin 4, i ≠ j → W (u i + u j) ≤ W (u 0 + u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3 + u 2 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0 + u 2 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2 + u 0 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact hEquivIdentity
    | 3, 0 => rw [add_comm]; exact hEquivIdentity
    | 1, 2 =>
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hEquivIdentity
    | 2, 1 =>
      rw [show u 2 + u 1 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hEquivIdentity
  have hSubringIdentityEqBy_2 : ∀ i j : Fin 4, W (subringIdentity D (u i / u j)) ≤ W η * W (u 0 + u 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hNeInProof i)]
      simp [subringIdentity]
    · rw [hom i j hij]
      exact mul_le_mul_right (pairInProof_27 i j hij) _
  have hpp : ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (maxCoordinateValuation W u ^ 2), div_eq_mul_inv _ (maxCoordinateValuation W u ^ 2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, hvImpl i, hvImpl j, hvImpl 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (hSubringIdentityEqBy_2 i j) 7) _
  have hle : maxWronskianRatio D W u ≤ pairedWronskianRatio D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)

theorem minLePow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (finsuppStrictBound W : Valuation F Γ) (δ q : F → F) (η : F)
    (hupImpl : ∀ a b, finsuppStrictBound a < finsuppStrictBound b → W a < W b) (hdn : ∀ a b, W a ≤ W b → finsuppStrictBound a ≤ finsuppStrictBound b)
    (h2 : finsuppStrictBound 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) (hS : DepTauCardDepData D finsuppStrictBound u η)
    (hfull : ∀ k, finsuppStrictBound (u k) = maxCoordinateValuation finsuppStrictBound u) (e0 : W (u 0) = W (u 1)) (e2 : W (u 2) = W (u 3))
    (hN : CondSuccCondition D W u) (hH : finsuppStrictBound (prodMemF D δ q u) < finsuppStrictBound (η * u 0) ^ 2)
    (hA : IsHomogeneousSubalgebraCondition 2 W δ) (hq : ∀ g, W (q g) ≤ W g ^ 2)
    (hPowEqMatrix : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (natDegreeIdentity D δ q (g * g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤
        W 2 * max (size D W δ g h) (size D W δ g' h) ^ 2 ∧
      W (natDegreeIdentity D δ q (-1) h - subringIdentity D h ^ 2) ≤ W 2 * W (subringIdentity D h) ^ 2 ∧
      W (natDegreeIdentity D δ q h h - subringIdentity D h ^ 2) ≤ W 2 * W (subringIdentity D h) ^ 2 ∧ (W h ≤ 1 → W (1 + h) = 1 →
        W ((1 + h) ^ 2 * natDegreeIdentity D δ q g (1 + h) - h ^ 2 * natDegreeIdentity D δ q g h -
          h * subringIdentity D g * (subringIdentity D h - subringIdentity D g)) ≤
        W 2 * max (W (jjImpl D δ g (1 + h))) (W (subringIdentity D g)) * W (subringIdentity D g))) :
    W (η ^ 2 * (u 0 + u 1)) * min (W (u 0 + u 2)) (W (u 0 + u 3)) ≤
      W (nonnegativeMaxNonnegative D δ u) ^ 2 * W (u 1 * u 3) := by
  have hNeInProof := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := hNeInProof 0
  have hu1 := hNeInProof 1
  have hu2 := hNeInProof 2
  have hu3 := hNeInProof 3
  have hn0Impl : maxCoordinateValuation finsuppStrictBound u ≠ 0 := by rw [← hfull 0]; simpa using hu0
  have hMapDivIdentity_6 : finsuppStrictBound (u 0 + u 1) = maxCoordinateValuation finsuppStrictBound u := hS.1 1 (by decide)
  have hValuationDistinct_39 : finsuppStrictBound (u 0 + u 2) = maxCoordinateValuation finsuppStrictBound u := hS.1 2 (by decide)
  have hValuationDistinct_21 : finsuppStrictBound (u 1 + u 3) = maxCoordinateValuation finsuppStrictBound u := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg, hValuationDistinct_39]
  have hAddIdentity_179 : finsuppStrictBound (u 2 + u 3) = maxCoordinateValuation finsuppStrictBound u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg, hMapDivIdentity_6]
  have hsh : ∀ k l, k ≠ l → finsuppStrictBound (subringIdentity D (u k / u l) - η * (u k + u l)) < finsuppStrictBound (η * (u k + u l)) :=
    fun k l existsDenCast => hS.2.1 k l existsDenCast (hfull k) (hfull l)
  have hη : η ≠ 0 := by
    intro h
    have := hsh 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have residueEqZero_2 : finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u ≠ 0 := mul_ne_zero (by simpa using hη) hn0Impl
  have hom : ∀ k l, k ≠ l → W (subringIdentity D (u k / u l)) = W η * W (u k + u l) := fun k l existsDenCast => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (hupImpl _ _ (hsh k l existsDenCast))
  have pEqZero_2 : ∀ k l, k ≠ l → finsuppStrictBound (subringIdentity D (u k / u l)) = finsuppStrictBound η * finsuppStrictBound (u k + u l) := fun k l existsDenCast => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (hsh k l existsDenCast)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  have hU0Impl : U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have hb0Impl : b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB : 1 + b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0 : 1 + b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have isAlgClosedExistsPowNatEq_2 : subringIdentity D (1 + b) = subringIdentity D (u 2 / u 3) := by rw [hB, neg_div, subringIdentityIdentity_160]
  have hDb : D b = -D (u 2 / u 3) := by
    have : b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hSubringIdentityIdentity_3 : subringIdentity D b = -(subringIdentity D (u 2 / u 3)) * u 2 / (u 0 + u 1) := by
    unfold subringIdentity
    rw [hDb, hb]
    field_simp
    try ring
  have hAddEqValuation : finsuppStrictBound (subringIdentity D U - η * (u 1 + u 3)) < finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u := by
    have := hsh 1 3 (by decide); rwa [map_mul, hValuationDistinct_21, ← hU] at this
  have epsInProof_12 : finsuppStrictBound (subringIdentity D (u 2 / u 3) - η * (u 2 + u 3)) < finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u := by
    have := hsh 2 3 (by decide); rwa [map_mul, hAddIdentity_179] at this
  have hSubringIdentityIdentity_26 : subringIdentity D b - η * u 2 =
      -(subringIdentity D (u 2 / u 3) - η * (u 2 + u 3)) * u 2 / (u 0 + u 1) := by
    rw [hSubringIdentityIdentity_3, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum]
    field_simp
    ring
  have evalIdentity : finsuppStrictBound (subringIdentity D b - η * u 2) < finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u := by
    rw [hSubringIdentityIdentity_26, map_div₀, map_mul, Valuation.map_neg, hfull 2, hMapDivIdentity_6, mul_div_cancel_right₀ _ hn0Impl]
    exact epsInProof_12
  have hSubringIdentityEqBy_11 : finsuppStrictBound (subringIdentity D b - subringIdentity D U - η * u 0) < finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u := by
    have e : subringIdentity D b - subringIdentity D U - η * u 0 =
        (subringIdentity D b - η * u 2) - (subringIdentity D U - η * (u 1 + u 3)) + 2 * (η * u 2) := by
      linear_combination (-η) * hsum
    rw [e]
    refine Valuation.map_add_lt _ (subLtL _ evalIdentity hAddEqValuation) ?_
    apply lStrictBound_3 finsuppStrictBound h2 residueEqZero_2
    rw [map_mul, map_mul, hfull 2]
  have hSubringIdentityEqMul_2 : finsuppStrictBound (subringIdentity D U) = finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u := by rw [hU, pEqZero_2 1 3 (by decide), hValuationDistinct_21]
  have hSubringIdentityEqMul : finsuppStrictBound (subringIdentity D (1 + b)) = finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u := by
    rw [isAlgClosedExistsPowNatEq_2, pEqZero_2 2 3 (by decide), hAddIdentity_179]
  have hSubringIdentityEqAdd : W (subringIdentity D U) = W η * W (u 1 + u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have hSubringIdentityEqAdd_3 : W (subringIdentity D (1 + b)) = W η * W (u 0 + u 1) := by
    rw [isAlgClosedExistsPowNatEq_2, hom 2 3 (by decide), show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum,
      Valuation.map_neg]
  have hSubringIdentityEqMul_3 : W (subringIdentity D b) = W (η * u 3) := by
    have : W (subringIdentity D b) = W (η * u 2) :=
      Valuation.map_eq_of_sub_lt _ (hupImpl _ _ (by rwa [map_mul, hfull 2]))
    rw [this, map_mul, map_mul, e2]
  have ValuationConditionSubgroupCondition : W (subringIdentity D b - subringIdentity D U) = W (η * u 0) :=
    Valuation.map_eq_of_sub_lt _ (hupImpl _ _ (by rwa [map_mul, hfull 0]))
  have SupportMonomialDegCondition : W (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have hByIdentity_690 : W b ≤ 1 := by
    rw [hb, map_div₀]; exact oneBound_336 (by simpa using hu3) hN.2.2.le
  have hAddIdentity_308 : finsuppStrictBound (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, hfull 2, hfull 3, div_self hn0Impl]
  have hMapDivIdentity_16 : finsuppStrictBound b = 1 := by rw [hb, map_div₀, hMapDivIdentity_6, hfull 3, div_self hn0Impl]
  have h2u : W (2 * u 0) < W (u 0 + u 1) :=
    hupImpl _ _ (by rw [hMapDivIdentity_6]; exact lStrictBound_3 finsuppStrictBound h2 hn0Impl (by rw [map_mul, hfull 0]))
  have hK : W (u 0 + u 1) * W (u 3) < W (u 1 + u 3) * W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact mulStrictBound_23 (by simpa using hu3) hN.2.1
    · have hvImpl : ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := addStrictBound_23 D u W η hNeInProof hsum hom hvImpl h2u hN.1
      rw [← h]
      exact mulStrictBound_23 (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact mulStrictBound_29 hN.2.1 h.le (by simpa using hu1)
  have hK2 : W (u 0 + u 1) * W (u 1 + u 3) < W (u 3) * W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have addBound_7 : W (u 1 + u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact mulStrictBound_29 hN.2.1 addBound_7 (by simpa using hu3)
    · have ht1Impl : W (u 1 + u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact mulStrictBound_29 hN.2.2 ht1Impl (by simpa using hu1)
  have subgroupInProof_124 : W (u 0 + u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b * (η * (u 1 + u 3)) * (η * u 0) := ⟨_, rfl⟩
  have hSubringIdentityIdentity_47 : W (b * subringIdentity D U * (subringIdentity D b - subringIdentity D U)) = W M' := by
    rw [hM']; simp only [map_mul, hSubringIdentityEqAdd, ValuationConditionSubgroupCondition]
  have hPowIdentity_526 : finsuppStrictBound M' = (finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u) ^ 2 := by
    rw [hM']; simp only [map_mul, hMapDivIdentity_16, hValuationDistinct_21, hfull 0, one_mul, sq]
  have hMulEqPow_16 : M' * u 3 = η ^ 2 * (u 0 + u 1) * ((u 1 + u 3) * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have hPowIdentity_503 : M' * u 3 ^ 2 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * (u 3 * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have hMulEqPow_13 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * u 0 := by
    rw [hMulEqPow_16]; ring
  have hc1 : η ^ 2 * (u 0 + u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have hc2Impl : η ^ 2 * (u 0 + u 1) * (u 1 + u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW : ∀ g, g ≠ 0 → W (q g / g ^ 2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact oneBound_336 (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0 : ∀ g y, g ≠ 0 → finsuppStrictBound (q g / g ^ 2 * y) ≤ finsuppStrictBound y := fun g y hg => by
    rw [map_mul]
    have h1 : finsuppStrictBound (q g) ≤ finsuppStrictBound (g ^ 2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3 : finsuppStrictBound (q g / g ^ 2) ≤ 1 := by
      rw [map_div₀]; exact oneBound_336 (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have T2Impl : W ((1 + b) ^ 2 * subringIdentity D (1 + b) ^ 2) < W M' := by
    have e : W ((1 + b) ^ 2 * subringIdentity D (1 + b) ^ 2) = W ((η * (u 0 + u 1)) ^ 2) := by
      simp only [map_mul, map_pow, SupportMonomialDegCondition, hSubringIdentityEqAdd_3, one_pow, one_mul]
    rw [e]
    refine mapMulMulCommLt W (z := u 3) (P := (u 0 + u 1) * u 3) (Q := (u 1 + u 3) * u 0)
      (by ring) hMulEqPow_16 hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have PrimesSubCondition : W (b ^ 2 * (q U / U ^ 2 * subringIdentity D b ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q U / U ^ 2 * subringIdentity D b ^ 2)) ≤ W (b ^ 2 * (η * u 3) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q U / U ^ 2), map_pow W (subringIdentity D b), hSubringIdentityEqMul_3,
        map_mul W (b ^ 2), map_pow W (η * u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U hU0Impl) _).trans_eq (one_mul _)) _
    refine e.trans_lt (mapMulMulCommLt W (z := u 3) (P := (u 0 + u 1) * u 3)
      (Q := (u 1 + u 3) * u 0) ?_ hMulEqPow_16 hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have LatticeSubmoduleCondition_2 : W (b ^ 2 * (q b / b ^ 2 * subringIdentity D U ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q b / b ^ 2 * subringIdentity D U ^ 2)) ≤ W (b ^ 2 * (η * (u 1 + u 3)) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q b / b ^ 2), map_pow W (subringIdentity D U), hSubringIdentityEqAdd,
        map_mul W (b ^ 2), map_pow W (η * (u 1 + u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b hb0Impl) _).trans_eq (one_mul _)) _
    refine e.trans_lt (mapMulMulCommLt W (z := u 3 ^ 2) (P := (u 0 + u 1) * (u 1 + u 3))
      (Q := u 3 * u 0) ?_ hPowIdentity_503 hc2Impl ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have SubgroupEquivSubCondition : W (b ^ 2 * (subringIdentity D U * subringIdentity D b)) < W M' := by
    have e : W (b ^ 2 * (subringIdentity D U * subringIdentity D b)) = W (b ^ 2 * ((η * (u 1 + u 3)) * (η * u 3))) := by
      rw [map_mul W (b ^ 2), map_mul W (subringIdentity D U), hSubringIdentityEqAdd, hSubringIdentityEqMul_3, ← map_mul W η (u 1 + u 3),
        ← map_mul W (η * (u 1 + u 3)) (η * u 3), ← map_mul W (b ^ 2)]
    rw [e]
    refine mapMulMulCommLt W (z := u 3) (P := u 0 + u 1) (Q := u 0) ?_ hMulEqPow_13 hc2Impl subgroupInProof_124
    rw [hb]; field_simp; try ring
  have hHImpl : prodMemF D δ q u = natDegreeIdentity D δ q (-1 * U) (1 + b) := by
    unfold prodMemF; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨E1Impl, hToNatLeRfl⟩ : ∃ E, E = natDegreeIdentity D δ q (-1 * U) (1 + b) - natDegreeIdentity D δ q (-1) (1 + b) -
      natDegreeIdentity D δ q U (1 + b) := ⟨_, rfl⟩
  obtain ⟨E2, dirInProof_20⟩ : ∃ E, E = natDegreeIdentity D δ q (-1) (1 + b) - subringIdentity D (1 + b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨SubPairwiseCondition, hDir_49⟩ : ∃ E, E = (1 + b) ^ 2 * natDegreeIdentity D δ q U (1 + b) - b ^ 2 * natDegreeIdentity D δ q U b -
      b * subringIdentity D U * (subringIdentity D b - subringIdentity D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := hPowEqMatrix (-1) (1 + b) U (by norm_num) hB0 hU0Impl
  obtain ⟨-, -, -, ofNatCond⟩ := hPowEqMatrix U b U hU0Impl hb0Impl hU0Impl
  have hValuationEqOne_5 := ofNatCond hByIdentity_690 SupportMonomialDegCondition
  rw [← hToNatLeRfl] at c1
  rw [← dirInProof_20] at c2
  rw [← hDir_49] at hValuationEqOne_5
  simp only [size] at c1
  have hValueNonneg : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1 : W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hInlIdentity_5 : W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, hValueNonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm : jjImpl D δ (-1) (1 + b) * 2 = -δ (-1) * subringIdentity D (1 + b) := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have hSubringIdentityEqBy_25 : W (jjImpl D δ (-1) (1 + b)) ≤ W (subringIdentity D (1 + b)) := by
    refine aLeB_42 (c := W 2) (by simpa using memComplSingletonIff) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (subringIdentity D (1 + b)))]
    exact mul_le_mul_left hInlIdentity_5 _
  have hSubringIdentityIdentity_12 : finsuppStrictBound (subringIdentity D (-1)) = 0 := by simp [subringIdentity]
  have hE1 : ∀ L', finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u ≤ L' → finsuppStrictBound (jjImpl D δ U (1 + b)) ≤ L' → finsuppStrictBound E1Impl ≤ finsuppStrictBound 2 * L' ^ 2 := by
    intro L' hL hj
    have hmBImpl : finsuppStrictBound (subringIdentity D (1 + b)) ≤ L' := hSubringIdentityEqMul.le.trans hL
    obtain ⟨z1Impl, hz1Impl, hz1'⟩ := maxIdentity_279 finsuppStrictBound W (subringIdentity D (-1)) (subringIdentity D (1 + b))
      (by rw [hSubringIdentityIdentity_12]; exact zero_le) hmBImpl
    obtain ⟨z2Impl, hz2, hLogEqBy_12⟩ := maxIdentity_279 finsuppStrictBound W (jjImpl D δ (-1) (1 + b)) z1Impl
      ((hdn _ _ hSubringIdentityEqBy_25).trans hmBImpl) hz1'
    obtain ⟨powMemAddSubmonoid, hz3, hMaxIdentitySubringIdentity_2⟩ := maxIdentity_279 finsuppStrictBound W (subringIdentity D U) (subringIdentity D (1 + b))
      (hSubringIdentityEqMul_2.le.trans hL) hmBImpl
    obtain ⟨finCasesExacts, hz4Impl, hMaxIdentity_68⟩ := maxIdentity_279 finsuppStrictBound W (jjImpl D δ U (1 + b)) powMemAddSubmonoid hj hMaxIdentitySubringIdentity_2
    obtain ⟨connInProof, hPowIdentity_57, hMaxIdentity_67⟩ := maxIdentity_279 finsuppStrictBound W z2Impl finCasesExacts hLogEqBy_12 hMaxIdentity_68
    rw [← hz1Impl, ← hz2, ← hz3, ← hz4Impl, ← hPowIdentity_57] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * connInProof ^ 2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' hMaxIdentity_67 2) _)
  have hE2Impl : finsuppStrictBound E2 ≤ finsuppStrictBound 2 * (finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u) ^ 2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * subringIdentity D (1 + b) ^ 2))
    rwa [map_mul, map_pow, hSubringIdentityEqMul] at this
  have hMap_7 : ∀ L', finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u ≤ L' → finsuppStrictBound (jjImpl D δ U (1 + b)) ≤ L' →
      finsuppStrictBound SubPairwiseCondition ≤ finsuppStrictBound 2 * L' * (finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u) := by
    intro L' hL hj
    obtain ⟨connInProof_2, hPowEqMapPow_3, hMaxIdentitySubringIdentity⟩ := maxIdentity_279 finsuppStrictBound W (jjImpl D δ U (1 + b)) (subringIdentity D U) hj
      (hSubringIdentityEqMul_2.le.trans hL)
    rw [← hPowEqMapPow_3] at hValuationEqOne_5
    have := hdn _ _ (hValuationEqOne_5.trans_eq (by rw [map_mul, map_mul]) : _ ≤ W (2 * connInProof_2 * subringIdentity D U))
    rw [map_mul, map_mul, hSubringIdentityEqMul_2] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right hMaxIdentitySubringIdentity _) _)
  have hH0 : finsuppStrictBound (prodMemF D δ q u) < (finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u) ^ 2 := by
    have := hH; rwa [map_mul, hfull 0] at this
  have hjL : finsuppStrictBound (jjImpl D δ U (1 + b)) ≤ finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u := by
    by_contra hc
    rw [not_le] at hc
    have hj0 : finsuppStrictBound (jjImpl D δ U (1 + b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq : (finsuppStrictBound η * maxCoordinateValuation finsuppStrictBound u) ^ 2 < finsuppStrictBound (jjImpl D δ U (1 + b)) ^ 2 := powStrictBound_76 hc
    have e : jjImpl D δ U (1 + b) ^ 2 = prodMemF D δ q u - E1Impl - subringIdentity D (1 + b) ^ 2 - E2 -
        (q U / U ^ 2 * subringIdentity D (1 + b) ^ 2 + q (1 + b) / (1 + b) ^ 2 * subringIdentity D U ^ 2 +
          subringIdentity D U * subringIdentity D (1 + b)) := by
      rw [hToNatLeRfl, dirInProof_20, hHImpl]; unfold natDegreeIdentity; ring
    have hlt : finsuppStrictBound (jjImpl D δ U (1 + b) ^ 2) < finsuppStrictBound (jjImpl D δ U (1 + b)) ^ 2 := by
      rw [e]
      refine subLtL _ (subLtL _ (subLtL _
        (subLtL _ (hH0.trans hsq) ?_) ?_) ?_) ?_
      · exact lStrictBound_3 finsuppStrictBound h2 (pow_ne_zero 2 hj0) (hE1 _ hc.le le_rfl)
      · rw [map_pow, hSubringIdentityEqMul]; exact hsq
      · exact (lStrictBound_3 finsuppStrictBound h2 (pow_ne_zero 2 residueEqZero_2) hE2Impl).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ hU0Impl).trans (le_of_eq (by rw [map_pow, hSubringIdentityEqMul]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, hSubringIdentityEqMul_2]))
        · exact le_of_eq (by rw [map_mul, hSubringIdentityEqMul_2, hSubringIdentityEqMul, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have hidImpl : b ^ 2 * jjImpl D δ U b ^ 2 = -(b * subringIdentity D U * (subringIdentity D b - subringIdentity D U)) +
      ((1 + b) ^ 2 * prodMemF D δ q u - (1 + b) ^ 2 * E1Impl - (1 + b) ^ 2 * subringIdentity D (1 + b) ^ 2 -
        (1 + b) ^ 2 * E2 - SubPairwiseCondition - b ^ 2 * (q U / U ^ 2 * subringIdentity D b ^ 2) -
        b ^ 2 * (q b / b ^ 2 * subringIdentity D U ^ 2) - b ^ 2 * (subringIdentity D U * subringIdentity D b)) := by
    rw [hToNatLeRfl, dirInProof_20, hDir_49, hHImpl]; unfold natDegreeIdentity; ring
  have hPowIdentity_813 : ∀ x, finsuppStrictBound ((1 + b) ^ 2 * x) = finsuppStrictBound x := fun x => by
    rw [map_mul, map_pow, hAddIdentity_308, one_pow, one_mul]
  have T1 : W ((1 + b) ^ 2 * prodMemF D δ q u) < W M' :=
    hupImpl _ _ (by rw [hPowIdentity_813, hPowIdentity_526]; exact hH0)
  have ArithmeticActionSpanBoundCondition : W ((1 + b) ^ 2 * E1Impl) < W M' := by
    refine hupImpl _ _ ?_
    rw [hPowIdentity_813, hPowIdentity_526]
    exact lStrictBound_3 finsuppStrictBound h2 (pow_ne_zero 2 residueEqZero_2) (hE1 _ le_rfl hjL)
  have SpanBoundArithmeticActionCondition : W ((1 + b) ^ 2 * E2) < W M' :=
    hupImpl _ _ (by rw [hPowIdentity_813, hPowIdentity_526]; exact lStrictBound_3 finsuppStrictBound h2 (pow_ne_zero 2 residueEqZero_2) hE2Impl)
  have T5 : W SubPairwiseCondition < W M' :=
    hupImpl _ _ (by
      rw [hPowIdentity_526]
      exact lStrictBound_3 finsuppStrictBound h2 (pow_ne_zero 2 residueEqZero_2)
        ((hMap_7 _ le_rfl hjL).trans_eq (by rw [mul_assoc, sq])))
  have hR := subLtL W (subLtL W (subLtL W
    (subLtL W (subLtL W (subLtL W
      (subLtL W T1 ArithmeticActionSpanBoundCondition) T2Impl) SpanBoundArithmeticActionCondition) T5) PrimesSubCondition) LatticeSubmoduleCondition_2) SubgroupEquivSubCondition
  have realInProof_94 : W (b ^ 2 * jjImpl D δ U b ^ 2) = W M' := by
    rw [hidImpl, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, hSubringIdentityIdentity_47]
    rwa [Valuation.map_neg, hSubringIdentityIdentity_47]
  have hMvPolynomialLeMax : nonnegativeMaxNonnegative D δ u = (u 0 + u 1) * jjImpl D δ U b / (u 1 * u 3) := by
    unfold nonnegativeMaxNonnegative; rw [← hU, ← hb]
  have e1 : nonnegativeMaxNonnegative D δ u ^ 2 * (u 1 * u 3) * u 1 = b ^ 2 * jjImpl D δ U b ^ 2 * u 3 := by
    rw [hMvPolynomialLeMax, hb]; field_simp; try ring
  have e2' : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 0 + u 2) * -u 0 := by
    rw [hMulEqPow_16]; linear_combination (η ^ 2 * (u 0 + u 1) * u 0) * hsum
  have key : W (nonnegativeMaxNonnegative D δ u ^ 2 * (u 1 * u 3)) = W (η ^ 2 * (u 0 + u 1)) * W (u 0 + u 2) := by
    apply aEqB_119 (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (nonnegativeMaxNonnegative D δ u ^ 2 * (u 1 * u 3)) (u 1), e1,
      map_mul W (b ^ 2 * jjImpl D δ U b ^ 2) (u 3), realInProof_94, ← map_mul W M' (u 3), e2',
      map_mul W (η ^ 2 * (u 0 + u 1) * (u 0 + u 2)) (-u 0),
      map_mul W (η ^ 2 * (u 0 + u 1)) (u 0 + u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (nonnegativeMaxNonnegative D δ u ^ 2) (u 1 * u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _

theorem minLePow_3 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q : S.Dir → F → F) (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (η : F)
    (hS : DepTauCardDepData D S.finsuppStrictBound u η) (hsmImpl : MatrixDerivationCondition D S q u η) (d : S.Dir) (hN : CondSuccCondition D (S.w d) u) :
    S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (nonnegativeMaxNonnegative D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3) := by
  have hdn : ∀ a b, S.w d a ≤ S.w d b → S.finsuppStrictBound a ≤ S.finsuppStrictBound b := fun a b h => mapZeroValuationLe S d h
  have hupImpl : ∀ a b, S.finsuppStrictBound a < S.finsuppStrictBound b → S.w d a < S.w d b := fun a b h => normLtOne_7 S d h
  obtain ⟨hfull, e0, e2⟩ := leSupMemUnivEq_3 D u hu S.finsuppStrictBound (S.w d) hdn η hS hN.2.1 hN.2.2
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := hsmImpl hfull 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact minLePow_2 D u hu S.finsuppStrictBound (S.w d) (S.δ d) (q d) η hupImpl hdn (by simpa using S.small)
    memComplSingletonIff hS hfull e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (oneStrictBound_13 S d) (S.ap d) (hF d))

theorem addBound_754 {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 powBoundInProof_2 m M a1 a2 a3 b c A J P : G) (hmM : m + M = x1 + powBoundInProof_2) (hM1 : x1 ≤ M) (hM3 : powBoundInProof_2 ≤ M)
    (hMc : M = x1 ∨ M = powBoundInProof_2) (hbc : b + c = a2 + a3) (hCNotMemAdjoin : c ≤ A) (hA : A = a1 ∨ A = a2 ∨ A = a3)
    (hj : 2 • e + a1 + b ≤ 2 • J + (x1 + powBoundInProof_2))
    (h01Impl : x1 + x1 + 7 • (e + a1) - 2 • M ≤ P) (h23 : powBoundInProof_2 + powBoundInProof_2 + 7 • (e + a1) - 2 • M ≤ P)
    (hAddSubgroupBound : x1 + powBoundInProof_2 + 7 • (e + a2) - 2 • M ≤ P) (hAddNeZero_2 : x1 + powBoundInProof_2 + 7 • (e + a3) - 2 • M ≤ P) :
    98 • e + 28 • (a1 + a2 + a3) + 14 • A ≤
      6 • (m - M + P) + 8 • (x1 + x1 + powBoundInProof_2 + powBoundInProof_2 + 7 • J + 3 • M) := by
  have hP : x1 + powBoundInProof_2 + 7 • (e + A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases hMc with rfl | rfl
      · refine le_trans ?_ h01Impl
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact hAddSubgroupBound
    · exact hAddNeZero_2
  rw [← sub_nonneg]
  have key : 6 • (m - M + P) + 8 • (x1 + x1 + powBoundInProof_2 + powBoundInProof_2 + 7 • J + 3 • M) -
      (98 • e + 28 • (a1 + a2 + a3) + 14 • A) =
      6 • (P - (x1 + powBoundInProof_2 + 7 • (e + A) - 2 • M)) + 28 • (2 • J + (x1 + powBoundInProof_2) - (2 • e + a1 + b)) +
        28 • (A - c) + 6 • (m + M - (x1 + powBoundInProof_2)) - 28 • (a2 + a3 - (b + c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 hCNotMemAdjoin) _)

theorem eEqMultiplicative {e : Γ} (he : e ≠ 0) :
    ∃ E : ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩

theorem maxLeMin (e x1 powBoundInProof_2 a1 a2 a3 J P : Γ) (he : e ≠ 0) (h1 : x1 ≠ 0) (h3 : powBoundInProof_2 ≠ 0)
    (ha1Impl : a1 ≠ 0) (ha2Impl : a2 ≠ 0) (ha3Impl : a3 ≠ 0)
    (hj : e ^ 2 * a1 * min a2 a3 ≤ J ^ 2 * (x1 * powBoundInProof_2))
    (h01Impl : x1 * x1 * (e * a1) ^ 7 / max x1 powBoundInProof_2 ^ 2 ≤ P)
    (h23 : powBoundInProof_2 * powBoundInProof_2 * (e * a1) ^ 7 / max x1 powBoundInProof_2 ^ 2 ≤ P)
    (hAddSubgroupBound : x1 * powBoundInProof_2 * (e * a2) ^ 7 / max x1 powBoundInProof_2 ^ 2 ≤ P)
    (hAddNeZero_2 : x1 * powBoundInProof_2 * (e * a3) ^ 7 / max x1 powBoundInProof_2 ^ 2 ≤ P) :
    e ^ 98 * (a1 * a2 * a3) ^ 28 * max a1 (max a2 a3) ^ 14 ≤
      (min x1 powBoundInProof_2 / max x1 powBoundInProof_2 * P) ^ 6 * (x1 * x1 * powBoundInProof_2 * powBoundInProof_2 * J ^ 7 * max x1 powBoundInProof_2 ^ 3) ^ 8 := by
  have hb0Impl : min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0 : max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0 : min x1 powBoundInProof_2 ≠ 0 := by rcases min_choice x1 powBoundInProof_2 with h | h <;> rw [h] <;> assumption
  have hM0Impl : max x1 powBoundInProof_2 ≠ 0 := by rcases max_choice x1 powBoundInProof_2 with h | h <;> rw [h] <;> assumption
  have hA0Impl : max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have hJImpl : J ≠ 0 := by
    rintro rfl
    have : e ^ 2 * a1 * min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, ha1Impl, hb0Impl] at this
  have hP : P ≠ 0 := by
    rintro rfl
    have : x1 * powBoundInProof_2 * (e * a2) ^ 7 / max x1 powBoundInProof_2 ^ 2 = 0 := le_antisymm hAddSubgroupBound zero_le
    simp [he, h1, h3, ha2Impl, hM0Impl] at this
  have hmM := min_mul_max x1 powBoundInProof_2
  have hM1 : x1 ≤ max x1 powBoundInProof_2 := le_max_left _ _
  have hM3 : powBoundInProof_2 ≤ max x1 powBoundInProof_2 := le_max_right _ _
  have hMc := max_choice x1 powBoundInProof_2
  have hbc := min_mul_max a2 a3
  have hCNotMemAdjoin : max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA : max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 powBoundInProof_2 = M at *
  generalize min x1 powBoundInProof_2 = m at *
  obtain ⟨E, rfl⟩ := eEqMultiplicative he
  obtain ⟨injectiveNeSubmatrix, rfl⟩ := eEqMultiplicative h1
  obtain ⟨finitePlaceLeHeight, rfl⟩ := eEqMultiplicative h3
  obtain ⟨A1, rfl⟩ := eEqMultiplicative ha1Impl
  obtain ⟨A2, rfl⟩ := eEqMultiplicative ha2Impl
  obtain ⟨BallEncardCondition, rfl⟩ := eEqMultiplicative ha3Impl
  obtain ⟨J', rfl⟩ := eEqMultiplicative hJImpl
  obtain ⟨P', rfl⟩ := eEqMultiplicative hP
  obtain ⟨m', rfl⟩ := eEqMultiplicative hm0
  obtain ⟨M', rfl⟩ := eEqMultiplicative hM0Impl
  obtain ⟨b', rfl⟩ := eEqMultiplicative hb0Impl
  obtain ⟨c', rfl⟩ := eEqMultiplicative hc0
  obtain ⟨A', rfl⟩ := eEqMultiplicative hA0Impl
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact addBound_754 E injectiveNeSubmatrix finitePlaceLeHeight m' M' A1 A2 BallEncardCondition b' c' A' J' P' hmM hM1 hM3 hMc hbc hCNotMemAdjoin hA hj
    h01Impl h23 hAddSubgroupBound hAddNeZero_2

theorem maxNonnegativeBound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (η : F) (hS : DepTauCardDepData D S.finsuppStrictBound u η)
    (d : S.Dir) (hN : CondSuccCondition D (S.w d) u)
    (hj : S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (nonnegativeMaxNonnegative D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3)) :
    V (S.w d) u η ≤ maxNonnegative_2 D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, hDir_41, hDir_42⟩ := hN
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hw0 : S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hMapDivIdentity_3 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hw2Impl : S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2 + u 3) (y := -u 3)
      (by rw [Valuation.map_neg, hMapDivIdentity_3]; exact hDir_42)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt : ∀ k, S.w d (u 0 + u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using hDir_41
    · simpa using hDir_41
    · simpa [hw2Impl] using hDir_42
    · simpa using hDir_42
  have hfull : ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (normLtOne_7 S d hc)
  have hom : ∀ k l, k ≠ l → S.w d (subringIdentity D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    intro k l existsDenCast
    have h := normLtOne_7 S d (hS.2.1 k l existsDenCast (hfull k) (hfull l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp : ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k) * S.w d (u l) * (S.w d η * S.w d (u k + u l)) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2 := by
    intro k l existsDenCast
    simp only [pp, map_mul, map_pow, hom k l existsDenCast]
  have hep : ∀ k l, pp D (S.w d) u k l ≤ maxWronskianRatio D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA : maxCoordinateValuation (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, hw2Impl]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have hscImpl : smallerPairValuationRatio (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / maxCoordinateValuation (S.w d) u := by
    simp only [smallerPairValuationRatio, hw0, hw2Impl, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [Arithmetic.LevelSeven.maxNonnegative, show CondSuccCondition D (S.w d) u from ⟨hnn, hDir_41, hDir_42⟩, ↓reduceIte]
  by_cases he : S.w d η = 0
  · simp [V, he]
  have hx : ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have h01Impl := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at h01Impl
  have hMulEqZeroIdentity_2 := hep 2 3
  rw [hpp 2 3 (by decide), hw2Impl, hMapDivIdentity_3, hnA] at hMulEqZeroIdentity_2
  have hAddSubgroupBound := hep 0 2
  rw [hpp 0 2 (by decide), hw0, hw2Impl, hnA] at hAddSubgroupBound
  have hAddNeZero_2 := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at hAddNeZero_2
  rw [hscImpl, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, hw2Impl]
  exact maxLeMin _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj h01Impl hMulEqZeroIdentity_2 hAddSubgroupBound hAddNeZero_2

theorem swapEqZero (i : Fin 3) : swap (1 : Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm

theorem unfoldLeAntisymmEq_33 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this

theorem unfoldArithmeticEq_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (k l : Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold Arithmetic.LevelSeven.pp
  rw [unfoldLeAntisymmEq_33]
  rfl

theorem unfoldArithmeticEq_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [unfoldArithmeticEq_12]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem finCasesSwapEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (i : Fin 3) : V w (toFunInvFun i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0 : swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : swap (1 : Fin 4) 2 2 = 1 := by decide
    have e3Impl : swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, e3Impl]
    rw [mul_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0 : swap (1 : Fin 4) 3 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 3 1 = 3 := by decide
    have e2 : swap (1 : Fin 4) 3 2 = 2 := by decide
    have e3Impl : swap (1 : Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, e3Impl]
    have hp : w (u 0 + u 3) * w (u 0 + u 2) * w (u 0 + u 1) =
        w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) := by
      rw [mul_comm (w (u 0 + u 3)) (w (u 0 + u 2)), mul_right_comm,
        mul_comm (w (u 0 + u 2)) (w (u 0 + u 1))]
    have hm : max (w (u 0 + u 3)) (max (w (u 0 + u 2)) (w (u 0 + u 1))) =
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      rw [max_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm,
        max_comm (w (u 0 + u 3)) (w (u 0 + u 2))]
    rw [hp, hm]

theorem valuationIdentity_185 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) (i : Fin 3)
    (hu : SubMatrixRelEqCases D u) (hS : DepTauCardDepData D S.finsuppStrictBound u η) (hsmImpl : MatrixDerivationCondition D S q u η) :
    SubMatrixRelEqCases D (toFunInvFun i u) ∧ DepTauCardDepData D S.finsuppStrictBound (toFunInvFun i u) η ∧ MatrixDerivationCondition D S q (toFunInvFun i u) η ∧
      ∀ w : Valuation F Γ, maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u ∧ V w (toFunInvFun i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht : toFunInvFun i u = u ∘ τ := by rw [hτ]; rfl
  have h0 : τ 0 = 0 := by rw [hτ]; exact swapEqZero i
  have hdiagInProof : ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have hNeInProof : ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← hdiagInProof k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, finCasesSwapEq w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l existsDenCast => hu.off _ _ (τ.injective.ne existsDenCast), ?_⟩
    obtain ⟨k, l, h⟩ := hu.atTopAlgebraMap
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, hdiagInProof]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l existsDenCast hk hl => ?_, fun k l existsDenCast h => ?_⟩
    · rw [unfoldLeAntisymmEq_33]
      show S.finsuppStrictBound (u (τ 0) + u (τ k)) = _
      rw [h0]
      exact h1 _ (hNeInProof k hk)
    · rw [unfoldLeAntisymmEq_33] at hk hl
      exact h2 _ _ (τ.injective.ne existsDenCast) hk hl
    · rw [unfoldLeAntisymmEq_33] at h
      rw [unfoldArithmeticEq_12, unfoldArithmeticEq_7]
      exact h3 _ _ (τ.injective.ne existsDenCast) h
  · intro hfull σ d
    have hFullEqBy : ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := fun k => by
      have := hfull (τ k)
      rwa [unfoldLeAntisymmEq_33, Function.comp_apply, hdiagInProof] at this
    have := hsmImpl hFullEqBy (τ * σ) d
    rw [Perm.coe_mul] at this
    show S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.finsuppStrictBound (η * u (τ 0)) ^ 2
    rw [h0]
    exact this
  · exact unfoldArithmeticEq_7 D w u τ

theorem addIdentity_1052 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (hsum : ∑ i, u i = 0) (hη : η ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (h : ∀ m : Fin 4, m ≠ 0 → w (galInProof_2 u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i + u j) = w (u k + u l) := by
  have hC : w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM : ∀ m : Fin 4, m ≠ 0 →
      w (u 0 + u m) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro m hm
    have e := h m hm
    simp only [galInProof_2, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have e12Impl : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hs
  have hAddEqValuation : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hs
  have epsInProof_12 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have hallImpl : ∀ i j : Fin 4, i ≠ j →
      w (u i + u j) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [e12Impl, Valuation.map_neg]; exact h3)
      | (rw [hAddEqValuation, Valuation.map_neg]; exact h2)
      | (rw [epsInProof_12, Valuation.map_neg]; exact h1)
      | (rw [add_comm, e12Impl, Valuation.map_neg]; exact h3)
      | (rw [add_comm, hAddEqValuation, Valuation.map_neg]; exact h2)
      | (rw [add_comm, epsInProof_12, Valuation.map_neg]; exact h1)
  intro i j k l hij existsDenCast
  rw [hallImpl i j hij, hallImpl k l existsDenCast]

theorem valuationMapNeg_2 {F : Type} [Field F] (w : Valuation F Γ) (a b c e : F)
    (hs : a + b + c + e = 0) (h1 : w (a + b) = w (a + c)) (h2 : w (c + e) = w (a + c))
    (hb : w b < w c) (he : w e < w a) : False := by
  have hac : w (a + c) = w (b + e) := by
    rw [← Valuation.map_neg w (a + c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab : w (a + b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce : w (c + e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3

theorem leSupMemUnivLt_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : DualNumberInProof 2 K F D) (d : S.Dir) (x z : Fin 4)
    (hx : S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hz : S.finsuppStrictBound (u z) ≠ maxCoordinateValuation S.finsuppStrictBound u) :
    S.w d (u z) < S.w d (u x) := by
  have hle : S.finsuppStrictBound (u z) ≤ maxCoordinateValuation S.finsuppStrictBound u :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ z)
  exact normLtOne_7 S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)

theorem powPos_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) :
    0 < maxCoordinateValuation w u ^ 2 := by
  have h0 : 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle : w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2

theorem valueEqZero_1208 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (x : Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, subringIdentity, div_self (hu.ne x)]

theorem unfoldSubringIdentityEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (x y : Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom : subringIdentity D (u y / u x) = -subringIdentity D (u x / u y) := by
    rw [← inv_div, subringIdentity, subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha : u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y * u x * (-subringIdentity D (u x / u y)) ^ 7 = -(u x * u y * subringIdentity D (u x / u y) ^ 7) by
    ring, Valuation.map_neg]

theorem unfoldLeAntisymmEq_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (a b : Fin 4) : pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
    unfold maxCoordinateValuation
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]

theorem powIdentity_534 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : DualNumberInProof 2 K F D) (η : F)
    (hS : DepTauCardDepData D S.finsuppStrictBound u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) (x y : Fin 4)
    (hxy : x ≠ y) (hx : S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hy : S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u) :
    pp D (S.w d) u x y =
      S.w d (u x * u y) * (S.w d η * S.w d (u 0 + u 1)) ^ 7 / maxCoordinateValuation (S.w d) u ^ 2 := by
  have h2 := normLtOne_7 S d (hS.2.1 x y hxy hx hy)
  have h3 : S.w d (subringIdentity D (u x / u y)) = S.w d (η * (u x + u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]

theorem pushNotLe {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (η : F)
    (hS : DepTauCardDepData D S.finsuppStrictBound u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (x x' y y' : Fin 4) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y)
    (h5 : x' ≠ y') (h6Impl : y ≠ y') (hs : u x + u x' + u y + u y' = 0)
    (hx : S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hy : S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2Impl⟩ := hc
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u c) = maxCoordinateValuation S.finsuppStrictBound u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb : S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u
    · rw [powIdentity_534 u S η hS d h a b hab ha hb,
        powIdentity_534 u S η hS d h a c hac ha hc] at hlt
      have hm : S.w d (u a * u b) < S.w d (u a * u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact leSupMemUnivLt_3 u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x h6Impl h2.symm hy hx (by rw [unfoldSubringIdentityEq_8 D u _ y x]; exact hc2Impl)
  exact valuationMapNeg_2 (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y h6Impl h2) hb he

theorem maxBound_146 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (η : F)
    (hS : DepTauCardDepData D S.finsuppStrictBound u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (k l m n : Fin 4) (existsDenCast : k ≠ l) (injRingHom : k ≠ m) (hknImpl : k ≠ n) (hlm : l ≠ m) (hln : l ≠ n)
    (hmn : m ≠ n) (hs : u k + u l + u m + u n = 0) (x y : Fin 4) (hxy : x ≠ y)
    (hx : S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u) (hy : S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin : ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (unfoldSubringIdentityEq_8 D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (unfoldSubringIdentityEq_8 D u _ _ _).le.trans (le_max_right _ _)
  have cover : ∀ z : Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b)
      (h5 : a' ≠ b') (h6Impl : b ≠ b') (hs' : u a + u a' + u b + u b' = 0)
      (ha : S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u) (hb : S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u)
      (hp : k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq : k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (pushNotLe u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 h6Impl hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n existsDenCast injRingHom hknImpl hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m existsDenCast hknImpl injRingHom hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n existsDenCast.symm hlm hln injRingHom hknImpl hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m existsDenCast.symm hln hlm hknImpl injRingHom hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn injRingHom.symm hlm.symm hknImpl.symm hln.symm existsDenCast (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm injRingHom.symm hln.symm hknImpl.symm existsDenCast.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm hknImpl.symm hln.symm injRingHom.symm hlm.symm existsDenCast
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm hknImpl.symm hlm.symm injRingHom.symm existsDenCast.symm
        (by linear_combination hs) hx hy (by simp) (by simp)

theorem existsLtOfLeOfNeLeSup {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (η : F)
    (hS : DepTauCardDepData D S.finsuppStrictBound u η) (d : S.Dir) (x y : Fin 4) (hxy : x ≠ y)
    (hn : ¬ (S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u)) :
    ∃ x' y', x' ≠ y' ∧ S.finsuppStrictBound (u x') = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y') = maxCoordinateValuation S.finsuppStrictBound u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have valuationLtOne_13 : ∀ z, S.finsuppStrictBound (u z) ≠ maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u z) < maxCoordinateValuation S.finsuppStrictBound u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (valuationLtOne_13 x h)
    · exact Or.inr (valuationLtOne_13 y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.finsuppStrictBound u c.1 c.2)
  have heImpl : maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u x' y' := he
  have hlt : pp D S.finsuppStrictBound u x y < pp D S.finsuppStrictBound u x' y' := heImpl ▸ h3
  have hDir_17 : x' ≠ y' := by
    rintro rfl
    rw [valueEqZero_1208 D u hu] at hlt
    exact not_lt_zero hlt
  have hf : S.finsuppStrictBound (u x') = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y') = maxCoordinateValuation S.finsuppStrictBound u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' hDir_17 (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (valuationLtOne_13 x' h)
      · exact Or.inr (valuationLtOne_13 y' h))
    exact lt_irrefl _ (h4.trans_eq heImpl)
  refine ⟨x', y', hDir_17, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (powPos_19 u hu _)] at hlt ⊢
  exact normLtOne_7 S d hlt

theorem notNotGeSumUnivFour {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (η : F) (hS : DepTauCardDepData D S.finsuppStrictBound u η)
    (d : S.Dir) (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) :
    ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, existsDenCast, injRingHom, hknImpl, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n : Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k + u l + u m + u n = 0 ∧
      pairedWronskianRatio D (S.w d) (toFunInvFun i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [pairedWronskianRatio, toFunInvFun, unfoldLeAntisymmEq_47]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [pairedWronskianRatio, toFunInvFun, unfoldLeAntisymmEq_47, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [pairedWronskianRatio, toFunInvFun, unfoldLeAntisymmEq_47, Equiv.swap_apply_def]⟩
  rw [hT]
  have hfull := maxBound_146 u hu S η hS d h k l m n existsDenCast injRingHom hknImpl hlm hln hmn hs
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy : x = y
  · subst hxy
    rw [valueEqZero_1208 D u hu]
    exact zero_le
  by_cases hf : S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u y) = maxCoordinateValuation S.finsuppStrictBound u
  · exact hfull x y hxy hf.1 hf.2
  · obtain ⟨x', y', hDir_17, hx', hy', hlt⟩ := existsLtOfLeOfNeLeSup u hu S η hS d x y hxy hf
    exact hlt.le.trans (hfull x' y' hDir_17 hx' hy')

end smallSwapBound

open smallSwapBound in
theorem smallSwapBound : LocPointCondition := by
  intro hL K F _ _ _ _ _ D u arithmeticLevelSeven_35 S q0 q hB hF0 hF finrankLog_3 hZImpl hO
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hJImpl := swapBound_3 hL D u arithmeticLevelSeven_35 S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity hF0 S.hPrimrecSuccEqZero finrankLog_3 hZImpl hO
  obtain ⟨η, hS⟩ : ∃ η, DepTauCardDepData D S.finsuppStrictBound u η := by
    by_cases hfull : ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u
    · exact existsHfullValuation hL D u arithmeticLevelSeven_35 S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity hF0 S.hPrimrecSuccEqZero finrankLog_3 hZImpl hO hJImpl hfull
    · exact existsLeSupMemUniv hL D u arithmeticLevelSeven_35 S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity hF0 S.hPrimrecSuccEqZero finrankLog_3 hZImpl hO hJImpl hfull
  have hsmImpl := hfullCharZero hL D u arithmeticLevelSeven_35 S q0 q hB hF0 hF finrankLog_3 hZImpl η hS hJImpl
  have hvalImpl : ∀ m : Fin 4, m ≠ 0 → S.finsuppStrictBound (galInProof_2 u η m) = dEqAdd D S.finsuppStrictBound S.δ0 u :=
    fun m hm => galIdentity_7 D u arithmeticLevelSeven_35 S.finsuppStrictBound S.δ0 η hS hZImpl hJImpl m hm
  have hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := (hL.2.1 K F D u arithmeticLevelSeven_35 S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity hF0).1
  have hg0 : ∀ m : Fin 4, m ≠ 0 → galInProof_2 u η m ≠ 0 := fun m hm h =>
    hR0Impl (by rw [← hvalImpl m hm, h, map_zero])
  have hη : η ≠ 0 := fun h => hg0 1 (by decide) (by simp [galInProof_2, h])
  have hR : ∀ d, dEqAdd D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u arithmeticLevelSeven_35 (S.w d) (S.δ d) (q d) (oneStrictBound_13 S d) (S.ap d) (hF d)).1
  have hC : ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) :=
    hL.2.2.1 K F D u arithmeticLevelSeven_35 S q0 q hB hF0 hF
  have hgV : ∀ m : Fin 4, m ≠ 0 → ∀ w : Valuation F Γ, w (galInProof_2 u η m) ≤ V w u η := by
    intro m hm w
    have hmax : w (u 0 + u m) ≤ max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [galInProof_2, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV : ∀ d, V (S.w d) u η ≤ dEqAdd D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz : NonnegativeMaxNonnegativeCondition D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨hHSHsm, hS', hsmImpl_2, hep⟩ := valuationIdentity_185 D S q u η i arithmeticLevelSeven_35 hS hsmImpl
      have hSymbol := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u arithmeticLevelSeven_35 (S.w d) (S.δ d) (q d) (oneStrictBound_13 S d) (S.ap d) (hF d)
      have hIsSymmEqMatrix :=
        hL.2.1 K F D (toFunInvFun i u) hHSHsm (S.w d) (S.δ d) (q d) (oneStrictBound_13 S d) (S.ap d) (hF d)
      have hn : pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) (toFunInvFun i u) := by rw [hSymbol]; exact hi
      have hCardLeR : dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact hIsSymmEqMatrix.2.2 hn
      rw [hCardLeR, ← (hep (S.w d)).2]
      by_cases hN : CondSuccCondition D (S.w d) (toFunInvFun i u)
      · exact maxNonnegativeBound (toFunInvFun i u) hHSHsm S η hS' d hN
          (minLePow_3 hL D (toFunInvFun i u) hHSHsm S q hF η hS' hsmImpl_2 d hN)
      · exact maxNonnegativeBound_2 (toFunInvFun i u) hHSHsm S η hS' d hn hN
    · refine (powBoundInProof_1077 u arithmeticLevelSeven_35 S η hS d).trans ?_
      unfold dEqAdd
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (galInProof_2 u η m) ≤ dEqAdd D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have equationInProof : ∀ m : Fin 4, m ≠ 0 → ∀ d, valuationIdentity_5 u S d ≤ primrecSucc (S.w d (galInProof_2 u η m)) :=
    fun m hm d => maxLeAdd u S d _ (hg0 m hm) (hR d) (by rw [S.size, hvalImpl m hm, hC])
      (hle m hm d)
  refine ⟨primrecSuccIdentity_11 u S (galInProof_2 u η 1) (equationInProof 1 (by decide)), fun hflatImpl => ?_⟩
  have subgroupZMod_3 : ∀ m : Fin 4, m ≠ 0 → ∀ d, primrecSucc (S.w d (galInProof_2 u η m)) = 0 := by
    intro m hm
    refine primrecSuccEqZero S _ fun d => ?_
    have := equationInProof m hm d
    rwa [hflatImpl d] at this
  have heqR : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (galInProof_2 u η m) = dEqAdd D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [valuationIffComap (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, hvalImpl m hm, hC], ?_⟩
    rw [subgroupZMod_3 m hm d]
    exact (hflatImpl d).ge
  have hmonicInProof : ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l) := fun d =>
    addIdentity_1052 (S.w d) u η arithmeticLevelSeven_35.eq hη arithmeticLevelSeven_35.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => notNotGeSumUnivFour u arithmeticLevelSeven_35 S η hS d (hmonicInProof d), fun _ => hmonicInProof⟩

end Arithmetic.LevelSeven
