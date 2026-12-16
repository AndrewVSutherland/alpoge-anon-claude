import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace LenNegNegIffPosTheory_2

section
theorem multiplicativeIff {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aEqB_8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a = logLeNatAbs b) (h' : primrecSucc a = primrecSucc b) : a = b :=
  le_antisymm ((multiplicativeIff ha hb).2 (.inr ⟨h, h'.ge⟩)) ((multiplicativeIff hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem primrecSuccIff {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc
    a) := by
  rw [← not_le, multiplicativeIff hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl

theorem primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  exact neg_add _ _

theorem valueEqZero_15 : logLeNatAbs 1 = 0 := by have := mulBoundInProof_5 one_ne_zero one_ne_zero; simp at this; exact this
theorem normRightCongrRight : primrecSucc 1 = 0 := by have := primrecSuccIdentity one_ne_zero one_ne_zero; simp at this; exact this
theorem subEqCard_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n h => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem primrecSuccIdentity_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n h => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem yNePrimrecSucc (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ logLeNatAbs Y = r ∧ primrecSucc Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by
      simp [logLeNatAbs], by simp [primrecSucc]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem univImage_7 (N : ℕ) (L : List F) : (univImage N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem mMemUnivImage {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem getMemUnivImage {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b
    ≠ 0) :
    a / b ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem levelSeven_2 (u : Fin 4 → F) : (LevelSeven.algebraMapIdentity u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem levelSevenMembership (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ LevelSeven.rangeEqTop
    D δ u := by
  unfold LevelSeven.rangeEqTop
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))

theorem valuationIdentityEqToFinset {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h : ∀ g ∈ LevelSeven.algebraMapIff D δ u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : valuationIdentity w u i
        = valuationIdentity v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hvImpl : maxCoordinateValuation v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (getMemUnivImage (by norm_num) (levelSevenMembership D δ u k) (levelSevenMembership D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (mMemUnivImage (by norm_num) (levelSevenMembership D δ u k))).1
  unfold valuationIdentity
  rw [hvImpl, show maxCoordinateValuation w u = w (u j) from hj, e, e]

variable {D : Derivation K F F}

theorem eqOrNeZeroLtIffLt_2 {p : ℕ} (S : DualNumberInProof p K F D) (d : S.Dir) {g h : F} (H : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g
    < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [primrecSuccIff (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)

theorem valueEqZero_106 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ
    i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)

theorem keyRoot_2 (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem yNePrimrecSucc_5 (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d'⟩) =
        logLeNatAbs (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨x, d'⟩)) → ∀ d', primrecSucc (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ logLeNatAbs (val e') = logLeNatAbs (val e) -
        l * primrecSucc (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e)) {e0} (n0 : val e0 ≠ 0) (b0Impl : b (logLeNatAbs (val e0))) :
    ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (logLeNatAbs (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then logLeNatAbs (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → m x = logLeNatAbs (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, b1Impl⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, b0Impl⟩
  rw [hm x0 d0 n1 b1Impl] at hx
  set M := logLeNatAbs (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M ∧ primrecSucc (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ b1Impl)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (primrecSucc (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < logLeNatAbs (val e') := by rw [el, (p d').2, c]; nlinarith
      have bbImpl := hb _ _ b1Impl lt.le
      exact absurd (hm e'.1 e'.2 n' bbImpl ▸ hx e'.1 ⟨e'.2, n', bbImpl⟩) (not_le.2 lt)
    · exact h
  have all := keyRoot_2 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show primrecSucc (val e) = 0 from o, show logLeNatAbs (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have starIdentitySubEqAddNeg := (top _ (all x0) d0).2.2
  exact ⟨_, n1, starIdentitySubEqAddNeg, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; aEqB_8 n n1 c (o.trans
      starIdentitySubEqAddNeg.symm)⟩

theorem primrecSuccDistinct_7 {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      logLeNatAbs ((C.S e'.1).w e'.2 g) = logLeNatAbs ((C.S e.1).w e.2 g) - l * primrecSucc ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem arithmeticLevelSeven {u : Fin 4 → F} (s : LevelSeven.SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) : LevelSeven.SubMatrixRelEqCases D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem dirInProof_4 {u : Fin 4 → F} (s : LevelSeven.SubMatrixRelEqCases D u) (hB : LevelSeven.algebraMapIdentity u ⊆ B) (x : C.V) : Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  keyRoot_2 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prodIdentity_10 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end

theorem iffAlgebraMapEqOrNe {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DualNumberInProof 2 K F D) (hS : ¬ MatrixAlgCondition u S) (d : S.Dir)
    (k : Fin 4) : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1 : ∀ c : K, S.finsuppStrictBound (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0 : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd : S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [multiplicativeIff n0 one_ne_zero] at h
    rw [multiplicativeIff nd one_ne_zero, S.size, S.const, normRightCongrRight]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2 : ∀ g, S.finsuppStrictBound g < 1 → S.w d g < 1 := fun g h => by
    simpa using eqOrNeZeroLtIffLt_2 S d (g := g) (h := 1) (by simpa using h)
  have hle : ∀ m, S.finsuppStrictBound (u m) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun m =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ m)
  have pos : ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold MatrixAlgCondition at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm : S.finsuppStrictBound (u m) = maxCoordinateValuation S.finsuppStrictBound u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1 : S.finsuppStrictBound (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1 : S.finsuppStrictBound (algebraMap K F c) ≤ 1 := by
        have := S.finsuppStrictBound.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt : S.finsuppStrictBound (u m) < S.finsuppStrictBound (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (eqOrNeZeroLtIffLt_2 S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.finsuppStrictBound (u i)
    have lt : S.finsuppStrictBound (u k) < S.finsuppStrictBound (u i) := by
      have : S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (eqOrNeZeroLtIffLt_2 S d lt))

theorem existsPushNot_5 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B)
    (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) : ∃ x, MatrixAlgCondition u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem : ∀ (δ : F → F) (m k : Fin 4), u m / u k ∈ univImageUniv_2 D δ u := fun δ m k =>
    getMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D δ u m))
      (List.mem_append_left _ (levelSevenMembership D δ u k)) (hu k)
  have conv : ∀ (w : Valuation F Γ) (m k : Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).finsuppStrictBound (u i)
  have top : ∀ x, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u := by
    intro x
    refine keyRoot_2 C (fun x => (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (iffAlgebraMapEqOrNe hu _ (hno e.1) e.2 i).1 h
    refine (iffAlgebraMapEqOrNe hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD : ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((iffAlgebraMapEqOrNe hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.atTopAlgebraMap
  apply hab
  have e : u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp

theorem primrecSuccIdentity_176 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len * primrecSucc a)
    (hb : (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len * primrecSucc b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ primrecSucc (a' * b') = -primrecSucc (a * b) ∧
      logLeNatAbs (a' * b') = logLeNatAbs (a * b) - len * primrecSucc (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h0Impl : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h0Impl
    rw [e1, e2]
    simp [primrecSucc, logLeNatAbs]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have hEdge : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' hEdge)⟩, ?_, ?_⟩
    · rw [primrecSuccIdentity na' hEdge, primrecSuccIdentity h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [mulBoundInProof_5 na' hEdge, mulBoundInProof_5 h0.1 h0.2, primrecSuccIdentity h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem primrecSuccIdentity_100 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len * primrecSucc a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ primrecSucc (a' ^ n) = -primrecSucc (a ^ n) ∧
      logLeNatAbs (a' ^ n) = logLeNatAbs (a ^ n) - len * primrecSucc (a ^ n) := by
  induction n with
  | zero => simp [normRightCongrRight, valueEqZero_15]
  | succ n ih => rw [pow_succ, pow_succ]; exact primrecSuccIdentity_176 ih ha

theorem primrecSuccIdentity_78 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len * primrecSucc a)
    (hb : (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len * primrecSucc b) (nb : b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ primrecSucc (a' / b') = -primrecSucc (a / b) ∧
      logLeNatAbs (a' / b') = logLeNatAbs (a / b) - len * primrecSucc (a / b) := by
  have hEdge : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → primrecSucc c⁻¹ = -primrecSucc c ∧ logLeNatAbs c⁻¹ = -logLeNatAbs c := fun c hc => by
    have h1 := primrecSuccIdentity (inv_ne_zero hc) hc
    have h2 := mulBoundInProof_5 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, normRightCongrRight] at h1
    rw [inv_mul_cancel₀ hc, valueEqZero_15] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ primrecSucc b'⁻¹ = -primrecSucc b⁻¹ ∧
      logLeNatAbs b'⁻¹ = logLeNatAbs b⁻¹ - len * primrecSucc b⁻¹ := by
    refine ⟨by simp [nb, hEdge], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' hEdge).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' hEdge).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact primrecSuccIdentity_176 ha hi

theorem primrecSuccIdentity_60 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ univImageUniv_2 D δ u, primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, existsFrameFlat u]) :
    primrecSucc (maxMatrix D w' δ b) = -primrecSucc (maxMatrix D w δ b) ∧
      logLeNatAbs (maxMatrix D w' δ b) = logLeNatAbs (maxMatrix D w δ b) - len * primrecSucc (maxMatrix D w δ b) := by
  have G : ∀ g ∈ univImageUniv_2 D δ u, (w g = 0 ↔ w' g = 0) ∧ primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ univImageUniv_2 D δ u := fun i =>
    mMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (getMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D δ u j))
      (List.mem_append_left _ (levelSevenMembership D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  have hB : ∀ i j, w (u i) ≤ w (u j) ↔ w' (u i) ≤ w' (u j) := fun i j => by
    rw [← not_lt, ← not_lt, hA]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hLtIrreflStrictBound : sumIdentityUnfoldEq w (u ∘ ρ) = sumIdentityUnfoldEq w' (u ∘ ρ) := by
    simp only [sumIdentityUnfoldEq, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), sumIdentityUnfoldEq w (u ∘ ρ) = u ∘ τ := by
    unfold sumIdentityUnfoldEq
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  unfold maxMatrix
  rw [← hLtIrreflStrictBound, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn : maxCoordinateValuation w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : maxCoordinateValuation w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my : ∀ c ∈ ({1 / 7, 0} : Set F), pointSubmodule_2 D δ (u ∘ τ) c ∈ univImageUniv_2 D δ u := fun c hc => by
    refine mMemUnivImage (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold maxInProof
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := primrecSuccIdentity_78 (primrecSuccIdentity_176 (primrecSuccIdentity_176 (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (primrecSuccIdentity_100 gy 4)) (primrecSuccIdentity_100 (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩

theorem lenEqPrimrecSucc {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {B : Set F}
    (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') :
    ∃ len : ℝ, 0 < len ∧ ∀ b ∈ [u, existsFrameFlat u],
      primrecSucc (maxMatrix D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -primrecSucc (maxMatrix D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) ∧
      logLeNatAbs (maxMatrix D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = logLeNatAbs (maxMatrix D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) - len * primrecSucc (maxMatrix D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact primrecSuccIdentity_60 hs _ _ _ len (fun g hg => H g hg) b hb

theorem finCasesEquivEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat (sumIdentityUnfoldEq w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sumIdentityUnfoldEq, existsFrameFlat, h1, h2, Equiv.swap_apply_def]

theorem primrecSuccNonneg_20 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (w : Valuation F Γ) (δ : F → F)
    (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ primrecSucc (w g)) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) : 0 ≤ primrecSucc (maxInProof D w δ s) := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2 : (2 : F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have hdivImpl : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, subringIdentity D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (hdivImpl i j).1).1 (hdivImpl i j).2
  have htA : tA D s ∈ R := hd _ _ (hom 0 1) hl
  have hMvPolynomialLeMax : mvPolynomialInProof_56 D δ s ∈ R := by
    have a := hdivImpl 0 1
    have b := hdivImpl 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc : ∀ c : F, c ∈ R → pointSubmodule_2 D δ s c ∈ R := fun c hc' => by
    have b := hdivImpl 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) hMvPolynomialLeMax)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold maxInProof
  rw [show maxCoordinateValuation w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2

theorem primrecSuccBound_17 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B) (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ) (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hEZ : PrimrecSuccMaxCondition) (x : C.V) (d : (C.S
        x).Dir)
    (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e') : ∀ b ∈ [u, existsFrameFlat u], 0 ≤ primrecSucc (maxMatrix D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = existsFrameFlat u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist : ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [existsFrameFlat]⟩, ⟨3, by simp [existsFrameFlat]⟩, ⟨0, by simp [existsFrameFlat]⟩,
          ⟨1, by simp [existsFrameFlat]⟩]
    have hLtIrreflStrictBound : ∀ i, ∃ k, sumIdentityUnfoldEq ((C.S x).w d) b i = u k := fun i => by
      simp only [sumIdentityUnfoldEq, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := hLtIrreflStrictBound 1
    obtain ⟨c, hc⟩ := hLtIrreflStrictBound 3
    have hl : lam D (sumIdentityUnfoldEq ((C.S x).w d) b) = subringIdentity D (u a / u c) := by unfold lam; rw [ha, hc]
    refine primrecSuccNonneg_20 R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := hLtIrreflStrictBound i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := hEZ K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold maxMatrix
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [finCasesEquivEq_2]; exact (h2 _ (by simp)).2.1

theorem valueNeZero_553 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem primrecSuccEqZero_130 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (g : F) (a : Fin 4 → F) : primrecSucc (S.finsuppStrictBound g / maxCoordinateValuation S.finsuppStrictBound a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.finsuppStrictBound (a i)
  unfold maxCoordinateValuation
  rw [hi, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _

theorem primrecSuccEqZero_105 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) : primrecSucc (matrixInProof_43 D S.finsuppStrictBound S.δ0 u) = 0 := by
  unfold matrixInProof_43
  rcases max_choice (maxMatrix D S.finsuppStrictBound S.δ0 u) (maxMatrix D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) with h | h <;> rw [h] <;>
    · unfold maxMatrix maxInProof; exact primrecSuccEqZero_130 S _ _

theorem maxBound_97 {a Y : Γ} (ha : a ≠ 0) : logLeNatAbs a ≤ logLeNatAbs (max a Y) := by
  have hm : max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (multiplicativeIff ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le

theorem primrecSuccConstEq_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u)
    (y z : C.V) : (C.S y).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2 := by
  have h2 := valueNeZero_553 (K := K) (F := F)
  have hc : ∀ x d, primrecSucc ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine keyRoot_2 C (fun x => (C.S x).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ univImageUniv_2 D ((C.S e.1).δ e.2) u := by
    unfold univImageUniv_2
    exact mMemUnivImage (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.rangeEqTop; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := primrecSuccDistinct_7 C he hm n
  rw [← h]
  refine aEqB_8 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).hPrimrecSuccEqZero, (C.S _).hPrimrecSuccEqZero])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp


theorem mulNeZeroPowNeZero_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B) (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ) (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) (hEZ : PrimrecSuccMaxCondition) (x : C.V)
    (hx : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u) : MatrixCondition_34 u (C.S x) Θ := by
  have h2 := valueNeZero_553 (K := K) (F := F)
  have hw := primrecSuccConstEq_2 C
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hT0Impl : (C.S x).finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have submoduleMatrix_214 : ∀ y, (C.S y).finsuppStrictBound 2 ^ 4 * Θ ^ 2 = (C.S x).finsuppStrictBound 2 ^ 4 * Θ ^ 2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := existsPushNot_5 hs hB C
  have symplecticGroupInProof_18 : (C.S x).finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
    (submoduleMatrix_214 z).symm.le.trans (((hClosedBallMembership_2 K F D u hs (C.S z) L Θ (hN z) (hZImpl z)).1 hz).trans (hx z))
  have hM0Impl : matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 hT0Impl).trans_le symplecticGroupInProof_18).ne'
  have hOrderOfEqP := primrecSuccEqZero_105 (C.S x) u
  have key : ∀ y, ∃ Y : Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, existsFrameFlat u],
      logLeNatAbs (max (maxMatrix D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ logLeNatAbs (matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, hY0Impl, -, hDetIdentity_4, hY⟩ := (hClosedBallMembership_2 K F D u hs (C.S y) L Θ (hN y) (hZImpl y)).2
    refine ⟨Y, hY0Impl, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb : maxMatrix D (C.S y).finsuppStrictBound (C.S y).δ0 b ≤ matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle : max (maxMatrix D (C.S y).finsuppStrictBound (C.S y).δ0 b) Y ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (hDetIdentity_4.le.trans (max_le (hx y) ((submoduleMatrix_214 y).le.trans symplecticGroupInProof_18)))
    have hm0 : max (maxMatrix D (C.S y).finsuppStrictBound (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 hY0Impl).trans_le (le_max_right _ _)).ne'
    rcases (multiplicativeIff hm0 hM0Impl).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨symplecticGroupInProof_18, fun d => ?_⟩
  have hb : ∀ b ∈ [u, existsFrameFlat u],
      maxMatrix D ((C.S x).w d) ((C.S x).δ d) b ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha : maxMatrix D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (maxBound_97 (Y := Y) ha).trans (hY d b hb)
    rcases (primrecSuccIff hM0Impl ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [hOrderOfEqP] at ho
    by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', heImpl⟩ := he
      obtain ⟨len, hlen, hB'⟩ := lenEqPrimrecSucc hs C ⟨x, d⟩ e' heImpl
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : maxMatrix D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show primrecSucc (0 : Γ) = 0 by simp [primrecSucc]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have l2Impl := (maxBound_97 (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr : ((primrecSucc (maxMatrix D ((C.S x).w d) ((C.S x).δ d) b) : ℤ) : ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (primrecSuccBound_17 hs hu hB C hN hZImpl hEZ x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (existsFrameFlat u) (by simp))

theorem maxMatrixIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : ∃ g, maxMatrix D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (sumIdentityUnfoldEq w b i)
  unfold maxMatrix maxInProof
  refine ⟨sumIdentityUnfoldEq w b 0 * sumIdentityUnfoldEq w b 1 * pointSubmodule_2 D δ (sumIdentityUnfoldEq w b)
    (if w (sumIdentityUnfoldEq w b 0) < w (sumIdentityUnfoldEq w b 1) then 1 / 7 else 0) ^ 4 / sumIdentityUnfoldEq w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold maxCoordinateValuation
  rw [hj]

theorem maxMatrixNeZero_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h : maxMatrix D w δ b ≠ 0) :
    maxMatrix D w' δ b ≠ 0 := by
  have hs : sumIdentityUnfoldEq w b = sumIdentityUnfoldEq w' b := by unfold sumIdentityUnfoldEq; simp only [hc 1 0, hc 3 2]
  obtain ⟨mvPolynomialInProof, e0⟩ : ∃ k, sumIdentityUnfoldEq w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨k1Impl, e1⟩ : ∃ k, sumIdentityUnfoldEq w' b 1 = b k := ⟨_, rfl⟩
  unfold maxMatrix maxInProof at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc mvPolynomialInProof k1Impl] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold maxCoordinateValuation
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (sumIdentityUnfoldEq w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb mvPolynomialInProof

theorem matrixIdentity_1251 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u)
    (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B)
    (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ} (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ)
    (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) (edgeInProof_8 : MaxMatrixMatrixCondition) (hEZ : PrimrecSuccMaxCondition)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (hx : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u)
    (hnm : ¬ MatrixAlgCondition u (C.S e.1)) :
    matrixInProof_43 D (C.S e'.1).finsuppStrictBound (C.S e'.1).δ0 u = matrixInProof_43 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u with hM
  have hT := mulNeZeroPowNeZero_4 hs hu hB C hN hZImpl hClosedBallMembership_2 hEZ x hx
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hw2Impl : ∀ w : Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hFieldTermLeMul : (C.S x).finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have hM0Impl : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (hw2Impl _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ hFieldTermLeMul) zero_le')
  have fromBlocksEqCardIdentity : ∀ z : C.V, ∀ b, primrecSucc (maxMatrix D (C.S z).finsuppStrictBound (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := maxMatrixIdentity_2 D (C.S z).finsuppStrictBound (C.S z).δ0 b
    rw [hg]
    exact (C.S z).hPrimrecSuccEqZero g
  obtain ⟨b, hbmImpl, hb⟩ : ∃ b ∈ [u, existsFrameFlat u], maxMatrix D (C.S x).finsuppStrictBound (C.S x).δ0 b = M := by
    rcases max_choice (maxMatrix D (C.S x).finsuppStrictBound (C.S x).δ0 u) (maxMatrix D (C.S x).finsuppStrictBound (C.S x).δ0 (existsFrameFlat u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, matrixInProof_43]; exact h.symm⟩
    · exact ⟨existsFrameFlat u, by simp, by simp only [hM, matrixInProof_43]; exact h.symm⟩
  have hMod : primrecSucc M = 0 := hb ▸ fromBlocksEqCardIdentity x b
  have hflatImpl := edgeInProof_8 K F D u hs (C.S x) L Θ (hN x) (hZImpl x) hT hnm b hbmImpl hb d
  obtain ⟨len, -, hBe⟩ := lenEqPrimrecSucc hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨hPrimrecSuccEqZero_8, hAckMembershipIdentity_2⟩ := hBe b hbmImpl
  dsimp only at hPrimrecSuccEqZero_8 hAckMembershipIdentity_2
  rw [hflatImpl, hMod] at hPrimrecSuccEqZero_8 hAckMembershipIdentity_2
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at hPrimrecSuccEqZero_8 hAckMembershipIdentity_2
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have hLe_2 : (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmImpl
    rcases hbmImpl with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have complexInProof_10 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ univImageUniv_2 D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact getMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D _ u k'))
      (List.mem_append_left _ (levelSevenMembership D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using complexInProof_10 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using complexInProof_10 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : maxMatrix D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← hLe_2]
    exact maxMatrixNeZero_2 D _ complexInProof_10 hcmp (hflatImpl ▸ hM0Impl)
  have h2InProof_5 : (C.S y).finsuppStrictBound 2 = (C.S x).finsuppStrictBound 2 := by
    have hMulLtN : (2 : F) ∈ univImageUniv_2 D ((C.S x).δ d) u :=
      mMemUnivImage (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.rangeEqTop; simp))
    obtain ⟨-, hl2Impl, -⟩ := hg 2 hMulLtN
    dsimp only at hl2Impl
    have hc : ∀ z (ddImpl : (C.S z).Dir), primrecSucc ((C.S z).w ddImpl 2) = 0 := fun z ddImpl => by
      have := (C.S z).const ddImpl 2
      rwa [map_ofNat] at this
    rw [hc] at hl2Impl
    simp only [Int.cast_zero, mul_zero, sub_zero] at hl2Impl
    apply aEqB_8 (hw2Impl _) (hw2Impl _)
    · rw [← (C.S y).size d' 2, hl2Impl, (C.S x).size d 2]
    · rw [(C.S y).hPrimrecSuccEqZero, (C.S x).hPrimrecSuccEqZero]
  obtain ⟨-, Y, hY0Impl, hEdge_8, hDetIdentity_4, hEdge_10⟩ := hClosedBallMembership_2 K F D u hs (C.S y) L Θ (hN y) (hZImpl y)
  have hYLeMax : Y < M := lt_of_lt_of_le hDetIdentity_4 (max_le (hx y) (by rw [h2InProof_5]; exact hFieldTermLeMul))
  have hResIdentity_3 : logLeNatAbs Y < logLeNatAbs M := by
    rcases (primrecSuccIff hY0Impl hM0Impl).1 hYLeMax with h | ⟨-, h⟩
    · exact h
    · rw [hMod, hEdge_8] at h
      exact absurd h (lt_irrefl _)
  have hMaxEqLeTrans_2 : max (maxMatrix D ((C.S y).w d') ((C.S y).δ d') b) Y =
      maxMatrix D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((primrecSuccIff hY0Impl hne').2 (.inl (hAckMembershipIdentity_2 ▸ hResIdentity_3))).le
  have hy := hEdge_10 d' b hbmImpl
  rw [hMaxEqLeTrans_2, hAckMembershipIdentity_2] at hy
  have hy0 : Y < maxMatrix D (C.S y).finsuppStrictBound (C.S y).δ0 b := by
    rcases lt_or_ge Y (maxMatrix D (C.S y).finsuppStrictBound (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq : maxMatrix D (C.S y).finsuppStrictBound (C.S y).δ0 b = M :=
    aEqB_8 (zero_le'.trans_lt hy0).ne' hM0Impl hy.symm (by rw [fromBlocksEqCardIdentity, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmImpl
  rcases hbmImpl with h | h <;> rw [h] <;> unfold matrixInProof_43
  exacts [le_max_left _ _, le_max_right _ _]

theorem matrixBound_275 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B) (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ) (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) (edgeInProof_8 : MaxMatrixMatrixCondition) (hEZ :
        PrimrecSuccMaxCondition) :
    ∃ x, MatrixAlgCondition u (C.S x) ∧ ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ : Set C.V)
    (fun y => matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra hNeInProof
  simp only [not_exists, not_and, not_forall, not_le] at hNeInProof
  have step : ∀ e e', C.Edge e e' →
      matrixInProof_43 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u = matrixInProof_43 D (C.S x0).finsuppStrictBound (C.S x0).δ0 u →
      matrixInProof_43 D (C.S e'.1).finsuppStrictBound (C.S e'.1).δ0 u = matrixInProof_43 D (C.S x0).finsuppStrictBound (C.S x0).δ0 u := by
    intro e e' he h
    have hx : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm : ¬ MatrixAlgCondition u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := hNeInProof _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [matrixIdentity_1251 hs hu hB C hN hZImpl hClosedBallMembership_2 edgeInProof_8 hEZ e e' he hx hnm, h]
  obtain ⟨inlInProof, hm⟩ := existsPushNot_5 hs hB C
  have hallImpl := keyRoot_2 C (fun y => matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u =
    matrixInProof_43 D (C.S x0).finsuppStrictBound (C.S x0).δ0 u) step rfl inlInProof
  obtain ⟨y, hy⟩ := hNeInProof inlInProof hm
  exact absurd (hallImpl ▸ hx0 y trivial) (not_le.2 hy)

theorem memConsMemSingletonEq {F : Type} {u b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) (i : Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

theorem addIdentity_842 {F : Type} [Field F] {u b : Fin 4 → F} (hsum : ∑ i, u i = 0)
    (hb : b ∈ [u, existsFrameFlat u]) (w : Valuation F Γ) :
    w (b 0 + b 1) = w (u 0 + u 1) ∧ w (b 2 + b 3) = w (u 0 + u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩

theorem ltOfLeOfNeValuationLt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hle : ∀ i, w (a i) ≤ N) (hex : ∃ i, w (a i) = N) (h01Impl : w (a 0 + a 1) < N)
    (h23 : w (a 2 + a 3) < N) (h : w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0 : w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd h01Impl (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd h01Impl (by rw [this, e]; exact lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  have hi' : w (a 2) = N ∨ w (a 3) = N := by
    fin_cases i
    exacts [absurd hi (ne_of_lt h0.1), absurd hi (ne_of_lt h0.2), .inl hi, .inr hi]
  rcases hi' with hi | hi
  · refine ⟨h0.1, h0.2, hi, le_antisymm (hle 3) (not_lt.1 fun c => ?_)⟩
    have := Valuation.map_add_eq_of_lt_left w (show w (a 3) < w (a 2) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
  · refine ⟨h0.1, h0.2, le_antisymm (hle 2) (not_lt.1 fun c => ?_), hi⟩
    have := Valuation.map_add_eq_of_lt_right w (show w (a 2) < w (a 3) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)

theorem leSupMemUnivLt_2 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hsum : ∑ i, u i = 0) (hb : b ∈ [u, existsFrameFlat u]) (h01Impl : w (u 0 + u 1) < maxCoordinateValuation w u)
    (h : w (b 0) < maxCoordinateValuation w u ∨ w (b 1) < maxCoordinateValuation w u) :
    w (b 0) < maxCoordinateValuation w u ∧ w (b 1) < maxCoordinateValuation w u ∧ w (b 2) = maxCoordinateValuation w u ∧ w (b 3) = maxCoordinateValuation w u := by
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨invPosCastPosLt, hNonnegativeEqLeMaxRight⟩ := addIdentity_842 hsum hb w
  obtain ⟨k, hk⟩ := (memConsMemSingletonEq hb j).2
  exact ltOfLeOfNeValuationLt w b _
    (fun i => by obtain ⟨l, hl⟩ := (memConsMemSingletonEq hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [invPosCastPosLt]; exact h01Impl) (by rw [hNonnegativeEqLeMaxRight]; exact h01Impl) h

theorem notSumUnivFourLinearCombination {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (h01Impl : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    (h : (S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u) ∨
      (S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u)) : ¬ MatrixAlgCondition u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]; exact h01Impl
  have h10Impl : S.finsuppStrictBound (u 1 + u 0) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact h01Impl
  have h32 : S.finsuppStrictBound (u 3 + u 2) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact h23
  have hNeInProof : ∀ k, u k ≠ 0 := hs.ne
  have pos : 0 < S.finsuppStrictBound (u i) := zero_lt_iff.2 ((map_ne_zero S.finsuppStrictBound).2 (hNeInProof i))
  have no : S.finsuppStrictBound (u i) < maxCoordinateValuation S.finsuppStrictBound u → False := fun c => (ne_of_lt c) hi
  have c0 : S.finsuppStrictBound (u j) < maxCoordinateValuation S.finsuppStrictBound u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1 : j = i → False := fun c => hj 1 (by
    rw [c, div_self (hNeInProof i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2 : S.finsuppStrictBound (u j + u i) < maxCoordinateValuation S.finsuppStrictBound u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (hNeInProof i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨analyticAtInProof, l1⟩ | ⟨l2Impl, expLeNorm⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no analyticAtInProof
        | exact no l1
        | exact c0 analyticAtInProof
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no l2Impl
        | exact no expLeNorm
        | exact c0 l2Impl
        | exact c0 expLeNorm
        | exact c2 h01Impl
        | exact c2 h10Impl

theorem leSupMemUnivEq_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (h01Impl : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    (hM : MatrixAlgCondition u S) (k : Fin 4) : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hu : u ∈ [u, existsFrameFlat u] := List.mem_cons_self ..
  have ha : existsFrameFlat u ∈ [u, existsFrameFlat u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply notSumUnivFourLinearCombination hs S h01Impl _ hM
  fin_cases k
  · have r := leSupMemUnivLt_2 S.finsuppStrictBound hs.eq hu h01Impl (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := leSupMemUnivLt_2 S.finsuppStrictBound hs.eq hu h01Impl (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := leSupMemUnivLt_2 S.finsuppStrictBound hs.eq ha h01Impl (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := leSupMemUnivLt_2 S.finsuppStrictBound hs.eq ha h01Impl (.inr lt); exact .inr ⟨r.1, r.2.1⟩

theorem notLeSupMemUniv {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (h01Impl : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) (hlt : S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 3)) :
    ¬ MatrixAlgCondition u S ∧ S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
  have hle3 : S.finsuppStrictBound (b 3) ≤ maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨l, hl⟩ := (memConsMemSingletonEq hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ l)
  obtain ⟨tendstoGtAtTop, r1, r2, addBound⟩ :=
    leSupMemUnivLt_2 S.finsuppStrictBound hs.eq hb h01Impl (.inr (lt_of_lt_of_le hlt hle3))
  refine ⟨notSumUnivFourLinearCombination hs S h01Impl ?_, r2.trans addBound.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨tendstoGtAtTop, r1⟩
  · rw [List.mem_singleton.1 h] at tendstoGtAtTop r1; exact .inr ⟨tendstoGtAtTop, r1⟩

theorem primrecSuccEqZero_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (δ : F → F) (a : Fin 4 → F) : primrecSucc (maxInProof D S.finsuppStrictBound δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.finsuppStrictBound (a i)
  unfold maxInProof
  rw [show maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) from hk, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _

theorem primrecSuccEqZero_20 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (δ : F → F) (u : Fin 4 → F) : primrecSucc (matrixInProof_43 D S.finsuppStrictBound δ u) = 0 := by
  unfold matrixInProof_43 maxMatrix
  rcases max_choice (maxInProof D S.finsuppStrictBound δ (sumIdentityUnfoldEq S.finsuppStrictBound u)) (maxInProof D S.finsuppStrictBound δ (sumIdentityUnfoldEq S.finsuppStrictBound (existsFrameFlat u))) with h | h <;>
    rw [h] <;> exact primrecSuccEqZero_18 S δ _

theorem maxMatrixLeMatrix {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) :
    maxMatrix D w δ b ≤ matrixInProof_43 D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _

theorem algebraMapMapOfNatEq_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine aEqB_8 ((map_ne_zero _).2 hNeInProof) ((map_ne_zero _).2 hNeInProof) (S.size d 2) ?_
  rw [S.hPrimrecSuccEqZero, h2]; exact S.const d 2

theorem primrecSuccIdentity_213 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} (ha : a ≠ 0)
    (hc : c ≠ 0) : primrecSucc (w (a / c)) = primrecSucc (w a) - primrecSucc (w c) := by
  have h := primrecSuccIdentity (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega

theorem memAppendLeftMem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (k l : Fin 4) : u k / u l ∈ univImageUniv_2 D δ u :=
  getMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D δ u k))
    (List.mem_append_left _ (levelSevenMembership D δ u l)) (hu l)

theorem iffLenEdge {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) (hu : ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (k l : Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (memAppendLeftMem_2 D _ hu l k)).2.2
  have p : ∀ v : Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]

theorem unfoldEqInProof_56 {F : Type} [Field F] (w w' : Valuation F Γ) (b : Fin 4 → F)
    (h : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))) : sumIdentityUnfoldEq w b = sumIdentityUnfoldEq w' b := by
  unfold sumIdentityUnfoldEq; simp only [h 1 0, h 3 2]

theorem unfoldEquivLt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sumIdentityUnfoldEq w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    sumIdentityUnfoldEq w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    sumIdentityUnfoldEq w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold sumIdentityUnfoldEq
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem finCasesEquivEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat (sumIdentityUnfoldEq w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sumIdentityUnfoldEq, existsFrameFlat, h1, h2, Equiv.swap_apply_def]

theorem valueNeZero_621 (K : Type) {F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero

theorem lenEdgeEq_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).finsuppStrictBound 2 = (C.S e.1).finsuppStrictBound 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (mMemUnivImage (by norm_num) (List.mem_append_left _
      (by unfold LevelSeven.rangeEqTop; simp)))).2.1
  have o : ∀ (S : DualNumberInProof 2 K F D) d, primrecSucc (S.w d 2) = 0 := fun S d => by
    rw [algebraMapMapOfNatEq_3]; exact S.hPrimrecSuccEqZero 2
  have n : ∀ (S : DualNumberInProof 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (valueNeZero_621 K)
  rw [← algebraMapMapOfNatEq_3 (C.S e'.1) e'.2, ← algebraMapMapOfNatEq_3 (C.S e.1) e.2]
  exact aEqB_8 (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])

theorem maxMatrixNeZero_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hEMembership : ∀ i, ∃ k, b i = u k) (hcmp : ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h : maxMatrix D w δ b ≠ 0) : maxMatrix D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := hEMembership i; obtain ⟨l, hl⟩ := hEMembership j; rw [hk, hl]; exact hcmp k l
  have haE : ∀ i, ∃ k, sumIdentityUnfoldEq w' b i = u k := fun i => by unfold sumIdentityUnfoldEq; exact hEMembership _
  have ha' : ∀ i j, (w (sumIdentityUnfoldEq w' b i) < w (sumIdentityUnfoldEq w' b j) ↔ w' (sumIdentityUnfoldEq w' b i) < w' (sumIdentityUnfoldEq w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := haE i; obtain ⟨l, hl⟩ := haE j; rw [hk, hl]; exact hcmp k l
  have ha0 : ∀ i, sumIdentityUnfoldEq w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := haE i; rw [hk]; exact hu k
  unfold maxMatrix maxInProof at h ⊢
  rw [unfoldEqInProof_56 w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (sumIdentityUnfoldEq w' b i)) (Finset.mem_univ 0))).ne'

theorem maxMatrixEqM {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) {L Θ :
        Γ}
    (S : DualNumberInProof 2 K F D) (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) {M : Γ} (hM0Impl : M ≠ 0)
    (hMod : primrecSucc M = 0) (hFieldTermLeMul : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ M) (hyyImpl : matrixInProof_43 D S.finsuppStrictBound S.δ0 u ≤ M)
    {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) (d : S.Dir) (hd : maxMatrix D (S.w d) (S.δ d) b = M) :
    maxMatrix D S.finsuppStrictBound S.δ0 b = M := by
  obtain ⟨-, Y, hY0Impl, hEdge_8, hDetIdentity_4, hEdge_10⟩ := hClosedBallMembership_2 K F D u hs S L Θ hN hZImpl
  have hYLeMax : Y < M := lt_of_lt_of_le hDetIdentity_4 (max_le hyyImpl hFieldTermLeMul)
  have hResIdentity_3 : logLeNatAbs Y < logLeNatAbs M := by
    rcases (primrecSuccIff hY0Impl hM0Impl).1 hYLeMax with h | h
    · exact h
    · rw [hMod, hEdge_8] at h; exact absurd h.2 (lt_irrefl _)
  have e := hEdge_10 d b hb
  rw [hd, max_eq_left hYLeMax.le] at e
  have hz : primrecSucc (maxMatrix D S.finsuppStrictBound S.δ0 b) = 0 := primrecSuccEqZero_18 S S.δ0 _
  rcases le_or_gt (maxMatrix D S.finsuppStrictBound S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact aEqB_8 (lt_of_le_of_lt zero_le c).ne' hM0Impl e.symm (by rw [hz, hMod])

theorem primrecSuccNeZero_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u)
    (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ : Γ} (hEZ : PrimrecSuccMaxCondition) (S : DualNumberInProof 2 K F D)
    (hN : PrimrecSuccOneCondition u S L Θ) (d : S.Dir) (q : F → F) (hend : ValuationPlaceCondition S q (univImageUniv_2 D (S.δ d) u) d)
    {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) (hpos : 0 < primrecSucc (S.w d (b 1 / b 3)))
    (hlg : logLeNatAbs (S.w d (b 2)) = logLeNatAbs (S.w d (b 3))) :
    primrecSucc (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1)) ≠ 0 := by
  have hb0Impl : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (memConsMemSingletonEq hb i).1; rw [hk]; exact hs.ne k
  have hmem : sumIdentityUnfoldEq (S.w d) b ∈ [sumIdentityUnfoldEq (S.w d) u, existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, finCasesEquivEq]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((hEZ K F D u hs S L Θ hN hu d q hend) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := unfoldEquivLt (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have oneBound : primrecSucc (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ primrecSucc (S.w d (b 3)) := by
    split_ifs with h
    · rcases (primrecSuccIff ((map_ne_zero _).2 (hb0Impl 3)) ((map_ne_zero _).2 (hb0Impl 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have toNNRealSubmodule : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact hb0Impl _
  generalize hc3 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = c3Impl at h13 oneBound toNNRealSubmodule
  rw [primrecSuccIdentity_213 _ (hb0Impl 1) (hb0Impl 3)] at hpos
  by_cases h01Impl : S.w d (b 1) < S.w d (b 0)
  · rw [if_pos h01Impl, if_pos h01Impl, primrecSuccIdentity_213 _ (hb0Impl 1) (hb0Impl 0)]
    rw [if_pos h01Impl, primrecSuccIdentity_213 _ (hb0Impl 0) toNNRealSubmodule] at h13
    omega
  · rw [if_neg h01Impl, primrecSuccIdentity_213 _ (hb0Impl 1) toNNRealSubmodule] at h13
    omega

theorem edgeEqMatrix {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B) (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ) (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) (edgeInProof_8 : MaxMatrixMatrixCondition) (hEZ :
        PrimrecSuccMaxCondition) (x : C.V) (hM : MatrixAlgCondition u (C.S x))
    (hx : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, existsFrameFlat u]) (d : (C.S x).Dir)
    (hlt : (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya : maxMatrix D ((C.S x).w d) ((C.S x).δ d) b = matrixInProof_43 D
        (C.S x).finsuppStrictBound (C.S x).δ0 u) :
    ∃ (y : C.V) (d' : (C.S y).Dir), ValuationPlaceCondition (C.S y) (C.q y d') (univImageUniv_2 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      maxMatrix D ((C.S y).w d') ((C.S y).δ d') b = matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u ∧
      (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ maxMatrix D ((C.S y).w d') ((C.S y).δ d') b ∧ primrecSucc (maxMatrix D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      primrecSucc ((C.S y).w d' (sumIdentityUnfoldEq ((C.S y).w d') b 0 / sumIdentityUnfoldEq ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0 : ∀ i, u i ≠ 0 := hs.ne
  have hEMembership := memConsMemSingletonEq hb
  have hb0Impl : ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (hEMembership i).1; rw [hk]; exact hu0 k
  have hg : ∀ δ, b 1 / b 3 ∈ univImageUniv_2 D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (hEMembership 1).1; obtain ⟨l, hl⟩ := (hEMembership 3).1
    rw [hk, hl]; exact memAppendLeftMem_2 D δ hu0 k l
  have hgne : b 1 / b 3 ≠ 0 := div_ne_zero (hb0Impl 1) (hb0Impl 3)
  have hOne : ∀ y, (C.S y).finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation (C.S y).finsuppStrictBound u := fun y => (hN y).2.2.2.2.2.1.2.1
  have hEvalGtInl := mulNeZeroPowNeZero_4 hs hu hB C hN hZImpl hClosedBallMembership_2 hEZ x hx
  set M := matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u with hMdefImpl
  have hPowDistinct_3 : (C.S x).finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (valueNeZero_621 K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have hM0Impl : M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hPowDistinct_3) hEvalGtInl.1).ne'
  have hMod : primrecSucc M = 0 := primrecSuccEqZero_20 _ _ _
  have hTop : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u = M → MatrixCondition_34 u (C.S y) Θ := fun y hy =>
    mulNeZeroPowNeZero_4 hs hu hB C hN hZImpl hClosedBallMembership_2 hEZ y (fun z => (hx z).trans hy.ge)
  have key : ∀ n : ℕ, ∀ (y : C.V) (e : (C.S y).Dir),
      {z | logLeNatAbs ((C.S z).finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3))}.ncard < n →
      matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u = M → logLeNatAbs ((C.S y).finsuppStrictBound (b 2)) = logLeNatAbs ((C.S y).finsuppStrictBound (b 3)) →
      maxMatrix D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < primrecSucc ((C.S y).w e (b 1 / b 3)) →
      logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3)) ≤ 0 →
      ∃ (y : C.V) (d' : (C.S y).Dir), ValuationPlaceCondition (C.S y) (C.q y d') (univImageUniv_2 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        maxMatrix D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ maxMatrix D ((C.S y).w d') ((C.S y).δ d') b ∧
        primrecSucc (maxMatrix D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        primrecSucc ((C.S y).w d' (sumIdentityUnfoldEq ((C.S y).w d') b 0 / sumIdentityUnfoldEq ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn hyyImpl hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | hNLtE
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨hPrimrecSuccEqZero_8, hAckMembershipIdentity_2, -⟩ := hT _ (hg _)
        dsimp only at hδ hPrimrecSuccEqZero_8 hAckMembershipIdentity_2
        have hPrimrecSuccIdentity_62 : (0 : ℝ) < primrecSucc ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt : logLeNatAbs ((C.S y').finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, hAckMembershipIdentity_2]
          have := mul_pos hlen hPrimrecSuccIdentity_62
          linarith
        have hlt1 : (C.S y').finsuppStrictBound (b 1 / b 3) < 1 :=
          (primrecSuccIff ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [valueEqZero_15]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (hb0Impl 3)))] at hlt1
        obtain ⟨dirInProof_17, h23⟩ := notLeSupMemUniv hs (C.S y') (hOne y') hb hlt1
        have hMaxMatrixIdentity : maxMatrix D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := lenEqPrimrecSucc hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨oneMemPow, l1⟩ := hB' b hb
          dsimp only at oneMemPow l1
          rw [hya] at oneMemPow l1
          have ne : maxMatrix D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact maxMatrixNeZero_3 D _ _ _ hu0 (fun i => (hEMembership i).1)
              (fun k l => iffLenEdge C hu0 he k l) (by rw [hya]; exact hM0Impl)
          exact aEqB_8 ne hM0Impl (by rw [l1, hMod]; simp) (by rw [oneMemPow, hMod]; simp)
        have hLogBound_75 : (C.S y').finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ M := by
          rw [lenEdgeEq_3 C he]; exact (hTop y hyyImpl).1.trans hyyImpl.le
        have hAlgebraMapDistinct_6 := maxMatrixEqM hs hClosedBallMembership_2 (C.S y') (hN y') (hZImpl y') hM0Impl hMod hLogBound_75
          (hx y') hb d' hMaxMatrixIdentity
        have hyy' : matrixInProof_43 D (C.S y').finsuppStrictBound (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq hAlgebraMapDistinct_6.symm).trans (maxMatrixLeMatrix _ _ hb))
        have hflatImpl := edgeInProof_8 K F D u hs (C.S y') L Θ (hN y') (hZImpl y') (hTop y' hyy') dirInProof_17 b hb
          (hAlgebraMapDistinct_6.trans hyy'.symm)
        obtain ⟨d'', hMulDvdMulIffLeftIdentity⟩ : ∃ d'', 0 < primrecSucc ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra hContradiction_2
          have hcon : ∀ d, primrecSucc ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => hContradiction_2 ⟨d, h⟩
          have z := valueEqZero_106 (f := fun d => -primrecSucc ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub : {z | logLeNatAbs ((C.S z).finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y').finsuppStrictBound (b 1 / b 3))} ⊂
            {z | logLeNatAbs ((C.S z).finsuppStrictBound (b 1 / b 3)) < logLeNatAbs ((C.S y).finsuppStrictBound (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (logLeNatAbs ((C.S y').finsuppStrictBound (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg logLeNatAbs h23) ((hflatImpl d'').trans hyy') hMulDvdMulIffLeftIdentity (by linarith)
      rcases C.kinds y e with hEImpl | transcendentalAlgebraMap_9 | hend
      · exact absurd hEImpl hNLtE
      ·
        exfalso
        obtain ⟨R, hR, hR2Impl⟩ := transcendentalAlgebraMap_9
        have hB1 : ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (hEMembership i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1 : b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have prodEqMul : b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have oneMemPow := (hR2Impl _ m1).2.2.2
        have powBoundInProof := (hR2Impl _ prodEqMul).2.2.2
        rw [primrecSuccIdentity_213 _ (hb0Impl 1) (hb0Impl 3)] at oneMemPow hpos
        rw [primrecSuccIdentity_213 _ (hb0Impl 3) (hb0Impl 1)] at powBoundInProof
        omega
      ·
        refine ⟨y, e, hend, hNLtE, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, algebraMapMapOfNatEq_3]; exact (hTop y hyyImpl).1.trans hyyImpl.le
        · exact primrecSuccNeZero_3 hs hu hEZ (C.S y) (hN y) e (C.q y e) hend hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have hfull := leSupMemUnivEq_11 hs (C.S x) (hOne x) hM
  have hEdge_5 : ∀ i, (C.S x).finsuppStrictBound (b i) = maxCoordinateValuation (C.S x).finsuppStrictBound u := fun i => by
    obtain ⟨k, hk⟩ := (hEMembership i).1; rw [hk]; exact hfull k
  have hSizeIdentity_5 : ∀ i, logLeNatAbs ((C.S x).w d (b i)) = logLeNatAbs ((C.S x).finsuppStrictBound (b 3)) := fun i => by
    rw [(C.S x).size, hEdge_5, hEdge_5]
  have hPrimrecSuccEqBy_6 : 0 < primrecSucc ((C.S x).w d (b 1 / b 3)) := by
    rw [primrecSuccIdentity_213 _ (hb0Impl 1) (hb0Impl 3)]
    rcases (primrecSuccIff ((map_ne_zero _).2 (hb0Impl 1)) ((map_ne_zero _).2 (hb0Impl 3))).1 hlt with h | h
    · rw [hSizeIdentity_5 1, hSizeIdentity_5 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx : logLeNatAbs ((C.S x).finsuppStrictBound (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, hEdge_5, hEdge_5,
      div_self (by rw [← hEdge_5 3]; exact (map_ne_zero _).2 (hb0Impl 3)), valueEqZero_15])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [hEdge_5, hEdge_5]) hya hPrimrecSuccEqBy_6 hPx

namespace LenNegNegIffPosTheory

theorem finCasesEquivEq_4 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat (sumIdentityUnfoldEq w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sumIdentityUnfoldEq, existsFrameFlat, h1, h2, Equiv.swap_apply_def]

theorem compApplyPermEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, sumIdentityUnfoldEq w b i = b j) ∧ ∃ j, sumIdentityUnfoldEq w b j = b i := by
  simp only [sumIdentityUnfoldEq, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem aLtOne_6 {a : Γ} (h : logLeNatAbs a < 0) : a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (primrecSuccIff ha one_ne_zero).2 (.inl (by rw [valueEqZero_15]; exact h))

theorem oneLeA_4 {a : Γ} (ha : a ≠ 0) (hl : 0 ≤ logLeNatAbs a) (ho : primrecSucc a = 0) : 1 ≤ a := by
  refine (multiplicativeIff one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [valueEqZero_15]; exact h)
  · exact .inr ⟨by rw [valueEqZero_15]; exact h, by rw [ho, normRightCongrRight]⟩

theorem primrecSuccEqZero_88 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (g : F) (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) (d : S.Dir) : primrecSucc (S.w d g) = 0 :=
  valueEqZero_106 (S.fin g) h (S.sum g).le d

theorem subIdentity_233 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := mulBoundInProof_5 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem subIdentity_237 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) : w (sumIdentityUnfoldEq w b 0 / sumIdentityUnfoldEq w b 1) ≤ 1 ∧
      logLeNatAbs (w (sumIdentityUnfoldEq w b 0 / sumIdentityUnfoldEq w b 1)) = -|logLeNatAbs (w (b 0)) - logLeNatAbs (w (b 1))| := by
  have hw0 : w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1 : w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [sumIdentityUnfoldEq, Function.comp_apply]
  by_cases h : w (b 1) < w (b 0)
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [subIdentity_233 hw1 hw0]
    have hl : logLeNatAbs (w (b 1)) ≤ logLeNatAbs (w (b 0)) := by
      rcases (multiplicativeIff hw1 hw0).1 h.le with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_false, Equiv.Perm.one_apply]
    have h' : w (b 0) ≤ w (b 1) := not_lt.1 h
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw1.symm)).2 h', ?_⟩
    rw [subIdentity_233 hw0 hw1]
    have hl : logLeNatAbs (w (b 0)) ≤ logLeNatAbs (w (b 1)) := by
      rcases (multiplicativeIff hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring

theorem addIdentity_671 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) :
    (∀ k, ∃ j, b k = u j) ∧ (∀ j, ∃ k, u j = b k) ∧ b 0 + b 1 + b 2 + b 3 = 0 ∧
      (b 0 + b 1 = u 0 + u 1 ∨ b 0 + b 1 = -(u 0 + u 1)) := by
  have he := hs.eq
  simp only [Fin.sum_univ_four] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun k => ⟨k, rfl⟩, fun j => ⟨j, rfl⟩, he, .inl rfl⟩
  · refine ⟨fun k => ?_, fun j => ?_, ?_, .inr ?_⟩
    · fin_cases k
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he

theorem linearCombinationValuationEq_2 {F : Type} [Field F] (v : Valuation F Γ) {x y z : F}
    (h : x + y + z = 0) (hx : v x < v y) : v z = v y := by
  have hz : z = -(x + y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]

theorem notAddIdentity {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {L Θ : Γ} (S : DualNumberInProof 2 K F D)
    (hN : PrimrecSuccOneCondition u S L Θ) (b : Fin 4 → F) (hb : b ∈ [u, existsFrameFlat u])
    (hQ : logLeNatAbs (S.finsuppStrictBound (b 0)) ≠ logLeNatAbs (S.finsuppStrictBound (b 1))) :
    ¬ MatrixAlgCondition u S ∧ ∀ d, sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b := by
  obtain ⟨hbu, hubImpl, hsum, hpmImpl⟩ := addIdentity_671 hs hb
  have complexInProof_10 : ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have hle : ∀ k, S.finsuppStrictBound (b k) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ j)
  obtain ⟨j0Impl, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.finsuppStrictBound (u i)
  have hM : ∃ k, S.finsuppStrictBound (b k) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨k, hk⟩ := hubImpl j0Impl
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have h01Impl : S.finsuppStrictBound (b 0 + b 1) < maxCoordinateValuation S.finsuppStrictBound u := by
    rcases hpmImpl with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have hNeInProof : S.finsuppStrictBound (b 0) ≠ S.finsuppStrictBound (b 1) := fun h => hQ (by rw [h])
  have hmax : S.finsuppStrictBound (b 0 + b 1) = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) :=
    Valuation.map_add_of_distinct_val _ hNeInProof
  have hb0Impl : S.finsuppStrictBound (b 0) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) h01Impl
  have hb1 : S.finsuppStrictBound (b 1) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) h01Impl
  have hs2Impl : (b 0 + b 1) + b 3 + b 2 = 0 := by linear_combination hsum
  have hEquivIdentity : (b 0 + b 1) + b 2 + b 3 = 0 := by linear_combination hsum
  have h23 : S.finsuppStrictBound (b 2) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk hb0Impl.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (linearCombinationValuationEq_2 _ hEquivIdentity (hk ▸ h01Impl)).trans hk⟩
    · exact ⟨(linearCombinationValuationEq_2 _ hs2Impl (hk ▸ h01Impl)).trans hk, hk⟩
  have hLtOfLeOfNeIdentity_2 : S.finsuppStrictBound (b 0 + b 1) < S.finsuppStrictBound (b 3) := h23.2 ▸ h01Impl
  have htop : ∀ k, S.finsuppStrictBound (b k) = maxCoordinateValuation S.finsuppStrictBound u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk hb0Impl.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt zero_le' hb0Impl
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨condInrFilterGt, hki⟩ := hubImpl i
    rw [hki] at hi
    obtain ⟨mulEqAdd, hkj⟩ := hubImpl j
    by_cases hjl : S.finsuppStrictBound (u j) < maxCoordinateValuation S.finsuppStrictBound u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have hje : S.finsuppStrictBound (b mulEqAdd) = maxCoordinateValuation S.finsuppStrictBound u := le_antisymm (hle mulEqAdd) (hkj ▸ not_lt.1 hjl)
      have hRootNeValuation := complexInProof_10 2
      have hNeZeroIffDistinct_3 := complexInProof_10 3
      have hsmImpl : S.finsuppStrictBound (b 2 + b 3) < maxCoordinateValuation S.finsuppStrictBound u := by
        rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg]
        exact h01Impl
      rw [hki, hkj] at hj
      rcases htop condInrFilterGt hi with e1 | e1 <;> rcases htop mulEqAdd hje with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self hRootNeValuation, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2 + b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact hsmImpl
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2 + b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact hsmImpl
      · exact hj 1 (by rw [div_self hNeZeroIffDistinct_3, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have subNeZero_2 : ¬ S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have hByIdentity_727 : ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [linearCombinationValuationEq_2 _ hs2Impl (eqOrNeZeroLtIffLt_2                          S d hLtOfLeOfNeIdentity_2)]
      exact lt_irrefl _
    by_cases h : S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := eqOrNeZeroLtIffLt_2          S d h
      simp only [sumIdentityUnfoldEq, if_pos h, if_pos h', if_neg         hByIdentity_727, if_neg subNeZero_2]
    · have h'' : S.finsuppStrictBound (b 0) < S.finsuppStrictBound (b 1) := lt_of_le_of_ne (not_lt.1 h) hNeInProof
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (eqOrNeZeroLtIffLt_2 S d h'').le
      simp only [sumIdentityUnfoldEq, if_neg h, if_neg h', if_neg         hByIdentity_727, if_neg subNeZero_2]

theorem primrecSuccIdentity_27 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len * primrecSucc a)
    (hb : (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len * primrecSucc b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ primrecSucc (a' * b') = -primrecSucc (a * b) ∧
      logLeNatAbs (a' * b') = logLeNatAbs (a * b) - len * primrecSucc (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h0Impl : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h0Impl
    rw [e1, e2]
    simp [primrecSucc, logLeNatAbs]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have hEdge : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' hEdge)⟩, ?_, ?_⟩
    · rw [primrecSuccIdentity na' hEdge, primrecSuccIdentity h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [mulBoundInProof_5 na' hEdge, mulBoundInProof_5 h0.1 h0.2, primrecSuccIdentity h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem primrecSuccIdentity_134 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len * primrecSucc a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ primrecSucc (a' ^ n) = -primrecSucc (a ^ n) ∧
      logLeNatAbs (a' ^ n) = logLeNatAbs (a ^ n) - len * primrecSucc (a ^ n) := by
  induction n with
  | zero => simp [normRightCongrRight, valueEqZero_15]
  | succ n ih => rw [pow_succ, pow_succ]; exact primrecSuccIdentity_27 ih ha

theorem primrecSuccIdentity_223 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len * primrecSucc a)
    (hb : (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len * primrecSucc b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ primrecSucc (a' / b') = -primrecSucc (a / b) ∧
      logLeNatAbs (a' / b') = logLeNatAbs (a / b) - len * primrecSucc (a / b) := by
  by_cases nb : b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [primrecSucc, logLeNatAbs]
  have hEdge : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → primrecSucc c⁻¹ = -primrecSucc c ∧ logLeNatAbs c⁻¹ = -logLeNatAbs c := fun c hc => by
    have h1 := primrecSuccIdentity (inv_ne_zero hc) hc
    have h2 := mulBoundInProof_5 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, normRightCongrRight] at h1
    rw [inv_mul_cancel₀ hc, valueEqZero_15] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ primrecSucc b'⁻¹ = -primrecSucc b⁻¹ ∧
      logLeNatAbs b'⁻¹ = logLeNatAbs b⁻¹ - len * primrecSucc b⁻¹ := by
    refine ⟨by simp [nb, hEdge], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' hEdge).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' hEdge).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact primrecSuccIdentity_27 ha hi

theorem subringIdentityMemLevelSeven {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    subringIdentity D (u i / u j) ∈ LevelSeven.rangeEqTop D δ u := by
  unfold LevelSeven.rangeEqTop
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem mvPolynomialIdentity_582 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ univImageUniv_2 D δ u, primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, existsFrameFlat u]) :
    sumIdentityUnfoldEq w' b = sumIdentityUnfoldEq w b ∧ ∀ g ∈ [sumIdentityUnfoldEq w b 0 / sumIdentityUnfoldEq w b 1,
            sumIdentityUnfoldEq w b 0 / sumIdentityUnfoldEq w b 1 * tA D (sumIdentityUnfoldEq w b) ^ 8,
            sumIdentityUnfoldEq w b 0 / sumIdentityUnfoldEq w b 1 * mvPolynomialInProof_56 D δ (sumIdentityUnfoldEq w b) ^ 8],
      primrecSucc (w' g) = -primrecSucc (w g) ∧ logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) := by
  have G : ∀ g ∈ univImageUniv_2 D δ u, (w g = 0 ↔ w' g = 0) ∧ primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ univImageUniv_2 D δ u := fun i =>
    mMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (getMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D δ u j))
      (List.mem_append_left _ (levelSevenMembership D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hLtIrreflStrictBound : sumIdentityUnfoldEq w (u ∘ ρ) = sumIdentityUnfoldEq w' (u ∘ ρ) := by
    simp only [sumIdentityUnfoldEq, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), sumIdentityUnfoldEq w (u ∘ ρ) = u ∘ τ := by
    unfold sumIdentityUnfoldEq
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  refine ⟨hLtIrreflStrictBound.symm, ?_⟩
  rw [hτ]
  have hSubringIdentityIdentity_44 : ∀ i j, subringIdentity D (u i / u j) ∈ univImageUniv_2 D δ u := fun i j =>
    mMemUnivImage (by norm_num) (List.mem_append_left _ (subringIdentityMemLevelSeven D δ u i j))
  have gj : mvPolynomialInProof_56 D δ (u ∘ τ) ∈ univImageUniv_2 D δ u :=
    mMemUnivImage (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have hIntegrableGtMul_2 := primrecSuccIdentity_223 (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := primrecSuccIdentity_223 (G _ (hSubringIdentityIdentity_44 (τ 0) (τ 1))) (G _ (hSubringIdentityIdentity_44 (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact hIntegrableGtMul_2.2
  · simp only [tA, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (primrecSuccIdentity_27 hIntegrableGtMul_2 (primrecSuccIdentity_134 htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (primrecSuccIdentity_27 hIntegrableGtMul_2 (primrecSuccIdentity_134 (G _ gj) 8)).2

theorem lenIdentity_5 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {B : Set F}
    (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hb : b ∈ [u, existsFrameFlat u]) :
    sumIdentityUnfoldEq ((C.S e'.1).w e'.2) b = sumIdentityUnfoldEq ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len : ℝ, 0 < len ∧ ∀ g ∈ [sumIdentityUnfoldEq ((C.S e.1).w e.2) b 0 / sumIdentityUnfoldEq ((C.S e.1).w e.2) b 1,
        sumIdentityUnfoldEq ((C.S e.1).w e.2) b 0 / sumIdentityUnfoldEq ((C.S e.1).w e.2) b 1 * tA D (sumIdentityUnfoldEq ((C.S e.1).w e.2) b) ^ 8,
        sumIdentityUnfoldEq ((C.S e.1).w e.2) b 0 / sumIdentityUnfoldEq ((C.S e.1).w e.2) b 1 *
          mvPolynomialInProof_56 D ((C.S e.1).δ e.2) (sumIdentityUnfoldEq ((C.S e.1).w e.2) b) ^ 8],
      primrecSucc ((C.S e'.1).w e'.2 g) = -primrecSucc ((C.S e.1).w e.2 g) ∧
      logLeNatAbs ((C.S e'.1).w e'.2 g) = logLeNatAbs ((C.S e.1).w e.2 g) - len * primrecSucc ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := mvPolynomialIdentity_582 hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩

theorem powMemMvPolynomial {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) :
    s 0 / s 1 * tA D s ^ 8 ∈ R ∧ s 0 / s 1 * mvPolynomialInProof_56 D δ s ^ 8 ∈ R := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have hdivImpl : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, subringIdentity D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (hdivImpl i j).1).1 (hdivImpl i j).2
  have htA : tA D s ∈ R := hd _ _ (hom 0 1) hl
  have hMvPolynomialLeMax : mvPolynomialInProof_56 D δ s ∈ R := by
    have a := hdivImpl 0 1
    have b := hdivImpl 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (hdivImpl 0 1).1 (R.pow_mem htA 8), R.mul_mem (hdivImpl 0 1).1 (R.pow_mem hMvPolynomialLeMax 8)⟩

theorem primrecSuccNonneg_66 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B)
    (S : DualNumberInProof 2 K F D) (q : F → F) (d : S.Dir) (hf : SubalgebraBaseCondition S q B d) (b : Fin 4 → F)
    (hb : b ∈ [u, existsFrameFlat u]) :
    0 ≤ primrecSucc (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1 * tA D (sumIdentityUnfoldEq (S.w d) b) ^ 8)) ∧
    0 ≤ primrecSucc (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1 * mvPolynomialInProof_56 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b) ^ 8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = existsFrameFlat u := by simpa using hb
  have hlist : ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [existsFrameFlat]⟩, ⟨3, by simp [existsFrameFlat]⟩, ⟨0, by simp [existsFrameFlat]⟩,
        ⟨1, by simp [existsFrameFlat]⟩]
  have hLtIrreflStrictBound : ∀ i, ∃ k, sumIdentityUnfoldEq (S.w d) b i = u k := fun i => by
    simp only [sumIdentityUnfoldEq, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := hLtIrreflStrictBound 1
  obtain ⟨c, hc⟩ := hLtIrreflStrictBound 3
  have hl : lam D (sumIdentityUnfoldEq (S.w d) b) = subringIdentity D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := powMemMvPolynomial R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (sumIdentityUnfoldEq (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := hLtIrreflStrictBound i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩

theorem primrecSuccNonneg_19 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : DualNumberInProof 2 K F D) (hN : PrimrecSuccOneCondition u S L Θ) (hEZ : PrimrecSuccMaxCondition) (d : S.Dir) (q : F → F)
    (hend : ValuationPlaceCondition S q (univImageUniv_2 D (S.δ d) u) d) (b : Fin 4 → F) (hb : b ∈ [u, existsFrameFlat u])
    (hy : maxMatrix D (S.w d) (S.δ d) b ≠ 0) (hy0 : primrecSucc (maxMatrix D (S.w d) (S.δ d) b) = 0) :
    0 ≤ primrecSucc (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1 * tA D (sumIdentityUnfoldEq (S.w d) b) ^ 8)) ∧
    0 ≤ primrecSucc (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1 * mvPolynomialInProof_56 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b) ^ 8)) := by
  have hb' : sumIdentityUnfoldEq (S.w d) b ∈ [sumIdentityUnfoldEq (S.w d) u, existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (finCasesEquivEq_4 _ _)
  have hE := (hEZ K F D u hs S L Θ hN hu d q hend) _ hb'
  have hy' : maxInProof D (S.w d) (S.δ d) (sumIdentityUnfoldEq (S.w d) b) ≠ 0 := hy
  have hSubtypeDistinct_2 : primrecSucc (maxInProof D (S.w d) (S.δ d) (sumIdentityUnfoldEq (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0 : primrecSucc (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have h8Impl := (hE.2.2.2 h0 hy' hSubtypeDistinct_2).1
    rw [h8Impl]

theorem ltOfLtOfLeZeroLtIffLe_7 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (multiplicativeIff ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem subIdentity_249 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := mulBoundInProof_5 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem addIdentity_840 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sumIdentityUnfoldEq w b 0 + sumIdentityUnfoldEq w b 1 = b 0 + b 1 := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [sumIdentityUnfoldEq, h1, h2, Equiv.swap_apply_def, add_comm]

theorem equivSwapApplyDefLe_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sumIdentityUnfoldEq w b 2) ≤ w (sumIdentityUnfoldEq w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [sumIdentityUnfoldEq, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2

theorem supLeLeSupLe {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : maxCoordinateValuation w a ≤ maxCoordinateValuation w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem powLtMvPolynomial {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {L Θ : Γ} (S : DualNumberInProof 2 K F D)
    (hN : PrimrecSuccOneCondition u S L Θ) (d : S.Dir) (b : Fin 4 → F) (hb : b ∈ [u, existsFrameFlat u])
    (h1 : S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1) < 1)
    (h0 : logLeNatAbs (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1)) = 0) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1 * tA D (sumIdentityUnfoldEq (S.w d) b) ^ 8) < 1 ∧
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1 * mvPolynomialInProof_56 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b) ^ 8) < 1 := by
  obtain ⟨-, -, hFrameIdentity_4, hEdge_9, hOneStrictBound_2, -, hallImpl⟩ := hN
  obtain ⟨-, hsum, valuationAeval, hAnalyticOnNhdEqIsOpenBall⟩ := hallImpl d
  have hb0Impl : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [existsFrameFlat, hs.ne]
  have boundedDegree_138 : SubDegLowFlagData D (S.w d) (S.δ d) (sumIdentityUnfoldEq (S.w d) b) Θ ∧ S.w d (b 0 + b 1) < maxCoordinateValuation (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨valuationAeval, hsum⟩
    · rw [List.mem_singleton.1 h, LenNegNegIffPosTheory.finCasesEquivEq_4]
      refine ⟨hAnalyticOnNhdEqIsOpenBall, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1 : existsFrameFlat u 0 + existsFrameFlat u 1 = -(u 0 + u 1) := by
        simp only [existsFrameFlat]; simp; linear_combination h4
      have e2 : maxCoordinateValuation (S.w d) (existsFrameFlat u) = maxCoordinateValuation (S.w d) u := le_antisymm
        (supLeLeSupLe _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (supLeLeSupLe _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, hsbImpl⟩ := boundedDegree_138
  set w := S.w d with hw
  set b' := sumIdentityUnfoldEq w b with hb'
  have hMaxEqLeMaxRight : ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (LenNegNegIffPosTheory.compApplyPermEq w b i).1
    rw [hb', hj]; exact hb0Impl j
  have hnA : maxCoordinateValuation w b' = maxCoordinateValuation w b := le_antisymm
    (supLeLeSupLe w _ _ fun i => (LenNegNegIffPosTheory.compApplyPermEq w b i).1)
    (supLeLeSupLe w _ _ fun i => by
      obtain ⟨j, hj⟩ := (LenNegNegIffPosTheory.compApplyPermEq w b i).2; exact ⟨j, hj.symm⟩)
  have hMaxEqBy_28 : w (b' 0) < w (b' 1) := by
    have h1Impl := h1
    rw [map_div₀] at h1Impl
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hMaxEqLeMaxRight 1)))).1 h1Impl
  have hH1NeZero : w (b' 1) < maxCoordinateValuation w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w hMaxEqBy_28, hb', addIdentity_840, ← hb', hnA]
    exact hsbImpl
  have h3 : w (b' 3) = maxCoordinateValuation w b' := by
    by_contra hNeInProof
    have hle : w (b' 3) ≤ maxCoordinateValuation w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have hLtOfLeOfNeIdentity_4 := lt_of_le_of_ne hle hNeInProof
    have : maxCoordinateValuation w b' < maxCoordinateValuation w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hH1NeZero)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans hMaxEqBy_28 hH1NeZero
      · exact hH1NeZero
      · exact lt_of_le_of_lt (equivSwapApplyDefLe_2 w b) hLtOfLeOfNeIdentity_4
      · exact hLtOfLeOfNeIdentity_4
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, hc4Impl, -⟩ := hH h3
  have hValuationIdentity_24 : S.finsuppStrictBound 2 ≠ 0 := (map_ne_zero _).2 (valueNeZero_553 (K := K))
  have ofMulPow_2 : (2 : F) ≠ 0 := fun h => hValuationIdentity_24 (by rw [h, map_zero])
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 ofMulPow_2
  have hLogEqBy_38 : logLeNatAbs (w 2) < 0 := by
    rw [hw, S.size]
    have hsmImpl := S.small
    have ho := S.hPrimrecSuccEqZero 2
    simp only [Nat.cast_ofNat] at hsmImpl
    rcases (primrecSuccIff hValuationIdentity_24 one_ne_zero).1 hsmImpl with h | h
    · rwa [valueEqZero_15] at h
    · rw [normRightCongrRight, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have hByIdentity_503 : logLeNatAbs Θ < 0 := by
    rcases (primrecSuccIff hFrameIdentity_4 one_ne_zero).1 hOneStrictBound_2 with h | h
    · rwa [valueEqZero_15] at h
    · rw [normRightCongrRight, hEdge_9] at h; exact absurd h.2 (lt_irrefl 0)
  have hA0Impl : w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (hMaxEqLeMaxRight 0) (hMaxEqLeMaxRight 1))
  have hPrimrecSuccEqBy_9 : 0 < primrecSucc (w (b' 0 / b' 1)) := by
    rcases (primrecSuccIff hA0Impl one_ne_zero).1 h1 with h | h
    · rw [valueEqZero_15, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX : w (b' 0 / b' 1 * tA D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key : w (b' 0 / b' 1 * tA D b' ^ 7) ^ 8 =
        w (b' 0 / b' 1 * tA D b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT : w (b' 0 / b' 1 * tA D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) hA0Impl k.symm
    have hl := congrArg logLeNatAbs key
    rw [subEqCard_2 hT, mulBoundInProof_5 (pow_ne_zero _ hX) hA0Impl, subEqCard_2 hX, h0] at hl
    have hR0Impl : w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (hMaxEqLeMaxRight 1) (hMaxEqLeMaxRight 3))
    have logInProof_159 : logLeNatAbs Θ ≤ logLeNatAbs (w (b' 1 / b' 3)) := ltOfLtOfLeZeroLtIffLe_7 hFrameIdentity_4 hc1
    have hM : logLeNatAbs (max (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7)) < 0 := by
      rcases max_choice (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7) with h | h <;> rw [h]
      · rw [subIdentity_249 (mul_ne_zero (pow_ne_zero _ hw2Impl) (pow_ne_zero _ hFrameIdentity_4))
          (pow_ne_zero _ hR0Impl), mulBoundInProof_5 (pow_ne_zero _ hw2Impl) (pow_ne_zero _ hFrameIdentity_4), subEqCard_2 hw2Impl,
          subEqCard_2 hFrameIdentity_4, subEqCard_2 hR0Impl]
        push_cast; linarith
      · rw [subEqCard_2 hFrameIdentity_4]; push_cast; linarith
    have symplecticGroupInProof_18 := ltOfLtOfLeZeroLtIffLe_7 hT hc3
    push_cast at hl
    exact LenNegNegIffPosTheory.aLtOne_6 (by linarith)
  · by_cases hY : w (b' 0 / b' 1 * mvPolynomialInProof_56 D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key : w ((b' 0 / b' 1) ^ 2 * mvPolynomialInProof_56 D (S.δ d) b' ^ 14) ^ 4 =
        w (b' 0 / b' 1 * mvPolynomialInProof_56 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hJImpl : w ((b' 0 / b' 1) ^ 2 * mvPolynomialInProof_56 D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) hA0Impl k.symm
    have hl := congrArg logLeNatAbs key
    rw [subEqCard_2 hJImpl, mulBoundInProof_5 (pow_ne_zero _ hY) hA0Impl, subEqCard_2 hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2 ^ 7) (w (b' 0 / b' 1) ^ 2) with h | h <;> rw [h] at hc4Impl
    · have hJlImpl := ltOfLtOfLeZeroLtIffLe_7 hJImpl hc4Impl
      rw [subEqCard_2 hw2Impl] at hJlImpl
      push_cast at hJlImpl
      exact LenNegNegIffPosTheory.aLtOne_6 (by linarith)
    · have h8Impl : w (b' 0 / b' 1 * mvPolynomialInProof_56 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1) ^ 8 := by
        rw [← key, show w (b' 0 / b' 1) ^ 8 = (w (b' 0 / b' 1) ^ 2) ^ 4 by rw [← pow_mul]]
        exact pow_le_pow_left' hc4Impl 4
      rcases (multiplicativeIff (mul_ne_zero (pow_ne_zero _ hY) hA0Impl) (pow_ne_zero _ hA0Impl)).1 h8Impl with h | h
      · rw [mulBoundInProof_5 (pow_ne_zero _ hY) hA0Impl, subEqCard_2 hY, subEqCard_2 hA0Impl, h0] at h
        push_cast at h
        exact LenNegNegIffPosTheory.aLtOne_6 (by linarith)
      · obtain ⟨hlg, subgroupZMod_3⟩ := h
        rw [primrecSuccIdentity (pow_ne_zero _ hY) hA0Impl, primrecSuccIdentity_2 hY, primrecSuccIdentity_2 hA0Impl] at subgroupZMod_3
        rw [mulBoundInProof_5 (pow_ne_zero _ hY) hA0Impl, subEqCard_2 hY, subEqCard_2 hA0Impl, h0] at hlg
        push_cast at subgroupZMod_3 hlg
        refine (primrecSuccIff hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [valueEqZero_15]; linarith
        · rw [normRightCongrRight]; linarith

theorem mvPolynomialEqMul_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (ψ : F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : (2 : F) ≠ 0)
    (hl : lam D u ≠ 0) :
    mvPolynomialInProof_56 D δ u - mvPolynomialInProof_56 D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ * D (u 0 / u 1)) / (2 * (u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ * D (u 1 / u 3)) / (2 * (u 1 / u 3)) * tA D u := by
  have hg : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [mvPolynomialInProof_56, jjImpl, symbol, tA, lam, subringIdentity] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have isHomogeneousTotalDegree_4 : D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring

theorem mulLeOne_32 {F : Type} [Field F] (v : Valuation F Γ) (x g : F)
    (h : v x ≤ v 2 * v g) : v (x / (2 * g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le

theorem oneNeZeroAbsurdLt {X T A J : Γ} (hX : X ≠ 0) (hXLeMax : X ≤ max 1 T) (hA0Impl : A ≠ 0)
    (hPrimrecSuccEqZero_5 : primrecSucc A = 0) (hMulNonneg_2 : primrecSucc (A * T ^ 8) = 0) (hA : A < 1) (ht : A * T ^ 8 < 1)
    (hj : 1 ≤ A * J ^ 8) : logLeNatAbs X < logLeNatAbs J := by
  have hJImpl : J ≠ 0 := by
    rintro rfl
    simp at hj
  have hlAImpl : logLeNatAbs A < 0 := by
    rcases (primrecSuccIff hA0Impl one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [valueEqZero_15] using c
    · rw [normRightCongrRight, hPrimrecSuccEqZero_5] at c
      exact absurd c (lt_irrefl 0)
  have dependsOnInProof_17 : A * J ^ 8 ≠ 0 := mul_ne_zero hA0Impl (pow_ne_zero _ hJImpl)
  have hEdge_3 := subEqCard_2 hJImpl 8
  push_cast at hEdge_3
  have hAddEqBy_161 : 0 ≤ logLeNatAbs A + 8 * logLeNatAbs J := by
    rcases (multiplicativeIff one_ne_zero dependsOnInProof_17).1 hj with c | ⟨c, _⟩
    · rw [valueEqZero_15, mulBoundInProof_5 hA0Impl (pow_ne_zero _ hJImpl), hEdge_3] at c
      linarith
    · rw [valueEqZero_15, mulBoundInProof_5 hA0Impl (pow_ne_zero _ hJImpl), hEdge_3] at c
      linarith
  have hX1 : X ≤ 1 → logLeNatAbs X ≤ 0 := by
    intro h
    rcases (multiplicativeIff hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [valueEqZero_15] at c
      linarith
    · rw [valueEqZero_15] at c
      linarith
  by_cases hT : T = 0
  · subst hT
    rw [max_eq_left zero_le] at hXLeMax
    have := hX1 hXLeMax
    linarith
  · have hPowNeMulNeZero_3 : A * T ^ 8 ≠ 0 := mul_ne_zero hA0Impl (pow_ne_zero _ hT)
    have hEdge_2 := subEqCard_2 hT 8
    push_cast at hEdge_2
    have hAddEqBy_163 : logLeNatAbs A + 8 * logLeNatAbs T < 0 := by
      rcases (primrecSuccIff hPowNeMulNeZero_3 one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [valueEqZero_15, mulBoundInProof_5 hA0Impl (pow_ne_zero _ hT), hEdge_2] at c
        exact c
      · rw [normRightCongrRight, hMulNonneg_2] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 hXLeMax with h | h
    · have := hX1 h
      linarith
    · rcases (multiplicativeIff hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith

theorem mvPolynomialIdentity_623 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hA : S.finsuppStrictBound (u 0 / u 1) < 1)
    (ht : S.finsuppStrictBound (u 0 / u 1 * tA D u ^ 8) < 1) (d : S.Dir)
    (hj : 1 ≤ S.finsuppStrictBound (u 0 / u 1 * mvPolynomialInProof_56 D (S.δ d) u ^ 8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1 * mvPolynomialInProof_56 D (S.δ d') u ^ 8) = S.w d' (u 0 / u 1 * mvPolynomialInProof_56 D (S.δ d) u ^ 8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key : S.w d' (mvPolynomialInProof_56 D (S.δ d') u) = S.w d' (mvPolynomialInProof_56 D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab : mvPolynomialInProof_56 D (S.δ d) u = mvPolynomialInProof_56 D (S.δ d') u
  · rw [hab]
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl : lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [mvPolynomialInProof_56, hl]
  have hd := mvPolynomialEqMul_20 D (S.δ d) (S.δ d') (φ - φ') u hu ofMulPow_2 hl
  have hbdImpl : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ d' g - (φ - φ') * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    have e : S.δ d g - S.δ d' g - (φ - φ') * D g =
        (S.δ d g - S.δ0 g - φ * D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX : S.finsuppStrictBound (mvPolynomialInProof_56 D (S.δ d) u - mvPolynomialInProof_56 D (S.δ d') u) ≤ max 1 (S.finsuppStrictBound (tA D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact mulLeOne_32 _ _ _ (hbdImpl _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (mulLeOne_32 _ _ _ (hbdImpl _))
  have hNeInProof : mvPolynomialInProof_56 D (S.δ d) u - mvPolynomialInProof_56 D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have hA0Impl : S.finsuppStrictBound (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have hMulNonneg_2 := S.hPrimrecSuccEqZero (u 0 / u 1 * tA D u ^ 8)
  rw [map_mul, map_pow] at hMulNonneg_2 ht hj
  have hlt := oneNeZeroAbsurdLt ((Valuation.ne_zero_iff _).2 hNeInProof) hX hA0Impl (S.hPrimrecSuccEqZero _) hMulNonneg_2 hA ht hj
  have ha0 : mvPolynomialInProof_56 D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw : S.w d' (mvPolynomialInProof_56 D (S.δ d) u - mvPolynomialInProof_56 D (S.δ d') u) < S.w d' (mvPolynomialInProof_56 D (S.δ d) u) := by
    refine (primrecSuccIff ((Valuation.ne_zero_iff _).2 hNeInProof) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e : mvPolynomialInProof_56 D (S.δ d') u = mvPolynomialInProof_56 D (S.δ d) u - (mvPolynomialInProof_56 D (S.δ d) u - mvPolynomialInProof_56 D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw

theorem valueNeg_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B :
    Set F}
    {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (P : Set C.V) (val : (Σ x, (C.S x).Dir) → Γ)
    (h1 : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ logLeNatAbs (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d'⟩) = logLeNatAbs (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨x, d'⟩)) → ∀ d', primrecSucc (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ primrecSucc (val e') = -primrecSucc (val e) ∧
      ∃ l : ℝ, 0 < l ∧ logLeNatAbs (val e') = logLeNatAbs (val e) - l * primrecSucc (val e))
    (h3 : ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ primrecSucc (val ⟨x, d⟩))
    (h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout : ∃ x, x ∉ P) (e : Σ x, (C.S x).Dir) (he : e.1 ∈ P) (hNeInProof : val e ≠ 0) : logLeNatAbs (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A : Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ logLeNatAbs (val ⟨x, d⟩)}
  let m : C.V → ℝ := fun x => if h : x ∈ A then logLeNatAbs (val ⟨x, h.2.choose⟩) else 0
  have hm : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ logLeNatAbs (val ⟨x, d⟩) → m x = logLeNatAbs (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h : x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, b1Impl⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, hNeInProof, hc⟩
  rw [hm x0 hx0 d0 n1 b1Impl] at hx
  set M := logLeNatAbs (val ⟨x0, d0⟩)
  have top : ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M ∧ primrecSucc (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact b1Impl)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE : ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', heImpl⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ heImpl hxP (p d').1
      by_contra hn
      have : (primrecSucc (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < logLeNatAbs (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have bbImpl : 0 ≤ logLeNatAbs (val ⟨e'.1, e'.2⟩) := b1Impl.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' bbImpl ▸ hx e'.1 ⟨hP', e'.2, n', bbImpl⟩) (not_le.2 lt)
      · have hOneNeZeroIdentity_2 : 1 < val e' := (primrecSuccIff one_ne_zero n').2 (.inl (by rw [valueEqZero_15]; linarith))
        exact absurd (h4 _ _ heImpl hxP hP') (not_lt.2 hOneNeZeroIdentity_2.le)
    · exact h3 x hxP d' hE
  have all := keyRoot_2 C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M)
    (fun e e' heImpl h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ heImpl h.1 n
      have valueEqZero_22 : logLeNatAbs (val e') = M := by
        rw [el, show primrecSucc (val e) = 0 from o, show logLeNatAbs (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have starIdentitySubEqAddNeg : primrecSucc (val e') = 0 := by rw [o', show primrecSucc (val e) = 0 from o]; simp
        exact absurd (h4 _ _ heImpl h.1 hP')
          (not_lt.2 (oneLeA_4 n' (by rw [valueEqZero_22]; exact b1Impl) starIdentitySubEqAddNeg))
      exact ⟨hP', e'.2, n', valueEqZero_22⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1

theorem valueNeZero_659 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem primrecSuccEqZero_144 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (g : F) (a : Fin 4 → F) :
    primrecSucc (S.finsuppStrictBound g / maxCoordinateValuation S.finsuppStrictBound a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => S.finsuppStrictBound (a i)
  unfold maxCoordinateValuation
  rw [hi, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _

theorem primrecSuccEqZero_153 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) : primrecSucc (matrixInProof_43 D S.finsuppStrictBound S.δ0 u) = 0 := by
  unfold matrixInProof_43
  rcases max_choice (maxMatrix D S.finsuppStrictBound S.δ0 u) (maxMatrix D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) with h | h <;> rw [h] <;>
    · unfold maxMatrix maxInProof; exact primrecSuccEqZero_144 S _ _

theorem primrecSuccConstEq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u)
    (y z : C.V) : (C.S y).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2 := by
  have h2 := valueNeZero_659 (K := K) (F := F)
  have hc : ∀ x d, primrecSucc ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine keyRoot_2 C (fun x => (C.S x).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ univImageUniv_2 D ((C.S e.1).δ e.2) u := by
    unfold univImageUniv_2
    exact mMemUnivImage (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.rangeEqTop; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := primrecSuccDistinct_7 C he hm n
  rw [← h]
  refine aEqB_8 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).hPrimrecSuccEqZero, (C.S _).hPrimrecSuccEqZero])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp

theorem maxMatrixIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    ∃ g, maxMatrix D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (sumIdentityUnfoldEq w b i)
  unfold maxMatrix maxInProof
  refine ⟨sumIdentityUnfoldEq w b 0 * sumIdentityUnfoldEq w b 1 * pointSubmodule_2 D δ (sumIdentityUnfoldEq w b)
    (if w (sumIdentityUnfoldEq w b 0) < w (sumIdentityUnfoldEq w b 1) then 1 / 7 else 0) ^ 4 / sumIdentityUnfoldEq w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold maxCoordinateValuation
  rw [hj]

theorem maxMatrixNeZero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h : maxMatrix D w δ b ≠ 0) : maxMatrix D w' δ b ≠ 0 := by
  have hs : sumIdentityUnfoldEq w b = sumIdentityUnfoldEq w' b := by unfold sumIdentityUnfoldEq; simp only [hc 1 0, hc 3 2]
  obtain ⟨mvPolynomialInProof, e0⟩ : ∃ k, sumIdentityUnfoldEq w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨k1Impl, e1⟩ : ∃ k, sumIdentityUnfoldEq w' b 1 = b k := ⟨_, rfl⟩
  unfold maxMatrix maxInProof at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc mvPolynomialInProof k1Impl] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold maxCoordinateValuation
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (sumIdentityUnfoldEq w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb mvPolynomialInProof

theorem maxMatrixEqM_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) {B : Set F}
    (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hbmImpl : b ∈ [u, existsFrameFlat u]) {M : Γ} (hM0Impl : M ≠ 0) (hMod : primrecSucc M = 0)
    (h : maxMatrix D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    maxMatrix D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := lenEqPrimrecSucc hs C e e' he
  obtain ⟨hPrimrecSuccEqZero_8, hAckMembershipIdentity_2⟩ := hBe b hbmImpl
  rw [h, hMod] at hPrimrecSuccEqZero_8 hAckMembershipIdentity_2
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at hPrimrecSuccEqZero_8 hAckMembershipIdentity_2
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have hLe_2 : (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmImpl
    rcases hbmImpl with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have complexInProof_10 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ univImageUniv_2 D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact getMemUnivImage (by norm_num) (List.mem_append_left _ (levelSevenMembership D _ u k'))
      (List.mem_append_left _ (levelSevenMembership D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using complexInProof_10 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using complexInProof_10 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : maxMatrix D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← hLe_2]
    exact maxMatrixNeZero D _ complexInProof_10 hcmp (by rw [h]; exact hM0Impl)
  exact aEqB_8 hne' hM0Impl hAckMembershipIdentity_2 (hPrimrecSuccEqZero_8.trans hMod.symm)

theorem maxMatrixEqMatrix {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u)
    (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B)
    (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ} (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ)
    (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) (edgeInProof_8 : MaxMatrixMatrixCondition) (hEZ : PrimrecSuccMaxCondition) (x : C.V)
    (hx : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b : Fin 4 → F)
    (hb : b ∈ [u, existsFrameFlat u]) (z : C.V) (d0 : (C.S z).Dir)
    (h0 : maxMatrix D ((C.S z).w d0) ((C.S z).δ d0) b = matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u)
    (hQ : logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1))) :
    ∀ d, maxMatrix D ((C.S z).w d) ((C.S z).δ d) b = matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
  set M := matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u with hM
  have hT := mulNeZeroPowNeZero_4 hs hu hB C hN hZImpl hClosedBallMembership_2 hEZ x hx
  have h2 := valueNeZero_659 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hFieldTermLeMul : (C.S x).finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have hM0Impl : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ hFieldTermLeMul) zero_le')
  have hMod : primrecSucc M = 0 := primrecSuccEqZero_153 _ u
  obtain ⟨-, Y, hY0Impl, hEdge_8, hDetIdentity_4, hEdge_10⟩ := hClosedBallMembership_2 K F D u hs (C.S z) L Θ (hN z) (hZImpl z)
  have hYLeMax : Y < M := lt_of_lt_of_le hDetIdentity_4
    (max_le (hx z) (by rw [primrecSuccConstEq C z x]; exact hFieldTermLeMul))
  have hResIdentity_3 : logLeNatAbs Y < logLeNatAbs M := by
    rcases (primrecSuccIff hY0Impl hM0Impl).1 hYLeMax with h | ⟨-, h⟩
    · exact h
    · rw [hMod, hEdge_8] at h
      exact absurd h (lt_irrefl _)
  have hy := hEdge_10 d0 b hb
  rw [h0, max_eq_left hYLeMax.le] at hy
  have hy0 : Y < maxMatrix D (C.S z).finsuppStrictBound (C.S z).δ0 b := by
    rcases lt_or_ge Y (maxMatrix D (C.S z).finsuppStrictBound (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have fromBlocksEqCardIdentity : primrecSucc (maxMatrix D (C.S z).finsuppStrictBound (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := maxMatrixIdentity D (C.S z).finsuppStrictBound (C.S z).δ0 b
    rw [hg]
    exact (C.S z).hPrimrecSuccEqZero g
  have heq : maxMatrix D (C.S z).finsuppStrictBound (C.S z).δ0 b = M :=
    aEqB_8 (zero_le'.trans_lt hy0).ne' hM0Impl hy.symm (by rw [fromBlocksEqCardIdentity, hMod])
  have hyz : matrixInProof_43 D (C.S z).finsuppStrictBound (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold matrixInProof_43
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz : ∀ y', matrixInProof_43 D (C.S y').finsuppStrictBound (C.S y').δ0 u ≤ matrixInProof_43 D (C.S z).finsuppStrictBound (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have submoduleMatrix_216 := mulNeZeroPowNeZero_4 hs hu hB C hN hZImpl hClosedBallMembership_2 hEZ z hxz
  have hnm := (notAddIdentity hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact edgeInProof_8 K F D u hs (C.S z) L Θ (hN z) (hZImpl z) submoduleMatrix_216 hnm b hb (heq.trans hyz.symm) d

theorem matrixNePrimrecSucc {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B) (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ) (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) (edgeInProof_8 : MaxMatrixMatrixCondition) (hEZ :
        PrimrecSuccMaxCondition)
    (x : C.V) (hx : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b : Fin 4 →
        F)
    (hb : b ∈ [u, existsFrameFlat u]) (y : C.V) (d' : (C.S y).Dir)
    (hya : maxMatrix D ((C.S y).w d') ((C.S y).δ d') b = matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u)
    (hQ : logLeNatAbs ((C.S y).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S y).finsuppStrictBound (b 1))) :
    matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u ≠ 0 ∧ primrecSucc (matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1)) ∧
      logLeNatAbs ((C.S z').finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z').finsuppStrictBound (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, maxMatrix D ((C.S z).w d) ((C.S z).δ d) b = matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
  have hT := mulNeZeroPowNeZero_4 hs hu hB C hN hZImpl hClosedBallMembership_2 hEZ x hx
  have h2 := valueNeZero_659 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hM0Impl : matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := primrecSuccEqZero_153 (C.S x) u
  refine ⟨hM0Impl, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact maxMatrixEqMatrix hs hu hB C hN hZImpl hClosedBallMembership_2 edgeInProof_8 hEZ x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact maxMatrixEqMatrix hs hu hB C hN hZImpl hClosedBallMembership_2 edgeInProof_8 hEZ x hx b hb _ d''
      (maxMatrixEqM_2 hs C _ _ he b hb hM0Impl hMod (ih d)) hQ'

end LenNegNegIffPosTheory


theorem mvPolynomialLtOne_16 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : subringIdentityPderivDivisibility D u ⊆ B) (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ) (hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ) (hClosedBallMembership_2 : MatrixPrimrecSuccCondition) (edgeInProof_8 : MaxMatrixMatrixCondition) (hEZ :
        PrimrecSuccMaxCondition) (x : C.V) (hM : MatrixAlgCondition u (C.S x))
    (hx : ∀ y, matrixInProof_43 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, existsFrameFlat u]) (y : C.V) (d' : (C.S y).Dir)
    (hend : ValuationPlaceCondition (C.S y) (C.q y d') (univImageUniv_2 D ((C.S y).δ d') u) d')
    (hya : maxMatrix D ((C.S y).w d') ((C.S y).δ d') b = matrixInProof_43 D (C.S x).finsuppStrictBound (C.S x).δ0 u)
    (subgroupZMod_3 : primrecSucc ((C.S y).w d' (sumIdentityUnfoldEq ((C.S y).w d') b 0 / sumIdentityUnfoldEq ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (sumIdentityUnfoldEq ((C.S y).w d') b 0 / sumIdentityUnfoldEq ((C.S y).w d') b 1 * mvPolynomialInProof_56 D ((C.S y).δ d') (sumIdentityUnfoldEq ((C.S
        y).w d') b) ^ 8) < 1 := by
  have hb0Impl : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [existsFrameFlat, hs.ne]
  have hsbImpl : ∀ (w : Valuation F Γ) i, sumIdentityUnfoldEq w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (LenNegNegIffPosTheory.compApplyPermEq w b i).1
    rw [hj]; exact hb0Impl j
  have hcoordEach : ∀ z (d : (C.S z).Dir), logLeNatAbs ((C.S z).w d (sumIdentityUnfoldEq ((C.S z).w d) b 0 / sumIdentityUnfoldEq ((C.S z).w d) b 1))
      =
      -|logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) - logLeNatAbs ((C.S z).finsuppStrictBound (b 1))| := fun z d => by
    rw [(LenNegNegIffPosTheory.subIdentity_237 _ b (hb0Impl 0) (hb0Impl 1)).2, (C.S z).size, (C.S z).size]
  have hlt1 : ∀ z (d : (C.S z).Dir), primrecSucc ((C.S z).w d (sumIdentityUnfoldEq ((C.S z).w d) b 0 / sumIdentityUnfoldEq ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (sumIdentityUnfoldEq ((C.S z).w d) b 0 / sumIdentityUnfoldEq ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (LenNegNegIffPosTheory.subIdentity_237 _ b (hb0Impl 0) (hb0Impl 1)).1 fun e => h (by rw [e,
        normRightCongrRight])
  by_cases complexInProof_11 : logLeNatAbs ((C.S y).finsuppStrictBound (b 0)) = logLeNatAbs ((C.S y).finsuppStrictBound (b 1))
  · refine (LenNegNegIffPosTheory.powLtMvPolynomial hs (C.S y) (hN y) d' b hb (hlt1 y d' subgroupZMod_3) ?_).2
    rw [hcoordEach, complexInProof_11, sub_self, abs_zero, neg_zero]
  obtain ⟨hY0Impl, hEdge_8, hPullIdentity⟩ := LenNegNegIffPosTheory.matrixNePrimrecSucc hs hu hB C hN hZImpl hClosedBallMembership_2 edgeInProof_8 hEZ x
      hx b hb y d' hya complexInProof_11
  set R : C.V → C.V → Prop := fun z z' => logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1)) ∧
    logLeNatAbs ((C.S z').finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z').finsuppStrictBound (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P : Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ : ∀ z ∈ P, logLeNatAbs ((C.S z).finsuppStrictBound (b 0)) ≠ logLeNatAbs ((C.S z).finsuppStrictBound (b 1)) := fun z hz => by
    induction hz with
    | refl => exact complexInProof_11
    | tail _ h _ => exact h.2.1
  have hxP : x ∉ P := fun h => (LenNegNegIffPosTheory.notAddIdentity hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let matrixGt_9 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (sumIdentityUnfoldEq ((C.S e.1).w e.2) b 0 / sumIdentityUnfoldEq ((C.S e.1).w e.2) b 1 * tA D (sumIdentityUnfoldEq ((C.S e.1).w e.2) b) ^ 8)
  let dirInProof_19 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (sumIdentityUnfoldEq ((C.S e.1).w e.2) b 0 / sumIdentityUnfoldEq ((C.S e.1).w e.2) b 1 *
      mvPolynomialInProof_56 D ((C.S e.1).δ e.2) (sumIdentityUnfoldEq ((C.S e.1).w e.2) b) ^ 8)
  have hPowEqLeTrans_3 : ∀ e e', C.Edge e e' → e.1 ∈ P → matrixGt_9 e ≠ 0 → matrixGt_9 e' ≠ 0 ∧ primrecSucc (matrixGt_9 e') = -primrecSucc (matrixGt_9 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ logLeNatAbs (matrixGt_9 e') = logLeNatAbs (matrixGt_9 e) - l * primrecSucc (matrixGt_9 e) := fun e e' he _ hNeInProof => by
    obtain ⟨hLtIrreflStrictBound, -, l, hl, hg⟩ := LenNegNegIffPosTheory.lenIdentity_5 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [matrixGt_9] at hNeInProof ⊢
    rw [hLtIrreflStrictBound]
    exact ⟨by simpa using hNeInProof, this.1, l, hl, this.2⟩
  have hZModIdentity_9 : ∀ e e', C.Edge e e' → e.1 ∈ P → dirInProof_19 e ≠ 0 → dirInProof_19 e' ≠ 0 ∧ primrecSucc (dirInProof_19 e') = -primrecSucc (dirInProof_19 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ logLeNatAbs (dirInProof_19 e') = logLeNatAbs (dirInProof_19 e) - l * primrecSucc (dirInProof_19 e) := fun e e' he _ hNeInProof => by
    obtain ⟨hLtIrreflStrictBound, hδ, l, hl, hg⟩ := LenNegNegIffPosTheory.lenIdentity_5 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [dirInProof_19] at hNeInProof ⊢
    rw [hLtIrreflStrictBound, hδ]
    exact ⟨by simpa using hNeInProof, this.1, l, hl, this.2⟩
  have h3 : ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ primrecSucc (matrixGt_9 ⟨z, d⟩) ∧ 0 ≤ primrecSucc (dirInProof_19 ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact LenNegNegIffPosTheory.primrecSuccNonneg_66 hs hB (C.S z) (C.q z d) d h b hb
    · exact LenNegNegIffPosTheory.primrecSuccNonneg_19 hs hu (C.S z) (hN z) hEZ d (C.q z d) h b hb
        (by rw [hPullIdentity z hz d]; exact hY0Impl) (by rw [hPullIdentity z hz d]; exact hEdge_8)
  have h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → matrixGt_9 e' < 1 ∧ dirInProof_19 e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : logLeNatAbs ((C.S e'.1).finsuppStrictBound (b 0)) = logLeNatAbs ((C.S e'.1).finsuppStrictBound (b 1)) := by
      by_contra hNeInProof
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, hNeInProof, e.2, e'.2, he⟩)
    obtain ⟨hLtIrreflStrictBound, -, l, hl, hg⟩ := LenNegNegIffPosTheory.lenIdentity_5 hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0 : logLeNatAbs ((C.S e'.1).w e'.2 (sumIdentityUnfoldEq ((C.S e'.1).w e'.2) b 0 / sumIdentityUnfoldEq ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [hcoordEach, hQ', sub_self, abs_zero, neg_zero]
    have hneg : logLeNatAbs ((C.S e.1).w e.2 (sumIdentityUnfoldEq ((C.S e.1).w e.2) b 0 / sumIdentityUnfoldEq ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [hcoordEach]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have hPrimrecSuccEqZero_8 : primrecSucc ((C.S e'.1).w e'.2 (sumIdentityUnfoldEq ((C.S e'.1).w e'.2) b 0 / sumIdentityUnfoldEq ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [hLtIrreflStrictBound, ho]
      intro h
      rw [neg_eq_zero] at h
      have h0Impl := h0
      rw [hLtIrreflStrictBound, hlg, h] at h0Impl
      simp only [Int.cast_zero, mul_zero, sub_zero] at h0Impl
      linarith
    exact LenNegNegIffPosTheory.powLtMvPolynomial hs (C.S e'.1) (hN e'.1) e'.2 b hb (hlt1 _ _ hPrimrecSuccEqZero_8) h0
  have hT : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → matrixGt_9 e ≠ 0 → logLeNatAbs (matrixGt_9 e) < 0 := by
    refine LenNegNegIffPosTheory.valueNeg_3 C P matrixGt_9 (fun z hz d hNeInProof _ => ?_) hPowEqLeTrans_3 (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (LenNegNegIffPosTheory.notAddIdentity hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have hvImpl : ∀ d', matrixGt_9 ⟨z, d'⟩ = (C.S z).w d' (sumIdentityUnfoldEq (C.S z).finsuppStrictBound b 0 / sumIdentityUnfoldEq (C.S z).finsuppStrictBound b 1 *
        tA D (sumIdentityUnfoldEq (C.S z).finsuppStrictBound b) ^ 8) := fun d' => by simp only [matrixGt_9]; rw [hc d']
    simp only [hvImpl] at hNeInProof ⊢
    exact ⟨fun d' => ⟨by simpa using hNeInProof, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => LenNegNegIffPosTheory.primrecSuccEqZero_88 (C.S z) _ h⟩
  have hJImpl : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → dirInProof_19 e ≠ 0 → logLeNatAbs (dirInProof_19 e) < 0 := by
    refine LenNegNegIffPosTheory.valueNeg_3 C P dirInProof_19 (fun z hz d hNeInProof hlg => ?_) hZModIdentity_9 (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (LenNegNegIffPosTheory.notAddIdentity hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := sumIdentityUnfoldEq (C.S z).finsuppStrictBound b with hb'
    have hvImpl : ∀ d', dirInProof_19 ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1 * mvPolynomialInProof_56 D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [dirInProof_19]; rw [hc d']
    have hA : (C.S z).finsuppStrictBound (b' 0 / b' 1) < 1 := by
      refine LenNegNegIffPosTheory.aLtOne_6 ?_
      rw [(LenNegNegIffPosTheory.subIdentity_237 _ b (hb0Impl 0) (hb0Impl 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht : (C.S z).finsuppStrictBound (b' 0 / b' 1 * tA D b' ^ 8) < 1 := by
      by_cases h0 : b' 0 / b' 1 * tA D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have hvT : matrixGt_9 ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1 * tA D b' ^ 8) := by simp only [matrixGt_9]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [hvT]; simpa using h0)
      rw [hvT, (C.S z).size] at this
      exact LenNegNegIffPosTheory.aLtOne_6 this
    rw [hvImpl] at hNeInProof hlg
    have hj : 1 ≤ (C.S z).finsuppStrictBound (b' 0 / b' 1 * mvPolynomialInProof_56 D ((C.S z).δ d) b' ^ 8) :=
      LenNegNegIffPosTheory.oneLeA_4 (by simpa using hNeInProof) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).hPrimrecSuccEqZero _)
    have hu' : ∀ i, b' i ≠ 0 := hsbImpl _
    have key := LenNegNegIffPosTheory.mvPolynomialIdentity_623 (C.S z) b' hu' hA ht d hj
    simp only [hvImpl, key]
    exact ⟨fun d' => ⟨by simpa using hNeInProof, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => LenNegNegIffPosTheory.primrecSuccEqZero_88 (C.S z) _ h⟩
  have hyP : y ∈ P := Relation.ReflTransGen.refl
  show dirInProof_19 ⟨y, d'⟩ < 1
  by_cases h0 : dirInProof_19 ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact LenNegNegIffPosTheory.aLtOne_6 (hJImpl ⟨y, d'⟩ hyP h0)

theorem subIdentity_251 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have := mulBoundInProof_5 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith

theorem primrecSuccIdentity_147 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  have := primrecSuccIdentity (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega

theorem powNeZeroDisch {a0 a1 a3 T J t Θ Y Z : Γ} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0)
    (hT : T ≠ 0) (hJImpl : J ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0) (hPrimrecSuccEqZero_12 : primrecSucc t = 0) (hPrimrecSuccEqZero_17 : primrecSucc Θ = 0)
    (hY : Y = a0 * a1 * (T * J / t ^ 2) ^ 4 / a3 ^ 2)
    (hZImpl : Z = a0 * a1 * (T ^ 2 / t ^ 3) ^ 4 / a3 ^ 2)
    (hq : a1 / a3 = Θ) (hj : a0 / a1 * J ^ 8 < 1) (hZLePow : Z ≤ (t ^ 3) ^ 4 * Θ ^ 2)
    (intermediateFieldAdjoin_53 : t ^ 4 * Θ ^ 2 ≤ Y) (hPrimrecSuccEqZero_16 : primrecSucc Y = 0) : False := by
  have nz : ∀ {x : Γ}, x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := fun h n => pow_ne_zero n h
  have hLLeY : logLeNatAbs Y = logLeNatAbs a0 + logLeNatAbs a1 + 4 * (logLeNatAbs T + logLeNatAbs J - 2 * logLeNatAbs t) - 2 * logLeNatAbs a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, hJImpl, ht]) only [subIdentity_251, mulBoundInProof_5, subEqCard_2]
    push_cast; ring
  have hAboveEqAboveBound : primrecSucc Y = primrecSucc a0 + primrecSucc a1 + 4 * (primrecSucc T + primrecSucc J - 2 * primrecSucc t) - 2 * primrecSucc a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, hJImpl, ht]) only [primrecSuccIdentity_147, primrecSuccIdentity, primrecSuccIdentity_2]
    push_cast; ring
  have hLogEqLogLeSubOneOfPos_2 : logLeNatAbs Z = logLeNatAbs a0 + logLeNatAbs a1 + 4 * (2 * logLeNatAbs T - 3 * logLeNatAbs t) - 2 * logLeNatAbs a3 := by
    rw [hZImpl]
    simp (disch := simp [h0, h1, h3, hT, hJImpl, ht]) only [subIdentity_251, mulBoundInProof_5, subEqCard_2]
    push_cast; ring
  have hWithZeroIdentity_4 : primrecSucc Z = primrecSucc a0 + primrecSucc a1 + 4 * (2 * primrecSucc T - 3 * primrecSucc t) - 2 * primrecSucc a3 := by
    rw [hZImpl]
    simp (disch := simp [h0, h1, h3, hT, hJImpl, ht]) only [primrecSuccIdentity_147, primrecSuccIdentity, primrecSuccIdentity_2]
    push_cast; ring
  have hlq : logLeNatAbs Θ = logLeNatAbs a1 - logLeNatAbs a3 := by rw [← hq, subIdentity_251 h1 h3]
  have hLogEqMulNonneg_5 : primrecSucc Θ = primrecSucc a1 - primrecSucc a3 := by rw [← hq, primrecSuccIdentity_147 h1 h3]
  have hA0Impl : a0 / a1 * J ^ 8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz hJImpl _)
  have hlAImpl : logLeNatAbs (a0 / a1 * J ^ 8) = logLeNatAbs a0 - logLeNatAbs a1 + 8 * logLeNatAbs J := by
    simp (disch := simp [h0, h1, h3, hT, hJImpl, ht]) only [subIdentity_251, mulBoundInProof_5, subEqCard_2]
    push_cast; ring
  have subringIdentity_60 : primrecSucc (a0 / a1 * J ^ 8) = primrecSucc a0 - primrecSucc a1 + 8 * primrecSucc J := by
    simp (disch := simp [h0, h1, h3, hT, hJImpl, ht]) only [primrecSuccIdentity_147, primrecSuccIdentity, primrecSuccIdentity_2]
    push_cast; ring
  have hC0Impl : (t ^ 3) ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0 : t ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have hY0Impl : Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT hJImpl) (nz ht _)) _)) (nz h3 _)
  have hZ0 : Z ≠ 0 := by
    rw [hZImpl]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have hContDiffAtIdentity : logLeNatAbs ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * logLeNatAbs t + 2 * logLeNatAbs Θ := by
    simp (disch := simp [ht, hΘ]) only [mulBoundInProof_5, subEqCard_2]
    push_cast; ring
  have hPrimrecSuccIdentity_3 : primrecSucc ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * primrecSucc t + 2 * primrecSucc Θ := by
    simp (disch := simp [ht, hΘ]) only [primrecSuccIdentity, primrecSuccIdentity_2]
    push_cast; ring
  have hlB : logLeNatAbs (t ^ 4 * Θ ^ 2) = 4 * logLeNatAbs t + 2 * logLeNatAbs Θ := by
    simp (disch := simp [ht, hΘ]) only [mulBoundInProof_5, subEqCard_2]
    push_cast; ring
  have e1 := (multiplicativeIff hZ0 hC0Impl).1 hZLePow
  have e2 := (multiplicativeIff hB0 hY0Impl).1 intermediateFieldAdjoin_53
  have e3Impl := (primrecSuccIff hA0Impl one_ne_zero).1 hj
  rw [valueEqZero_15, normRightCongrRight] at e3Impl
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases e3Impl with e3Impl | ⟨e3Impl, f3Impl⟩ <;>
    linarith

theorem finCasesEquivEq_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat (sumIdentityUnfoldEq w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sumIdentityUnfoldEq, existsFrameFlat, h1, h2, Equiv.swap_apply_def]

theorem compApplyPermEq_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, sumIdentityUnfoldEq w b i = b j) ∧ ∃ j, sumIdentityUnfoldEq w b j = b i := by
  simp only [sumIdentityUnfoldEq, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem addIdentity_1115 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sumIdentityUnfoldEq w b 0) ≤ w (sumIdentityUnfoldEq w b 1) ∧ w (sumIdentityUnfoldEq w b 2) ≤ w (sumIdentityUnfoldEq w b 3) ∧
      sumIdentityUnfoldEq w b 0 + sumIdentityUnfoldEq w b 1 = b 0 + b 1 := by
  simp only [sumIdentityUnfoldEq, Function.comp_apply]
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]

theorem charZeroCharZeroOfInjectiveAlgebra_45 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.SubMatrixRelEqCases D u) (hu : PlacePrimrecSuccCondition K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : DualNumberInProof 2 K F D) (hN : PrimrecSuccOneCondition u S L Θ) (hEZ : PrimrecSuccMaxCondition)
    (b : Fin 4 → F) (hb : b ∈ [u, existsFrameFlat u]) (d : S.Dir) (q : F → F) (hend : ValuationPlaceCondition S q (univImageUniv_2 D (S.δ
        d) u) d)
    (hZE : PrimrecSuccCondition u S Θ d)
    (intermediateFieldAdjoin_53 : S.w d 2 ^ 4 * Θ ^ 2 ≤ maxMatrix D (S.w d) (S.δ d) b) (fromBlocksEqCardIdentity : primrecSucc (maxMatrix D (S.w d) (S.δ d) b) = 0)
    (subgroupZMod_3 : primrecSucc (S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1)) ≠ 0)
    (hj : S.w d (sumIdentityUnfoldEq (S.w d) b 0 / sumIdentityUnfoldEq (S.w d) b 1 * mvPolynomialInProof_56 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b) ^ 8) < 1) : False
        := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, hFrameIdentity_4, hEdge_9, -, -, hOne⟩ := hN'
  obtain ⟨-, hMaxEqBy_28, hH, hHImpl⟩ := hOne d
  have hE := (hEZ K F D u hs S L Θ hN hu d q hend)
  have hPowEqOnePow : S.finsuppStrictBound 8 = S.w d 8 := by
    have hMulEqLeTrans : (8 : F) ≠ 0 := by norm_num
    refine aEqB_8 (by simp [hMulEqLeTrans]) (by simp [hMulEqLeTrans]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.hPrimrecSuccEqZero, this]
  have hPrimrecSuccIdentity_10 : primrecSucc (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := sumIdentityUnfoldEq w b with hc
  have hmem : c ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, finCasesEquivEq_3]; simp
  have argumentInProof_16 : SubDegLowFlagData D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have hEdge_6 : ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (compApplyPermEq_2 w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hEdge_7 : ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (compApplyPermEq_2 w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (compApplyPermEq_2 w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have hNeInProof : ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hEdge_6 i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨h01Impl, h23, hsum⟩ := addIdentity_1115 w b
  have hlt : w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne h01Impl fun h => subgroupZMod_3 ?_
    rw [map_div₀, h, div_self (hNeInProof 1), normRightCongrRight]
  have haddImpl : w (c 0 + c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0 + c 1) = w (u 0 + u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : existsFrameFlat u 0 + existsFrameFlat u 1 = -(u 0 + u 1) := by
        simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13 : w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax : maxCoordinateValuation w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := hEdge_7 k
      rw [← hi]
      fin_cases i
      exacts [h01Impl, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', haddImpl] at hMaxEqBy_28
    exact absurd (hMaxEqBy_28.trans_le hmax) (lt_irrefl _)
  have h3 : w (c 3) = maxCoordinateValuation w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [h01Impl.trans h13, h13, h23, le_rfl])
  have hq : w (c 1 / c 3) = Θ := by
    have := (argumentInProof_16 h3).2.2.2.2
    rwa [if_neg (by rw [haddImpl]; exact lt_irrefl _)] at this
  have h2 : w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hY0Impl : maxInProof D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hFrameIdentity_4))) intermediateFieldAdjoin_53).ne'
  obtain ⟨-, -, -, h8Impl⟩ := hE c hmem
  obtain ⟨hSubgroupZMod, hYEqInl⟩ := h8Impl subgroupZMod_3 hY0Impl fromBlocksEqCardIdentity
  have hZIdentity := hZE c hmem hSubgroupZMod
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hMapPowIdentity : w 8 = w 2 ^ 3 := by rw [← map_pow]; norm_num
  have hT : w (tA D c) ≠ 0 := fun h => hY0Impl (by rw [hYEqInl]; simp [h])
  have hJImpl : w (mvPolynomialInProof_56 D δ c) ≠ 0 := fun h => hY0Impl (by rw [hYEqInl]; simp [h])
  refine powNeZeroDisch (Y := maxInProof D w δ c) (Z := w (c 0 * c 1 * (tA D c ^ 2 / 8) ^ 4 / c 3 ^ 2))
      (hNeInProof 0) (hNeInProof 1) (hNeInProof 3) hT hJImpl h2 hFrameIdentity_4
    hPrimrecSuccIdentity_10 hEdge_9 ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ intermediateFieldAdjoin_53 fromBlocksEqCardIdentity
  · rw [hYEqInl]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, hMapPowIdentity]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [hPowEqOnePow, hMapPowIdentity] at hZIdentity


end LenNegNegIffPosTheory_2

theorem matrixBound_214 : PlaceMaxCondition_5 := by
  intro hClosedBallMembership_2 edgeInProof_8 hPowIdentity_50 hEZ K F _ _ _ _ _ D u hs hu B hB C L Θ hallImpl
  have hN : ∀ x, PrimrecSuccOneCondition u (C.S x) L Θ := fun x => (hallImpl x).1
  have hZImpl : ∀ x, DirPrimrecSuccCondition u (C.S x) Θ := fun x => (hallImpl x).2.1
  obtain ⟨x, hM, hx⟩ := LenNegNegIffPosTheory_2.matrixBound_275 hs hu hB C hN hZImpl hClosedBallMembership_2 edgeInProof_8 hEZ
  have hT := LenNegNegIffPosTheory_2.mulNeZeroPowNeZero_4 hs hu hB C hN hZImpl hClosedBallMembership_2 hEZ x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := hPowIdentity_50 K F D u hs (C.S x) L Θ (hN x) (hZImpl x) hT hM
  obtain ⟨y, d', hend, hNLtE, hMaxMatrixIdentity, intermediateFieldAdjoin_53, fromBlocksEqCardIdentity, subgroupZMod_3⟩ :=
    LenNegNegIffPosTheory_2.edgeEqMatrix hs hu hB C hN hZImpl hClosedBallMembership_2 edgeInProof_8 hEZ x hM hx b hb d hlt hya
  exact LenNegNegIffPosTheory_2.charZeroCharZeroOfInjectiveAlgebra_45 hs hu (C.S y) (hN y) hEZ b hb d' (C.q y d') hend
    (((hallImpl y).2.2 d').resolve_left hNLtE) intermediateFieldAdjoin_53 fromBlocksEqCardIdentity subgroupZMod_3
    (LenNegNegIffPosTheory_2.mvPolynomialLtOne_16 hs hu hB C hN hZImpl hClosedBallMembership_2 edgeInProof_8 hEZ x hM hx b hb y d' hend hMaxMatrixIdentity subgroupZMod_3)

end Arithmetic.FourTermFunctionFields
