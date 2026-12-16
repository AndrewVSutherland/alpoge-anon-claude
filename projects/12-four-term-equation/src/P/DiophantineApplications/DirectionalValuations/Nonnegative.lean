import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace primrecSucc_2

def FrameCondition (b : ℤ) (γ : Γ) : Prop := γ = 0 ∨ b ≤ primrecSucc γ

theorem primrecSuccEqOfLex (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, primrecSuccEqOfLex, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_mul, ofLex_add, Prod.snd_add]; ring

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primrecSuccEqOfLex]; simp

theorem primrecSuccIdentity_4 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  have h := primrecSuccIdentity hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, normRightCongrRight] at h; linarith

theorem primrecSuccIdentity_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  rw [div_eq_mul_inv, primrecSuccIdentity hx (inv_ne_zero hy), primrecSuccIdentity_4 hy]; ring

theorem primrecSuccIdentity_2 {x : Γ} (hx : x ≠ 0) (k : ℕ) : primrecSucc (x ^ k) = k * primrecSucc x := by
  induction k with
  | zero => simp [normRightCongrRight]
  | succ k ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem primrecSuccBound_26 {x y : Γ} (hx : x ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (h : x ≤ y) : primrecSucc y ≤ primrecSucc x := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [primrecSuccEqOfLex, primrecSuccEqOfLex]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [logLeNatAbs] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]

theorem FrameCondition.mul {b c : ℤ} {x y : Γ} (hx : FrameCondition b x) (hy : FrameCondition c y) : FrameCondition (b + c) (x * y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  by_cases h1 : y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [primrecSuccIdentity h0 h1]; omega

theorem FrameCondition.pow {b : ℤ} {x : Γ} (hx : FrameCondition b x) (k : ℕ) : FrameCondition (k * b) (x ^ k) := by
  by_cases h0 : x = 0
  · rcases k with _ | k
    · right; simp [normRightCongrRight]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [primrecSuccIdentity_2 h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem FrameCondition.evalLePow {b c : ℤ} {x y : Γ} (hx : FrameCondition b x) (hy : y ≠ 0) (hc : primrecSucc y ≤ c) :
    FrameCondition (b - c) (x / y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [primrecSuccIdentity_5 h0 hy]; omega

theorem FrameCondition.max {b : ℤ} {x y : Γ} (hx : FrameCondition b x) (hy : FrameCondition b y) : FrameCondition b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem FrameCondition.mono {b c : ℤ} {x : Γ} (hx : FrameCondition b x) (h : c ≤ b) : FrameCondition c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega

theorem FrameCondition.submoduleEqTop {ι : Type} [Fintype ι] [Nonempty ι] {b : ℤ} {f : ι → Γ} (h : ∀ i, FrameCondition b (f i)) :
    FrameCondition b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i

theorem FrameCondition.lamInProof_2 {b : ℤ} {x y : Γ} (hl : logLeNatAbs x = logLeNatAbs y) (h : x ≤ y) (hy : FrameCondition b y) : FrameCondition b x := by
  by_cases hx : x = 0; · left; exact hx
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := primrecSuccBound_26 hx hl h; omega

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by
  unfold logLeNatAbs; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)

theorem FrameCondition.add (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {b : ℤ} {x y : F} (hx : FrameCondition b (v x)) (hy : FrameCondition b (v y)) :
    FrameCondition b (v (x + y)) := by
  have hm : logLeNatAbs (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, hvImpl]
  exact FrameCondition.lamInProof_2 (by rw [hvImpl, hm]) (v.map_add x y) (FrameCondition.max hx hy)

theorem FrameCondition.existsCharZeroIsAlgClosed {b : ℤ} {x : F} (hx : FrameCondition b (v x)) : FrameCondition b (v (-x)) := by
  rwa [Valuation.map_neg]

theorem FrameCondition.intermediateFieldGt (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {b : ℤ} {x y : F} (hx : FrameCondition b (v x)) (hy : FrameCondition b (v y)) :
    FrameCondition b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact FrameCondition.add v hvImpl hx (FrameCondition.existsCharZeroIsAlgClosed v hy)

theorem FrameCondition.self (x : Γ) : FrameCondition (primrecSucc x) x := Or.inr le_rfl

theorem primrecSuccNonneg_43 (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {x : F} (hx : x ≠ 0) (h : v x ≤ 1) : 0 ≤ primrecSucc (v x) := by
  have := primrecSuccBound_26 ((v.ne_zero_iff).mpr hx) (by rw [hvImpl, valueEqZero_15]) h
  rw [normRightCongrRight] at this; exact this

theorem primrecSuccIdentity_59 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (v (x * y)) = primrecSucc (v x) + primrecSucc (v y) := by
  rw [v.map_mul, primrecSuccIdentity ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

theorem primrecSuccIdentity_124 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (v (x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [v.map_div, primrecSuccIdentity_5 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

variable (D : Derivation K F F) (n e : ℤ)

theorem minMax_12 (hD : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧
    n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g)) {x : F} (hx : x ≠ 0) :
    FrameCondition (n - min e (max (primrecSucc (v x)) (-primrecSucc (v x)))) (v (subringIdentity D x)) := by
  by_cases h0 : D x = 0; · left; simp [subringIdentity, h0]
  right
  have hom : primrecSucc (v (subringIdentity D x)) = primrecSucc (v (D x)) - primrecSucc (v x) := primrecSuccIdentity_124 v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (primrecSucc (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have hDi : D x⁻¹ = -(D x / x ^ 2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have hNegNeZeroDistinct_2 : D x⁻¹ ≠ 0 := by rw [hDi]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have hviImpl : primrecSucc (v x⁻¹) = -primrecSucc (v x) := by
      rw [v.map_inv, primrecSuccIdentity_4 ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ hNegNeZeroDistinct_2).1 (by omega)
    rw [hDi, Valuation.map_neg, v.map_div, v.map_pow,
      primrecSuccIdentity_5 ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      primrecSuccIdentity_2 ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega

end V

section J
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
  (D : Derivation K F F) (δ : F → F) (n e : ℤ)

def rangeLeStar (o : ℤ) : ℤ := n - min e (Max.max o (-o))

theorem neZeroIff (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g) {g : F} (hg : g ≠ 0) :
    FrameCondition 0 (v (δ g / g)) := by
  by_cases h0 : δ g = 0; · left; simp [h0]
  right; rw [primrecSuccIdentity_124 v h0 hg]
  have := primrecSuccBound_26 ((v.ne_zero_iff).mpr h0) (by rw [hvImpl, hvImpl]) (hδ g); omega

theorem minPrimrecSucc (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (h2 : (2 : F) ≠ 0) (hPrimrecSuccEqZero_2 : primrecSucc (v 2) = 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    FrameCondition (min (rangeLeStar n e (primrecSucc (v g))) (rangeLeStar n e (primrecSucc (v h)))) (v (jjImpl D δ g h)) := by
  have hs : symbol D δ g h = δ g / g * subringIdentity D h - δ h / h * subringIdentity D g := by
    simp only [symbol, subringIdentity]; field_simp
  have a1 : FrameCondition (rangeLeStar n e (primrecSucc (v h))) (v (δ g / g * subringIdentity D h)) := by
    rw [v.map_mul]; simpa [rangeLeStar] using FrameCondition.mul (neZeroIff v δ hvImpl hδ hg) (minMax_12 v D n e hD hh)
  have a2 : FrameCondition (rangeLeStar n e (primrecSucc (v g))) (v (δ h / h * subringIdentity D g)) := by
    rw [v.map_mul]; simpa [rangeLeStar] using FrameCondition.mul (neZeroIff v δ hvImpl hδ hh) (minMax_12 v D n e hD hg)
  have a3 := FrameCondition.intermediateFieldGt v hvImpl (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := FrameCondition.evalLePow a3 ((v.ne_zero_iff).mpr h2) (le_of_eq hPrimrecSuccEqZero_2)
  rw [← v.map_div] at this; simpa [jjImpl] using this

end J

section M
variable {F : Type} [Field F]

theorem getMemUnivImage_2 (L : List F) (p : Fin L.length) : L.get p ∈ univImage 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem univImageMembership_3 (L : List F) : (1 : F) ∈ univImage 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩

theorem getMemUnivImage (L : List F) (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ univImage 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]

theorem xMemUnivImage {L : List F} {x : F} (hx : x ∈ L) : x ∈ univImage 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact getMemUnivImage_2 L p

theorem univImageMembership_8 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) :
    x / y ∈ univImage 400 L := by
  by_cases hxy : x = y
  · rw [hxy, div_self hy0]; exact univImageMembership_3 L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact getMemUnivImage L p q (fun h => hxy (by rw [h]))

end M

section G
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
  (u : Fin 4 → F)

theorem subringClosure (i : Fin 4) : u i ∈ rangeEqTop D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem addMembership_32 (i j : Fin 4) : u i + u j ∈ rangeEqTop D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem arithmeticMemR_4 (i j : Fin 4) : subringIdentity D (u i / u j) ∈ rangeEqTop D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem arithmeticMemR_2 (i j k : Fin 4) : jjImpl D δ (u i / u k) (u j / u k) ∈ rangeEqTop D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem arithmeticMemR_3 (i : Fin 3) : nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ rangeEqTop D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end G

section S
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure ValuationCondition (v w : Valuation F Γ) (D : Derivation K F F) (δ : F → F) (n e a m0 : ℤ)
    (u : Fin 4 → F) : Prop where
  hvImpl : ∀ g, logLeNatAbs (v g) = 0
  bindEqAdd : SubMatrixRelEqCases D u
  he : 0 ≤ e
  ha : 0 ≤ a
  hD : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  h2 : (2 : F) ≠ 0
  hPrimrecSuccEqZero_2 : primrecSucc (v 2) = 0
  t1 : ∀ i, primrecSucc (w (u i)) = primrecSucc (v (u i))
  t2 : ∀ i j, primrecSucc (w (u i + u j)) = primrecSucc (v (u i + u j))
  t3Impl : ∀ i j, primrecSucc (w (subringIdentity D (u i / u j))) = primrecSucc (v (subringIdentity D (u i / u j)))
  univPiFinset : ∀ i j k, primrecSucc (w (jjImpl D δ (u i / u k) (u j / u k))) = primrecSucc (v (jjImpl D δ (u i / u k) (u j / u k)))
  x1 : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  x2Impl : ∀ i j k, w ((u i + u j) / u k) ≤ 1 → v ((u i + u j) / u k) ≤ 1
  hnA : primrecSucc (maxCoordinateValuation w u) = m0
  ord : ∀ i, primrecSucc (v (u i)) - m0 = 0 ∨ a ≤ primrecSucc (v (u i)) - m0

theorem maxIdentityEq (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem arithmeticLevelSeven {D : Derivation K F F} {u : Fin 4 → F} (h : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem ValuationCondition.cardLeFactorial {v w : Valuation F Γ} {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ}
    {u : Fin 4 → F} (h : ValuationCondition v w D δ n e a m0 u) (σ : Perm (Fin 4)) :
    ValuationCondition v w D δ n e a m0 (u ∘ σ) where
  hvImpl := h.hvImpl
  bindEqAdd := arithmeticLevelSeven h.bindEqAdd σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  hPrimrecSuccEqZero_2 := h.hPrimrecSuccEqZero_2
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  t3Impl i j := h.t3Impl (σ i) (σ j)
  univPiFinset i j k := h.univPiFinset (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  x2Impl i j k := h.x2Impl (σ i) (σ j) (σ k)
  hnA := by rw [maxIdentityEq]; exact h.hnA
  ord i := h.ord (σ i)

theorem FrameCondition.algebraicIndependentEqZero {v w : Valuation F Γ} {b : ℤ} {x : F} (ht : primrecSucc (w x) = primrecSucc (v x)) (h : FrameCondition b (v x)) :
    FrameCondition b (w x) := by
  by_cases hx : x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega

end S

section D
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem ValuationCondition.valueNeZero_523 (h : ValuationCondition v w D δ n e a m0 u) : maxCoordinateValuation w u ≠ 0 := by
  have : w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.bindEqAdd.ne 0))) this)

theorem ValuationCondition.aevalIff (h : ValuationCondition v w D δ n e a m0 u) : ∃ j, primrecSucc (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold FourTermSeventhPowers.maxCoordinateValuation; rw [hj]

theorem ValuationCondition.aIdentity (h : ValuationCondition v w D δ n e a m0 u) (i : Fin 4) : 0 ≤ primrecSucc (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]

theorem ValuationCondition.minLePrimrecSucc (h : ValuationCondition v w D δ n e a m0 u) {x y : F} (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (primrecSucc (v x)) (primrecSucc (v y)) ≤ primrecSucc (v (x + y)) := by
  have := FrameCondition.add v h.hvImpl ((FrameCondition.self (v x)).mono (min_le_left _ _))
    ((FrameCondition.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'

theorem ValuationCondition.minLePrimrecSucc_3 (h : ValuationCondition v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (primrecSucc (v (u i))) (primrecSucc (v (u j))) ≤ primrecSucc (v (u i + u j)) :=
  h.minLePrimrecSucc (h.bindEqAdd.ne i) (h.bindEqAdd.ne j) (h.bindEqAdd.off i j hij)

theorem ValuationCondition.triImpl (h : ValuationCondition v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (primrecSucc (v (u i + u j))) (primrecSucc (v (u j))) ≤ primrecSucc (v (u i)) := by
  have := h.minLePrimrecSucc (h.bindEqAdd.off i j hij) (neg_ne_zero.mpr (h.bindEqAdd.ne j)) (by simpa using h.bindEqAdd.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this

theorem ValuationCondition.topInProof (h : ValuationCondition v w D δ n e a m0 u) : u 0 + u 1 = -(u 2 + u 3) := by
  have := h.bindEqAdd.eq; rw [Fin.sum_univ_four] at this; linear_combination this

theorem ValuationCondition.aevalIdentity_8 (h : ValuationCondition v w D δ n e a m0 u) :
    ¬ (0 < primrecSucc (v (u 0)) - m0 ∧ 0 < primrecSucc (v (u 1)) - m0 ∧ 0 < primrecSucc (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2 : u 2 = -(u 0 + u 1 + u 3) := by
    have := h.bindEqAdd.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l : ∀ i, 0 < primrecSucc (v (u i)) - m0 → FrameCondition (m0 + 1) (v (u i)) := fun i hi => by
    right; omega
  have := FrameCondition.existsCharZeroIsAlgClosed v (FrameCondition.add v h.hvImpl (FrameCondition.add v h.hvImpl (l 0 h0) (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.bindEqAdd.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.aevalIff
  have := h.aIdentity 0; have := h.aIdentity 1; have := h.aIdentity 2; have := h.aIdentity 3
  fin_cases j <;> simp at hj <;> omega

end D

section C
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem ValuationCondition.primrecSuccLeMul (h : ValuationCondition v w D δ n e a m0 u) (k : ℕ) : primrecSucc (maxCoordinateValuation w u ^ k) ≤ k * m0 := by
  rw [primrecSuccIdentity_2 h.valueNeZero_523, h.hnA]

theorem ValuationCondition.primrecSucc_4 (h : ValuationCondition v w D δ n e a m0 u) (i : Fin 4) : FrameCondition (primrecSucc (v (u i))) (w (u i)) := by
  have := FrameCondition.self (w (u i)); rwa [h.t1] at this

theorem ValuationCondition.primrecSuccSubringIdentity (h : ValuationCondition v w D δ n e a m0 u) (i j : Fin 4) :
    FrameCondition (rangeLeStar n e (primrecSucc (v (u i)) - primrecSucc (v (u j)))) (w (subringIdentity D (u i / u j))) := by
  refine FrameCondition.algebraicIndependentEqZero (h.t3Impl i j) ?_
  have := minMax_12 v D n e h.hD (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j))
  rwa [primrecSuccIdentity_124 v (h.bindEqAdd.ne i) (h.bindEqAdd.ne j)] at this

theorem ValuationCondition.pp (h : ValuationCondition v w D δ n e a m0 u) (i j : Fin 4) :
    FrameCondition (7 * n + min (a - 7 * e) 0) (LevelSeven.pp D w u i j) := by
  unfold LevelSeven.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (FrameCondition.evalLePow (((h.primrecSucc_4 i).mul (h.primrecSucc_4 j)).mul ((h.primrecSuccSubringIdentity i j).pow 7)) (pow_ne_zero 2 h.valueNeZero_523)
    (h.primrecSuccLeMul 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [rangeLeStar]; push_cast; omega

theorem ValuationCondition.maxWronskianRatio (h : ValuationCondition v w D δ n e a m0 u) : FrameCondition (7 * n + min (a - 7 * e) 0) (LevelSeven.maxWronskianRatio D w u) :=
  FrameCondition.submoduleEqTop fun c => h.pp c.1 c.2

theorem ValuationCondition.pairedWronskianRatio (h : ValuationCondition v w D δ n e a m0 u) : FrameCondition (7 * n + min (a - 7 * e) 0) (LevelSeven.pairedWronskianRatio D w u) :=
  FrameCondition.max (h.pp 0 1) (h.pp 2 3)

theorem ValuationCondition.levelSevenNeZero (h : ValuationCondition v w D δ n e a m0 u) : LevelSeven.maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.bindEqAdd.atTopAlgebraMap
  have hp : LevelSeven.pp D w u i j ≠ 0 := by
    unfold LevelSeven.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.valueNeZero_523)
    exact mul_ne_zero (mul_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j))))
  have : LevelSeven.pp D w u i j ≤ LevelSeven.maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)

theorem ValuationCondition.primrecSucc_3 (h : ValuationCondition v w D δ n e a m0 u) :
    FrameCondition (primrecSucc (v (u 0)) + primrecSucc (v (u 1)) + primrecSucc (v (u 2)) + primrecSucc (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.primrecSucc_4 0).mul (h.primrecSucc_4 1)).mul (h.primrecSucc_4 2)).mul (h.primrecSucc_4 3)

theorem ValuationCondition.minPrimrecSucc_2 (h : ValuationCondition v w D δ n e a m0 u) (i j k : Fin 4) :
    FrameCondition (min (rangeLeStar n e (primrecSucc (v (u i)) - primrecSucc (v (u k)))) (rangeLeStar n e (primrecSucc (v (u j)) - primrecSucc (v (u k)))))
      (w (jjImpl D δ (u i / u k) (u j / u k))) := by
  refine FrameCondition.algebraicIndependentEqZero (h.univPiFinset i j k) ?_
  have := minPrimrecSucc v D δ n e h.hvImpl h.hδ h.hD h.h2 h.hPrimrecSuccEqZero_2 (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne k))
    (div_ne_zero (h.bindEqAdd.ne j) (h.bindEqAdd.ne k))
  rwa [primrecSuccIdentity_124 v (h.bindEqAdd.ne i) (h.bindEqAdd.ne k), primrecSuccIdentity_124 v (h.bindEqAdd.ne j) (h.bindEqAdd.ne k)] at this

theorem ValuationCondition.matrixIdentityEqToP (h : ValuationCondition v w D δ n e a m0 u) :
    FrameCondition (7 * n + min (a - 7 * e) 0) (LevelSeven.matrixIdentityEqToP D w δ u) := by
  unfold LevelSeven.matrixIdentityEqToP
  rw [w.map_mul, w.map_pow]
  refine (FrameCondition.evalLePow (h.primrecSucc_3.mul ((h.minPrimrecSucc_2 1 2 3).pow 7)) (pow_ne_zero 4 h.valueNeZero_523) (h.primrecSuccLeMul 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.aIdentity 0; have := h.aIdentity 1; have := h.aIdentity 2; have := h.aIdentity 3
  simp only [rangeLeStar]; push_cast; omega

end C

section Z
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem ValuationCondition.primrecSuccEqMin (h : ValuationCondition v w D δ n e a m0 u) (i j : Fin 4) :
    primrecSucc (Max.max (w (u i)) (w (u j))) = min (primrecSucc (v (u i))) (primrecSucc (v (u j))) := by
  have key : ∀ i j, w (u i) ≤ w (u j) → primrecSucc (v (u j)) ≤ primrecSucc (v (u i)) := fun i j hle => by
    have h1 : w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.bindEqAdd.ne j)))]; exact hle
    have := primrecSuccNonneg_43 v h.hvImpl (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j)) (h.x1 i j h1)
    rw [primrecSuccIdentity_124 v (h.bindEqAdd.ne i) (h.bindEqAdd.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega

theorem ValuationCondition.smallerPairValuationRatio (h : ValuationCondition v w D δ n e a m0 u) : smallerPairValuationRatio w u ≠ 0 ∧ 0 ≤ primrecSucc (smallerPairValuationRatio w u) ∧
    primrecSucc (smallerPairValuationRatio w u) ≤ primrecSucc (v (u 0 + u 1)) - m0 := by
  have hm : ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.bindEqAdd.ne _)
  have s1 := h.minLePrimrecSucc_3 (i := 0) (j := 1) (by decide)
  have s2 := h.minLePrimrecSucc_3 (i := 2) (j := 3) (by decide)
  have epsInProof_12 : primrecSucc (v (u 0 + u 1)) = primrecSucc (v (u 2 + u 3)) := by rw [h.topInProof, Valuation.map_neg]
  have := h.aIdentity 0; have := h.aIdentity 1; have := h.aIdentity 2; have := h.aIdentity 3
  unfold FourTermSeventhPowers.smallerPairValuationRatio
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.valueNeZero_523, ?_⟩
    rw [primrecSuccIdentity_5 (hm 0 1) h.valueNeZero_523, h.primrecSuccEqMin, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.valueNeZero_523, ?_⟩
    rw [primrecSuccIdentity_5 (hm 2 3) h.valueNeZero_523, h.primrecSuccEqMin, h.hnA]; omega

theorem ValuationCondition.isOpenMemTarget (h : ValuationCondition v w D δ n e a m0 u) (hN : CondSuccCondition D w u)
    (hj : primrecSucc (w (nonnegativeMaxNonnegative D δ u)) = primrecSucc (v (nonnegativeMaxNonnegative D δ u))) :
    FrameCondition (7 * n + min (a - 7 * e) 0) (w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7) * maxCoordinateValuation w u ^ 3) := by
  have h01Impl : u 0 + u 1 ≠ 0 := h.bindEqAdd.off 0 1 (by decide)
  have cr : ∀ k, w (u 0 + u 1) < w (u k) → primrecSucc (v (u k)) ≤ primrecSucc (v (u 0 + u 1)) := fun k hk => by
    have h1 : w ((u 0 + u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.bindEqAdd.ne k)))]
      exact le_of_lt hk
    have := primrecSuccNonneg_43 v h.hvImpl (div_ne_zero h01Impl (h.bindEqAdd.ne k)) (h.x2Impl 0 1 k h1)
    rw [primrecSuccIdentity_124 v h01Impl (h.bindEqAdd.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have c3Impl := cr 3 hN.2.2
  have hOneBound_32 : FrameCondition (primrecSucc (v (u 0 + u 1)) + min (rangeLeStar n e (primrecSucc (v (u 1)) - primrecSucc (v (u 3))))
      (rangeLeStar n e (primrecSucc (v (u 0 + u 1)) - primrecSucc (v (u 3)))) - (primrecSucc (v (u 1)) + primrecSucc (v (u 3))))
      (v (nonnegativeMaxNonnegative D δ u)) := by
    have := minPrimrecSucc v D δ n e h.hvImpl h.hδ h.hD h.h2 h.hPrimrecSuccEqZero_2 (div_ne_zero (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3))
      (div_ne_zero h01Impl (h.bindEqAdd.ne 3))
    rw [primrecSuccIdentity_124 v (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3), primrecSuccIdentity_124 v h01Impl (h.bindEqAdd.ne 3)] at this
    have hd := FrameCondition.evalLePow ((FrameCondition.self (v (u 0 + u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3)))
      (le_of_eq (primrecSuccIdentity_59 v (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [nonnegativeMaxNonnegative] using hd
  have hw := FrameCondition.algebraicIndependentEqZero hj hOneBound_32
  rw [w.map_mul, w.map_pow]
  refine ((h.primrecSucc_3.mul (hw.pow 7)).mul (FrameCondition.self (maxCoordinateValuation w u ^ 3))).mono ?_
  rw [primrecSuccIdentity_2 h.valueNeZero_523, h.hnA]
  have t := h.triImpl (i := 0) (j := 1) (by decide)
  have s := h.minLePrimrecSucc_3 (i := 0) (j := 1) (by decide)
  have polynomialMvPolynomial := h.aevalIdentity_8
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.aIdentity 0; have := h.aIdentity 1; have := h.aIdentity 2; have := h.aIdentity 3
  simp only [rangeLeStar]; push_cast; omega

end Z

section R
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

omit [Field F] in
theorem equivIdentity_13 (x : Fin 4 → F) :
    existsFrameFlat x = x ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
  funext i; fin_cases i <;> rfl

theorem ValuationCondition.minLevelSeven (h : ValuationCondition v w D δ n e a m0 u)
    (hj : CondSuccCondition D w u → primrecSucc (w (nonnegativeMaxNonnegative D δ u)) = primrecSucc (v (nonnegativeMaxNonnegative D δ u)))
    (valuationCondition_95 : ValuationCondition v w D δ n e a m0 (existsFrameFlat u)) :
    FrameCondition (7 * n + min (a - 7 * e) 0) (LevelSeven.maxNonnegative D w δ u) := by
  unfold LevelSeven.maxNonnegative
  split_ifs with hN
  · exact h.isOpenMemTarget hN (hj hN)
  · exact h.matrixIdentityEqToP
  · exact valuationCondition_95.matrixIdentityEqToP

theorem ValuationCondition.minNeZero_2 (h : ValuationCondition v w D δ n e a m0 u)
    (hj : CondSuccCondition D w u → primrecSucc (w (nonnegativeMaxNonnegative D δ u)) = primrecSucc (v (nonnegativeMaxNonnegative D δ u)))
    (valuationCondition_95 : ValuationCondition v w D δ n e a m0 (existsFrameFlat u)) :
    FrameCondition (14 * (7 * n + min (a - 7 * e) 0)) (LevelSeven.maxNonnegative_2 D w δ u) ∧ LevelSeven.maxNonnegative_2 D w δ u ≠ 0 := by
  obtain ⟨zEqZero_3, semiconjByMatrix, subgroupSubmoduleSubgroup⟩ := h.smallerPairValuationRatio
  have hjs := h.minLevelSeven hj valuationCondition_95
  have h01Impl : u 0 + u 1 ≠ 0 := h.bindEqAdd.off 0 1 (by decide)
  have hX : w (u 0 + u 1) / maxCoordinateValuation w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr h01Impl) h.valueNeZero_523
  have hPrimrecSuccIdentity_21 : primrecSucc (w (u 0 + u 1) / maxCoordinateValuation w u) = primrecSucc (v (u 0 + u 1)) - m0 := by
    rw [primrecSuccIdentity_5 ((w.ne_zero_iff).mpr h01Impl) h.valueNeZero_523, h.t2, h.hnA]
  have hLevelSevenDistinct : ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * LevelSeven.maxWronskianRatio D w u ^ 2 / FourTermSeventhPowers.smallerPairValuationRatio w u ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.levelSevenNeZero))
      (pow_ne_zero _ zEqZero_3))
  have he := h.he; have ha := h.ha
  unfold LevelSeven.maxNonnegative_2
  refine ⟨FrameCondition.max (FrameCondition.max ?_ ?_) (FrameCondition.max ?_ ?_), ?_⟩
  · exact ((h.maxWronskianRatio.mul h.pairedWronskianRatio).pow 7).mono (by push_cast; omega)
  · refine ((FrameCondition.evalLePow (((FrameCondition.self _).pow 7).mul (h.maxWronskianRatio.pow 2)) (pow_ne_zero 5 zEqZero_3)
      (le_of_eq (primrecSuccIdentity_2 zEqZero_3 5))).pow 7).mono ?_
    rw [hPrimrecSuccIdentity_21]; push_cast; omega
  · exact (((((FrameCondition.self (FourTermSeventhPowers.smallerPairValuationRatio w u)).mono semiconjByMatrix).mul h.maxWronskianRatio).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hLevelSevenDistinct) (le_max_of_le_left (le_max_right _ _)))

theorem ValuationCondition.dEqAdd (h : ValuationCondition v w D δ n e a m0 u)
    (hj : ∀ t : Fin 3, CondSuccCondition D w (toFunInvFun t u) →
      primrecSucc (w (nonnegativeMaxNonnegative D δ (toFunInvFun t u))) = primrecSucc (v (nonnegativeMaxNonnegative D δ (toFunInvFun t u)))) :
    FrameCondition (14 * (7 * n + min (a - 7 * e) 0)) (LevelSeven.dEqAdd D w δ u) ∧ LevelSeven.dEqAdd D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold LevelSeven.dEqAdd
  split_ifs with hz
  · have g : ValuationCondition v w D δ n e a m0 (toFunInvFun hz.choose u) := h.cardLeFactorial _
    have ga : ValuationCondition v w D δ n e a m0 (existsFrameFlat (toFunInvFun hz.choose u)) := by
      rw [equivIdentity_13]; exact g.cardLeFactorial _
    exact g.minNeZero_2 (hj _) ga
  · refine ⟨((FrameCondition.max h.maxWronskianRatio (FrameCondition.submoduleEqTop fun k => (h.cardLeFactorial (Equiv.swap 0 k)).matrixIdentityEqToP)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.levelSevenNeZero)
      (le_max_left _ _)))⟩

end R

end primrecSucc_2

theorem primrecSucc_2 : SubmonoidEndPlaceCondition := by
  intro K F _ _ _ _ _ D u aevalElim_16 w δ v n e a hP he ha hD hδ hordImpl hRangeEqBy_2
  have hvImpl : ∀ g, logLeNatAbs (v g) = 0 := hP.1
  have hmem : ∀ g ∈ rangeEqTop D δ u, primrecSucc (w g) = primrecSucc (v g) := fun g hg =>
    (hRangeEqBy_2 g (primrecSucc_2.xMemUnivImage hg)).1
  have hx : ∀ x y, x ∈ rangeEqTop D δ u → y ∈ rangeEqTop D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (hRangeEqBy_2 _ (primrecSucc_2.univImageMembership_8 hx hy hy0)).2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hPrimrecSuccEqZero_2 : primrecSucc (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨mvPowerSeriesDegree, -, hValuationLeOne_2⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨fIff, -, hOneBound_32⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw : ∀ i, primrecSucc (v (u mvPowerSeriesDegree)) ≤ primrecSucc (v (u i)) := fun i => by
    have hle : w (u i) ≤ w (u mvPowerSeriesDegree) := by
      rw [← hValuationLeOne_2]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1 : w (u i / u mvPowerSeriesDegree) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (aevalElim_16.ne mvPowerSeriesDegree)))]; exact hle
    have := primrecSucc_2.primrecSuccNonneg_43 v hvImpl (div_ne_zero (aevalElim_16.ne i) (aevalElim_16.ne mvPowerSeriesDegree))
      (hx _ _ (primrecSucc_2.subringClosure D δ u i) (primrecSucc_2.subringClosure D δ u mvPowerSeriesDegree) (aevalElim_16.ne mvPowerSeriesDegree) h1)
    rw [primrecSucc_2.primrecSuccIdentity_124 v (aevalElim_16.ne i) (aevalElim_16.ne mvPowerSeriesDegree)] at this; omega
  have lv : ∀ i, primrecSucc (v (u fIff)) ≤ primrecSucc (v (u i)) := fun i => by
    have hle : v (u i) ≤ v (u fIff) := by
      rw [← hOneBound_32]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact primrecSucc_2.primrecSuccBound_26 ((v.ne_zero_iff).mpr (aevalElim_16.ne i)) (by rw [hvImpl, hvImpl]) hle
  have hValuationLeOne : primrecSucc (maxCoordinateValuation v u) = primrecSucc (maxCoordinateValuation w u) := by
    unfold FourTermSeventhPowers.maxCoordinateValuation; rw [hValuationLeOne_2, hOneBound_32, hmem _ (primrecSucc_2.subringClosure D δ u mvPowerSeriesDegree)]
    have := lw fIff; have := lv mvPowerSeriesDegree; omega
  have G : primrecSucc_2.ValuationCondition v w D δ n e a (primrecSucc (maxCoordinateValuation w u)) u :=
    { hvImpl := hvImpl, bindEqAdd := aevalElim_16, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, hPrimrecSuccEqZero_2 := hPrimrecSuccEqZero_2
      t1 := fun i => hmem _ (primrecSucc_2.subringClosure D δ u i)
      t2 := fun i j => hmem _ (primrecSucc_2.addMembership_32 D δ u i j)
      t3Impl := fun i j => hmem _ (primrecSucc_2.arithmeticMemR_4 D δ u i j)
      univPiFinset := fun i j k => hmem _ (primrecSucc_2.arithmeticMemR_2 D δ u i j k)
      x1 := fun i j => hx _ _ (primrecSucc_2.subringClosure D δ u i) (primrecSucc_2.subringClosure D δ u j) (aevalElim_16.ne j)
      x2Impl := fun i j k =>
        hx _ _ (primrecSucc_2.addMembership_32 D δ u i j) (primrecSucc_2.subringClosure D δ u k) (aevalElim_16.ne k)
      hnA := rfl
      ord := fun i => by have := hordImpl i; unfold LevelSeven.valuationIdentity at this; rwa [hValuationLeOne] at this }
  obtain ⟨h1, h0⟩ := G.dEqAdd (fun t _ => hmem _ (primrecSucc_2.arithmeticMemR_3 D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega

end Arithmetic.LevelSeven
