import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField


namespace primrecSucc_2


def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem multiplicativeIdentity {x : Γ} (hx : x ≠ 0) : x = mk (logLeNatAbs x) (-primrecSucc x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, logLeNatAbs, primrecSucc, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem submoduleEqY {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, multiplicativeIdentity hx⟩

theorem multiplicativeEqR (r : ℝ) (n : ℤ) : logLeNatAbs (mk r n) = r := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (r : ℝ) (n : ℤ) : primrecSucc (mk r n) = -n := by
  simp [primrecSucc, mk]

theorem valueNeZero_152 (r : ℝ) (n : ℤ) : mk r n ≠ 0 := WithZero.coe_ne_zero

theorem iffWithZeroCoeLeCoe {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem toLexIff {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem mulEqAdd_5 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem valuationEq : (1 : Γ) = mk 0 0 := rfl

theorem mulEqPrimrecSucc_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨r, n, rfl⟩ := submoduleEqY hx
  obtain ⟨r', n', rfl⟩ := submoduleEqY hy
  rw [mulEqAdd_5]
  refine ⟨by simp [multiplicativeEqR], ?_⟩
  simp only [primrecSuccIdentity_3]
  ring

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ logLeNatAbs x < logLeNatAbs y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := submoduleEqY hx
    obtain ⟨r', n', rfl⟩ := submoduleEqY hy
    simp only [multiplicativeEqR] at h
    exact toLexIff.mpr (Or.inl h)

theorem maximalIdealIff_4 {x : Γ} (hx : x ≠ 0) (h : logLeNatAbs x = 0) : x ≤ 1 ↔ 0 ≤ primrecSucc x := by
  obtain ⟨r, n, rfl⟩ := submoduleEqY hx
  simp only [multiplicativeEqR] at h
  subst h
  rw [valuationEq, iffWithZeroCoeLeCoe, primrecSuccIdentity_3]
  simp only [lt_irrefl, false_or, true_and]
  omega



structure IndepCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K) : Prop where
  mulEqInr : z ^ 8 = -1
  bindEqAdd : SubMatrixRelEqCases D a
  delInProof : PlaceMaxCondition K a
  place : PlaceImpl K u
  reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1
  del : ∀ g, u (δ g) ≤ u g
  algebraMapPrimrecSucc : ∀ g ∈ algebraMapIff D δ a (algebraMap K F z), primrecSucc (w g) = primrecSucc (u g) ∧ (w g ≤ 1 → u g ≤ 1)

def EtaleCoordinates {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (b : Fin 4 → F) : Prop :=
  ∃ i k, b = equivPermLam k (evalEqZero_3 ζ i a)

def PropextCondition_2 {F : Type} [Field F] (w u : Valuation F Γ) (g : F) : Prop :=
  primrecSucc (w g) = primrecSucc (u g) ∧ (u g ≤ 1 → 0 ≤ primrecSucc (w g))

theorem getIdentity_5 {F : Type} [Field F] (L : List F) (e : Fin L.length → ℤ)
    (h : ∏ i, L.get i ^ e i = 0) : ∃ i, L.get i = 0 ∧ e i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · by_contra hNeInProof
    exact zpow_ne_zero _ hNeInProof hi
  · intro he
    rw [he, zpow_zero] at hi
    exact one_ne_zero hi

theorem getIdentity_4 {F : Type} [Field F] (L : List F) (i : Fin L.length) :
    ∏ j, L.get j ^ (Pi.single i (1 : ℤ) : Fin L.length → ℤ) j = L.get i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem gMemUnivImage_4 {F : Type} [Field F] (L : List F) :
    (∀ x ∈ L, x ∈ univImage 1 L) ∧ (1 : F) ∈ univImage 0 L ∧
    (∀ (N M : ℕ) (g h : F), g ∈ univImage N L → h ∈ univImage M L → g * h ∈ univImage (N + M) L) ∧
    (∀ (N : ℕ) (g : F), g ∈ univImage N L → g⁻¹ ∈ univImage N L) ∧
    (∀ (N M : ℕ) (g : F), N ≤ M → g ∈ univImage N L → g ∈ univImage M L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨Pi.single i 1, fun j => ?_, (getIdentity_4 L i).symm⟩
    by_cases hj : j = i <;> simp [hj]
  · exact ⟨0, fun i => by simp, by simp⟩
  · rintro N M g h ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    by_cases h0 : (∏ i, L.get i ^ e i) * ∏ i, L.get i ^ f i = 0
    · rw [h0]
      have hex : ∃ i, L.get i = 0 ∧ (e i ≠ 0 ∨ f i ≠ 0) := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · obtain ⟨i, hi, heiImpl⟩ := getIdentity_5 L e h1
          exact ⟨i, hi, Or.inl heiImpl⟩
        · obtain ⟨i, hi, heiImpl⟩ := getIdentity_5 L f h1
          exact ⟨i, hi, Or.inr heiImpl⟩
      obtain ⟨i, hi, heiImpl⟩ := hex
      have h1 : (1 : ℤ) ≤ ((N + M : ℕ) : ℤ) := by
        have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        push_cast
        rcases heiImpl with heiImpl | heiImpl
        · have := he i
          have := Int.one_le_abs heiImpl
          linarith
        · have := hf i
          have := Int.one_le_abs heiImpl
          linarith
      refine ⟨Pi.single i 1, fun j => le_trans ?_ h1, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · rw [getIdentity_4, hi]
    · refine ⟨e + f, fun i => ?_, ?_⟩
      · calc |(e + f) i| ≤ |e i| + |f i| := abs_add_le _ _
          _ ≤ N + M := add_le_add (he i) (hf i)
          _ = ((N + M : ℕ) : ℤ) := by push_cast; ring
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply]
        by_cases hi : L.get i = 0
        · have he0 : e i = 0 := by
            by_contra hNeInProof
            apply h0
            exact mul_eq_zero.mpr
              (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ hNeInProof])))
          have rEqZero : f i = 0 := by
            by_contra hNeInProof
            apply h0
            exact mul_eq_zero.mpr
              (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ hNeInProof])))
          rw [he0, rEqZero]
          simp
        · exact (zpow_add₀ hi _ _).symm
  · rintro N g ⟨e, he, rfl⟩
    refine ⟨-e, fun i => by simpa using he i, ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  · rintro N M g hNM ⟨e, he, rfl⟩
    exact ⟨e, fun i => (he i).trans (by exact_mod_cast hNM), rfl⟩

theorem existsEquivPerm_10 {F : Type} [Field F] (k : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4), ∀ (x : Fin 4 → F) j, equivPermLam k x j = x (π j) := by
  fin_cases k
  · exact ⟨1, fun x j => by fin_cases j <;> simp [equivPermLam]⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x j => by
      fin_cases j <;> simp [equivPermLam, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x j => by
      fin_cases j <;> simp [equivPermLam, existsFrameFlat, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x j => by
      fin_cases j <;> simp [equivPermLam, Equiv.swap_apply_def]⟩

theorem powIdentity_542 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, evalEqZero_3 ζ i a j = ζ ^ e j * a (σ j) := by
  fin_cases i
  · exact ⟨1, fun _ => 0, fun j => by fin_cases j <;> simp [evalEqZero_3]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 0, fun j => by
      fin_cases j <;> simp [evalEqZero_3, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 1 3, ![0, 1, 0, 1], fun j => by
      fin_cases j <;> simp [evalEqZero_3, Equiv.swap_apply_def]⟩

theorem kIdentity_23 {F : Type} [Field F] (k k' : Fin 4) (x : Fin 4 → F) :
    ∃ k'', equivPermLam k (equivPermLam k' x) = equivPermLam k'' x := by
  fin_cases k <;> fin_cases k' <;>
  first
  | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [equivPermLam, existsFrameFlat] <;> done)
  | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [equivPermLam, existsFrameFlat] <;> done)
  | (refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [equivPermLam, existsFrameFlat] <;> done)
  | (refine ⟨3, ?_⟩; funext j; fin_cases j <;> simp [equivPermLam, existsFrameFlat] <;> done)

theorem powIdentity_856 {F : Type} [Field F] (k : Fin 4) (x : Fin 4 → F)
    (h : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) :
    equivPermLam k x 0 ^ 8 + equivPermLam k x 3 ^ 8 = equivPermLam k x 1 ^ 8 + equivPermLam k x 2 ^ 8 := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
    first | linear_combination h | linear_combination -h

theorem powIdentity_966 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (hz : ζ ^ 8 = -1) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    evalEqZero_3 ζ i a 0 ^ 8 + evalEqZero_3 ζ i a 3 ^ 8 = evalEqZero_3 ζ i a 1 ^ 8 + evalEqZero_3 ζ i a 2 ^ 8 := by
  fin_cases i <;> simp [evalEqZero_3]
  · linear_combination h
  · linear_combination h
  · linear_combination h + (a 1 ^ 8 - a 3 ^ 8) * hz

theorem etaleCoordinatesEqPow {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) :
    EtaleCoordinates a ζ a ∧ (∀ q, EtaleCoordinates a ζ (subMemSubmodule a ζ q)) ∧ (∀ b k, EtaleCoordinates a ζ b → EtaleCoordinates a ζ (equivPermLam k b)) ∧
    (∀ b, EtaleCoordinates a ζ b → ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, b j = ζ ^ e j * a (σ j)) ∧
    (ζ ^ 8 = -1 → a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → ∀ b, EtaleCoordinates a ζ b →
      b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) := by
  refine ⟨⟨0, 0, by funext j; fin_cases j <;> simp [equivPermLam, evalEqZero_3]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    cases s
    · exact ⟨i, 0, by simp [subMemSubmodule, resultantIffRoots, equivPermLam]⟩
    · exact ⟨i, 2, by simp [subMemSubmodule, resultantIffRoots, equivPermLam]⟩
  · rintro b k ⟨i, k', rfl⟩
    obtain ⟨k'', h⟩ := kIdentity_23 k k' (evalEqZero_3 ζ i a)
    exact ⟨i, k'', h⟩
  · rintro b ⟨i, k, rfl⟩
    obtain ⟨π, hπ⟩ := existsEquivPerm_10 (F := F) k
    obtain ⟨σ, e, he⟩ := powIdentity_542 a ζ i
    exact ⟨σ * π, e ∘ π, fun j => by rw [hπ, he]; rfl⟩
  · rintro hz ha b ⟨i, k, rfl⟩
    exact powIdentity_856 k _ (powIdentity_966 a ζ i hz ha)

theorem equivPermMembership_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ rangeEqTop D δ a ζ ∧ (∀ j, a j ∈ rangeEqTop D δ a ζ) ∧ (∀ p q, coordinateWronskian D a p q ∈ rangeEqTop D δ a ζ) ∧
    ∀ b, EtaleCoordinates a ζ b → eighthPowerDifference b ∈ rangeEqTop D δ a ζ ∧ equivPermLam_2 D δ b ∈ rangeEqTop D δ a ζ ∧
      equivPerm_6 D δ b ∈ rangeEqTop D δ a ζ ∧ equivPerm_8 D δ b ∈ rangeEqTop D δ a ζ ∧
      equivPerm_8 D δ ![b 0, b 2, b 1, b 3] ∈ rangeEqTop D δ a ζ ∧ ∀ m, scaledDifferentialMinor D δ b m ∈ rangeEqTop D δ a ζ := by
  refine ⟨by simp [rangeEqTop], fun j => ?_, fun p q => ?_, fun b hb => ?_⟩
  · simp only [rangeEqTop, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · simp only [rangeEqTop, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, q, rfl⟩)
  · obtain ⟨i, k, rfl⟩ := hb
    simp only [rangeEqTop, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;>
      exact Or.inr ⟨i, List.mem_finRange i, k, List.mem_finRange k, by simp⟩

theorem powBoundInProof_990 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (i j : Fin 4)
    (hij : u (b j) ≤ u (b i)) : u (coordinateWronskian D b i j) ≤ u (b i) ^ 2 := by
  by_cases hi : b i = 0
  · have hj : b j = 0 := by
      rw [hi, Valuation.map_zero] at hij
      exact (Valuation.zero_iff u).mp (le_antisymm hij zero_le)
    simp [coordinateWronskian, hi, hj]
  · obtain ⟨q, hq⟩ : ∃ q, b j = q * b i := ⟨b j / b i, (div_mul_cancel₀ _ hi).symm⟩
    have hui : u (b i) ≠ 0 := (Valuation.ne_zero_iff u).mpr hi
    have hq1Impl : u q ≤ 1 := by
      have h1 : u q * u (b i) ≤ u (b i) := by rw [← Valuation.map_mul, ← hq]; exact hij
      calc u q = u q * u (b i) * (u (b i))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hui, mul_one]
        _ ≤ u (b i) * (u (b i))⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hui
    have hplImpl : coordinateWronskian D b i j = b i ^ 2 * D q := by
      simp only [coordinateWronskian, hq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [hplImpl, Valuation.map_mul, Valuation.map_pow]
    calc u (b i) ^ 2 * u (D q) ≤ u (b i) ^ 2 * 1 := mul_le_mul' le_rfl (reg q hq1Impl)
      _ = u (b i) ^ 2 := mul_one _

theorem powBoundInProof_1821 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    (hb : ∀ j, u (b j) ≤ μ) (i j : Fin 4) : u (coordinateWronskian D b i j) ≤ μ ^ 2 := by
  rcases le_total (u (b j)) (u (b i)) with h | h
  · exact (powBoundInProof_990 D u b reg i j h).trans (pow_le_pow_left' (hb i) 2)
  · have hs : coordinateWronskian D b i j = -coordinateWronskian D b j i := by simp only [coordinateWronskian]; ring
    rw [hs, Valuation.map_neg]
    exact (powBoundInProof_990 D u b reg j i h).trans               (pow_le_pow_left' (hb j) 2)

theorem succAboveIdentity_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b c : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D b c k = c (k.succAbove 2) * coordinateWronskian D b (k.succAbove 0) (k.succAbove 1)
      - c (k.succAbove 1) * coordinateWronskian D b (k.succAbove 0) (k.succAbove 2)
      + c (k.succAbove 0) * coordinateWronskian D b (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem equivPermLePow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (hb : ∀ j, u (b j) ≤ μ) :
    (∀ i j, u (coordinateWronskian D b i j) ≤ μ ^ 2) ∧ (∀ k, u (deletedCoordinateMinor D b (δ ∘ b) k) ≤ μ ^ 3) ∧
    u (eighthPowerDifference b) ≤ μ ^ 8 := by
  have hplImpl := powBoundInProof_1821 D u b μ reg hb
  refine ⟨hplImpl, fun k => ?_, ?_⟩
  · have ht : ∀ r p q, u (δ (b r) * coordinateWronskian D b p q) ≤ μ ^ 3 := by
      intro r p q
      rw [Valuation.map_mul]
      calc u (δ (b r)) * u (coordinateWronskian D b p q) ≤ μ * μ ^ 2 :=
            mul_le_mul' ((del _).trans (hb r)) (hplImpl p q)
        _ = μ ^ 3 := (pow_succ' μ 2).symm
    rw [succAboveIdentity_10]
    simp only [Function.comp_apply]
    exact Valuation.map_add_le u (Valuation.map_sub_le u (ht _ _ _) (ht _ _ _)) (ht _ _ _)
  · simp only [eighthPowerDifference]
    refine Valuation.map_sub_le u ?_ ?_ <;> rw [Valuation.map_pow] <;>
      exact pow_le_pow_left' (hb _) 8

theorem oneBound_377 {F : Type} [Field F] (u : Valuation F Γ) {x c n : F} (hc : c ≠ 0)
    (hx : x * c = n) (hn : u n ≤ u c) : u x ≤ 1 := by
  have hpos : 0 < u c := zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hc)
  refine le_of_mul_le_mul_right (a := u c) ?_ hpos
  rw [← Valuation.map_mul, hx, one_mul]
  exact hn

theorem mulBoundInProof_441 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} {s t : Γ}
    (hx : u x ≤ s) (hy : u y ≤ t) : u (x * y) ≤ s * t := by
  rw [Valuation.map_mul]
  exact mul_le_mul' hx hy

theorem powBoundInProof_1614 {F : Type} [Field F] (u : Valuation F Γ) {x : F} {s : Γ}
    (hx : u x ≤ s) (n : ℕ) : u (x ^ n) ≤ s ^ n := by
  rw [Valuation.map_pow]
  exact pow_le_pow_left' hx n

theorem powBoundInProof_991 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ) (h2 : u 2 = 1)
    (hm : ∀ k, u (deletedCoordinateMinor D b (δ ∘ b) k) ≤ μ ^ 3) (k : Fin 4) : u (scaledDifferentialMinor D δ b k) ≤ μ ^ 3 := by
  have h4 : u 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]
  unfold scaledDifferentialMinor
  rw [Valuation.map_mul, h4, one_mul]
  exact hm k

theorem equivPerm_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (h2 : u 2 = 1)
    (hb : ∀ j, u (b j) ≤ μ) (hNeInProof : ∀ j, b j ≠ 0) :
    (u (b 0) = μ → u (equivPerm_6 D δ b * b 0) ≤ 1) ∧ (u (b 2) = μ → u (equivPerm_8 D δ b * b 2) ≤ 1) ∧
    ((∀ j, u (b j) = μ) → u (equivPermLam_2 D δ b) ≤ 1) := by
  obtain ⟨hplImpl, hminImpl, hbe⟩ := equivPermLePow_2 D u δ b μ reg del hb
  have hmi := powBoundInProof_991 D u δ b μ h2 hminImpl
  have hb1 : ∀ j, u (b j) ≤ μ ^ 1 := fun j => (pow_one μ).symm ▸ hb j
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun hallImpl => ?_⟩
  · refine oneBound_377 u (c := b 0 ^ 6) (pow_ne_zero _ (hNeInProof 0)) (n := scaledDifferentialMinor D δ b 0 ^ 2 +
      b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) ?_ ?_
    · have := hNeInProof 0
      unfold equivPerm_6
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have := powBoundInProof_1614 u (hmi 0) 2
        rwa [← pow_mul] at this
      · have := mulBoundInProof_441 u (mulBoundInProof_441 u (mulBoundInProof_441 u (hb1 1) (hb1 2))
          (hplImpl 1 3)) (hplImpl 2 3)
        rwa [← pow_add, ← pow_add, ← pow_add] at this
  · refine oneBound_377 u (c := b 2 ^ 13) (pow_ne_zero _ (hNeInProof 2)) (n := b 0 ^ 7 *
      scaledDifferentialMinor D δ b 2 ^ 2 + coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3))
      ?_ ?_
    · have := hNeInProof 2
      unfold equivPerm_8
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have h6Impl := powBoundInProof_1614 u (hmi 2) 2
        rw [← pow_mul] at h6Impl
        have := mulBoundInProof_441 u (powBoundInProof_1614 u (hb 0) 7) h6Impl
        rwa [← pow_add] at this
      · have hA := mulBoundInProof_441 u (mulBoundInProof_441 u (powBoundInProof_1614 u (hb 2) 8) (hb1 3))
          (hplImpl 0 1)
        have hB := mulBoundInProof_441 u (mulBoundInProof_441 u hbe (hb1 0)) (hplImpl 1 3)
        rw [← pow_add, ← pow_add] at hA hB
        have := mulBoundInProof_441 u (hplImpl 1 3) (Valuation.map_add_le u hA hB)
        rwa [← pow_add] at this
  · by_cases hz : eighthPowerDifference b = 0
    · unfold equivPermLam_2
      rw [hz, zero_mul, zero_mul, zero_div, Valuation.map_zero]
      exact zero_le
    have memComplSingletonIff : (2 : F) ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h2
      exact zero_ne_one h2
    have hμ : μ ≠ 0 := by
      rw [← hallImpl 1]
      exact (Valuation.ne_zero_iff u).mpr (hNeInProof 1)
    have hlam : u (lam D b) ≤ 1 := by
      refine oneBound_377 u (c := b 1 * b 3) (mul_ne_zero (hNeInProof 1) (hNeInProof 3)) (n := coordinateWronskian D b 3 1)
        ?_ ?_
      · have := hNeInProof 1
        have := hNeInProof 3
        unfold lam
        field_simp
      · rw [Valuation.map_mul, hallImpl 1, hallImpl 3, ← pow_two]
        exact hplImpl 3 1
    have hg : u (eighthPowerDifference b / b 3 ^ 8) ≤ 1 := by
      refine oneBound_377 u (c := b 3 ^ 8) (pow_ne_zero _ (hNeInProof 3)) (n := eighthPowerDifference b) ?_ ?_
      · have := hNeInProof 3
        field_simp
      · rw [Valuation.map_pow, hallImpl 3]
        exact hbe
    have hh : u (b 1 / b 3) ≤ 1 := by
      rw [Valuation.map_div, hallImpl 1, hallImpl 3, div_self hμ]
    have hN : u (δ (eighthPowerDifference b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (eighthPowerDifference b / b 3 ^ 8))
        ≤ 1 := by
      refine le_trans (Valuation.map_sub u _ _) (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hg) (reg _ hh)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hh) (reg _ hg)
    refine oneBound_377 u (c := 2 * b 1 ^ 5) (mul_ne_zero memComplSingletonIff (pow_ne_zero _ (hNeInProof 1)))
      (n := lam D b * (δ (eighthPowerDifference b / b 3 ^ 8) * D (b 1 / b 3) -
        δ (b 1 / b 3) * D (eighthPowerDifference b / b 3 ^ 8)) * b 3 ^ 5) ?_ ?_
    · have := hNeInProof 1
      have := hNeInProof 3
      unfold equivPermLam_2 symbol
      generalize δ (eighthPowerDifference b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (eighthPowerDifference b / b 3 ^ 8) = N
      field_simp
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, h2, hallImpl 1, hallImpl 3, one_mul]
      calc u (lam D b) * u _ * μ ^ 5 ≤ 1 * 1 * μ ^ 5 :=
            mul_le_mul' (mul_le_mul' hlam hN) le_rfl
        _ = μ ^ 5 := by rw [one_mul, one_mul]

theorem powEqMul_67 (r : ℝ) (n : ℤ) (k : ℕ) : mk r n ^ k = mk (k * r) (k * n) := by
  induction k with
  | zero => rw [pow_zero, valuationEq]; simp
  | succ k ih =>
    rw [pow_succ, ih, mulEqAdd_5]
    push_cast
    congr 1 <;> ring

theorem xEqOne_6 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨r, n, rfl⟩ := submoduleEqY hx
  rw [powEqMul_67, valuationEq] at h
  have h1 := congrArg logLeNatAbs h
  have h2 := congrArg primrecSucc h
  simp only [multiplicativeEqR, primrecSuccIdentity_3] at h1 h2
  push_cast at h1 h2
  have hr : r = 0 := by linarith
  have hn : n = 0 := by omega
  rw [hr, hn, valuationEq]

theorem oneIdentity_284 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  apply xEqOne_6
  rw [← map_pow, hz, Valuation.map_neg, map_one]

theorem mapMulMapPowEq_3 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : v ζ = 1)
    {a b : Fin 4 → F} {σ : Equiv.Perm (Fin 4)} {e : Fin 4 → ℕ}
    (he : ∀ j, b j = ζ ^ e j * a (σ j)) (j : Fin 4) : v (b j) = v (a (σ j)) := by
  rw [he, map_mul, map_pow, hz, one_pow, one_mul]

theorem unfoldLeAntisymmEq_5 {F : Type} [Field F] (v : Valuation F Γ) {a b : Fin 4 → F}
    (σ : Equiv.Perm (Fin 4)) (hvImpl : ∀ j, v (b j) = v (a (σ j))) : maxCoordinateValuation v b = maxCoordinateValuation v a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [hvImpl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ (σ.symm j))
    simpa [hvImpl] using this

theorem mulMembership_79 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {x y : F} (hx : x ∈ rangeEqTop D δ a ζ)
    (hy : y ∈ rangeEqTop D δ a ζ) : x / y ∈ algebraMapIff D δ a ζ ∧ x * y ∈ algebraMapIff D δ a ζ := by
  obtain ⟨h1, -, hmul, hinv, hmono⟩ := gMemUnivImage_4 (rangeEqTop D δ a ζ)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (hinv 1 _ (h1 y hy)))
  · exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (h1 y hy))

theorem iffValuationNeZeroIff_4 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hvy)]

theorem maxEqPrimrecSucc {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : IndepCondition D w u δ a z) (b : Fin 4 → F) (hb : EtaleCoordinates a (algebraMap K F z) b) :
    (∀ j, b j ≠ 0) ∧ b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 ∧ maxCoordinateValuation w b = maxCoordinateValuation w a ∧
    maxCoordinateValuation u b = maxCoordinateValuation u a ∧ maxCoordinateValuation u a ≠ 0 ∧ (∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) ∧
    (∀ j j', j ≠ j' → max (u (b j)) (u (b j')) = maxCoordinateValuation u a) ∧ u 2 = 1 ∧ primrecSucc (w 4) = 0 ∧ w 4 ≠ 0 := by
  set ζ := algebraMap K F z with aevalInProof_102
  have hZBound_5 : ζ ^ 8 = -1 := by rw [aevalInProof_102, ← map_pow, h.mulEqInr, map_neg, map_one]
  obtain ⟨-, -, -, permInProof_11, hPowIdentity_36⟩ := etaleCoordinatesEqPow a ζ
  obtain ⟨σ, e, he⟩ := permInProof_11 b hb
  have hValueNonneg_2 : ζ ≠ 0 := by
    intro h0
    rw [h0] at hZBound_5
    norm_num at hZBound_5
  have hw := mapMulMapPowEq_3 w (oneIdentity_284 w hZBound_5) he
  have hu := mapMulMapPowEq_3 u (oneIdentity_284 u hZBound_5) he
  obtain ⟨h2g, hagImpl, -, -⟩ := equivPermMembership_2 D δ a ζ
  have hK : ∀ c : K, c ≠ 0 → algebraMap K F c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have h4 : (4 : F) ≠ 0 := by
    have := hK 4 (by norm_num)
    rwa [map_ofNat] at this
  have honeImpl : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := by
    intro c hc
    have hNeInProof : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff u).mpr (hK c hc)
    rw [multiplicativeIdentity hNeInProof, h.place.1, h.place.2 c, neg_zero, valuationEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    exact mul_ne_zero (pow_ne_zero _ hValueNonneg_2) (h.bindEqAdd.ne _)
  · exact hPowIdentity_36 hZBound_5 h.bindEqAdd.eq b hb
  · exact unfoldLeAntisymmEq_5 w σ hw
  · exact unfoldLeAntisymmEq_5 u σ hu
  · intro h0
    have hle : u (a 0) ≤ maxCoordinateValuation u a := Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at hle
    exact h.bindEqAdd.ne 0 hle
  · intro j j' hjj
    rw [hw, hw] at hjj
    rw [hu, hu]
    have hNeInProof := h.bindEqAdd.ne (σ j')
    have hmem := (mulMembership_79 D δ a ζ (hagImpl (σ j)) (hagImpl (σ j'))).1
    have hs := (h.algebraMapPrimrecSucc _ hmem).2 ((iffValuationNeZeroIff_4 w hNeInProof).mpr hjj)
    exact (iffValuationNeZeroIff_4 u hNeInProof).mp hs
  · intro j j' hjj
    rw [hu, hu]
    exact h.delInProof u h.place (σ j) (σ j') (σ.injective.ne hjj)
  · have := honeImpl 2 two_ne_zero
    rwa [map_ofNat] at this
  · have hmem : (4 : F) ∈ algebraMapIff D δ a ζ := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact (mulMembership_79 D δ a ζ h2g h2g).2
    rw [(h.algebraMapPrimrecSucc 4 hmem).1]
    have := honeImpl 4 (by norm_num)
    rw [map_ofNat] at this
    rw [this, valuationEq, primrecSuccIdentity_3, neg_zero]
  · exact (Valuation.ne_zero_iff w).mpr h4

theorem algebraMapEqOne_50 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    {z : K} (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h8Impl : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem algebraMapIdentity_566 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (n : ℕ) (x : F) : D (algebraMap K F z ^ n * x) = algebraMap K F z ^ n * D x := by
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul]

theorem powMemUnivImage_5 {F : Type} [Field F] (L : List F) (N : ℕ) (g : F)
    (hg : g ∈ univImage N L) : ∀ k : ℕ, g ^ k ∈ univImage (k * N) L
  | 0 => by simpa using (gMemUnivImage_4 L).2.1
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (gMemUnivImage_4 L).2.2.1 _ _ _ _ (powMemUnivImage_5 L N g hg k) hg

theorem mapMulMulOne {K F : Type} [Field K] [Field F] [Algebra K F]
    (w u : Valuation F Γ) (T : Set F) (hP : PlaceImpl K u)
    (hs : ∀ g ∈ T, primrecSucc (w g) = primrecSucc (u g) ∧ (w g ≤ 1 → u g ≤ 1)) {g c : F} (hg : g ∈ T)
    (hw : w c = 1) (hu : u c = 1) : PropextCondition_2 w u (g * c) := by
  simp only [PropextCondition_2, map_mul, hw, hu, mul_one]
  refine ⟨(hs g hg).1, fun h1 => ?_⟩
  by_cases h0 : u g = 0
  · have : g = 0 := (Valuation.zero_iff u).mp h0
    rw [this, map_zero]
    simp [primrecSucc]
  · rw [(hs g hg).1]
    exact (maximalIdealIff_4 h0 (hP.1 g)).mp h1

theorem equivPerm_39 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : IndepCondition D w u δ a z) (b : Fin 4 → F) (hb : EtaleCoordinates a (algebraMap K F z) b) :
    (∀ j j', PropextCondition_2 w u (b j / b j')) ∧ (∀ p q j, PropextCondition_2 w u (coordinateWronskian D b p q / b j ^ 2)) ∧
    (∀ j, PropextCondition_2 w u (eighthPowerDifference b / b j ^ 8)) ∧ (∀ m j, PropextCondition_2 w u (scaledDifferentialMinor D δ b m / b j ^ 3)) ∧
    (∀ j, PropextCondition_2 w u (equivPerm_6 D δ b * b j)) ∧ (∀ j, PropextCondition_2 w u (equivPerm_8 D δ b * b j)) ∧
    (∀ j, PropextCondition_2 w u (equivPerm_8 D δ ![b 0, b 2, b 1, b 3] * b j)) ∧ PropextCondition_2 w u (equivPermLam_2 D δ b) := by
  set ζ := algebraMap K F z with hζ
  obtain ⟨σ, e, he⟩ := (etaleCoordinatesEqPow a ζ).2.2.2.1 b hb
  have hC := equivPermMembership_2 D δ a ζ
  have hA := gMemUnivImage_4 (rangeEqTop D δ a ζ)
  have g1 : ∀ x, x ∈ rangeEqTop D δ a ζ → x ∈ univImage 1 (rangeEqTop D δ a ζ) := hA.1
  have fin : ∀ N g, N ≤ 200 → g ∈ univImage N (rangeEqTop D δ a ζ) → g ∈ algebraMapIff D δ a ζ :=
    fun N g hN hg => hA.2.2.2.2 N 200 g hN hg
  have S : ∀ g c, g ∈ algebraMapIff D δ a ζ → w c = 1 → u c = 1 → PropextCondition_2 w u (g * c) :=
    fun g c hg hw hu => mapMulMulOne w u _ h.place h.algebraMapPrimrecSucc hg hw hu
  have hr : ∀ v : Valuation F Γ, v ζ = 1 := fun v => algebraMapEqOne_50 v h.mulEqInr
  have hDz : ∀ (n : ℕ) (x : F), D (ζ ^ n * x) = ζ ^ n * D x := fun n x => algebraMapIdentity_566 D z n x
  have mul := hA.2.2.1
  have inv := hA.2.2.2.1
  have finrankEqSubmodule := powMemUnivImage_5 (rangeEqTop D δ a ζ)
  have ga : ∀ j, a j ∈ univImage 1 (rangeEqTop D δ a ζ) := fun j => g1 _ (hC.2.1 j)
  have hc := hC.2.2.2 b hb
  refine ⟨fun j j' => ?_, fun p q j => ?_, fun j => ?_, fun m j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · have : b j / b j' = (a (σ j) * (a (σ j'))⁻¹) * (ζ ^ e j * (ζ ^ e j')⁻¹) := by
      simp only [he]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (ga _) (inv _ _ (ga _))))
      (by simp [hr]) (by simp [hr])
  · have : coordinateWronskian D b p q / b j ^ 2 =
        (coordinateWronskian D a (σ p) (σ q) * (a (σ j) ^ 2)⁻¹) * (ζ ^ e p * ζ ^ e q * ((ζ ^ e j) ^ 2)⁻¹) := by
      simp only [coordinateWronskian, he, hDz]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hC.2.2.1 _ _))
      (inv _ _ (finrankEqSubmodule 1 _ (ga _) 2)))) (by simp [hr]) (by simp [hr])
  · have : eighthPowerDifference b / b j ^ 8 = (eighthPowerDifference b * (a (σ j) ^ 8)⁻¹) * ((ζ ^ e j) ^ 8)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.1)
      (inv _ _ (finrankEqSubmodule 1 _ (ga _) 8)))) (by simp [hr]) (by simp [hr])
  · have : scaledDifferentialMinor D δ b m / b j ^ 3 = (scaledDifferentialMinor D δ b m * (a (σ j) ^ 3)⁻¹) * ((ζ ^ e j) ^ 3)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hc.2.2.2.2.2 m))
      (inv _ _ (finrankEqSubmodule 1 _ (ga _) 3)))) (by simp [hr]) (by simp [hr])
  · have : equivPerm_6 D δ b * b j = (equivPerm_6 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.1)         (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : equivPerm_8 D δ b * b j = (equivPerm_8 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.1)       (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : equivPerm_8 D δ ![b 0, b 2, b 1, b 3] * b j =
        (equivPerm_8 D δ ![b 0, b 2, b 1, b 3] * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.2.1) (ga _)))
      (by simp [hr]) (by simp [hr])
  · rw [← mul_one (equivPermLam_2 D δ b)]
    exact S _ _ (fin _ _ (by norm_num) (g1 _ hc.2.1)) (by simp) (by simp)

theorem mvPolynomialIdentity_542 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : IndepCondition D w u δ a z) (b : Fin 4 → F) (hb : EtaleCoordinates a (algebraMap K F z) b) :
    ∃ mvPolynomialInProof, w (b mvPolynomialInProof) = maxCoordinateValuation w b ∧ u (b mvPolynomialInProof) = maxCoordinateValuation u a ∧ ∀ j, u (b j) ≤ maxCoordinateValuation u a := by
  obtain ⟨_, _, _, hu, _, hordImpl, _⟩ := maxEqPrimrecSucc D w u δ a z h b hb
  obtain ⟨mvPolynomialInProof, -, hk0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  have hle : ∀ j, u (b j) ≤ maxCoordinateValuation u a := fun j => by
    rw [← hu]
    exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  refine ⟨mvPolynomialInProof, hk0Impl.symm, le_antisymm (hle mvPolynomialInProof) ?_, hle⟩
  rw [← hu]
  show Finset.univ.sup (fun i => u (b i)) ≤ u (b mvPolynomialInProof)
  refine Finset.sup_le fun j _ => hordImpl j mvPolynomialInProof ?_
  exact le_of_le_of_eq (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)) hk0Impl

theorem primrecSuccNonneg_24 {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ)
    (mvPolynomialInProof : Fin 4) (n : ℕ) (g : F) (hw : w (b mvPolynomialInProof) = maxCoordinateValuation w b) (hu : u (b mvPolynomialInProof) = μ) (hμ : μ ≠ 0)
    (hg : u g ≤ μ ^ n) (hs : PropextCondition_2 w u (g / b mvPolynomialInProof ^ n)) : 0 ≤ primrecSucc (w g / maxCoordinateValuation w b ^ n) := by
  rw [← hw, ← Valuation.map_pow, ← Valuation.map_div]
  refine hs.2 ?_
  rw [Valuation.map_div, Valuation.map_pow, hu]
  exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero n hμ))).mpr hg

theorem primrecSuccIdentity_163 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : IndepCondition D w u δ a z) (b : Fin 4 → F) (hb : EtaleCoordinates a (algebraMap K F z) b) :
    0 ≤ primrecSucc (maxWronskianRatio D w b) ∧ primrecSucc (firstPairValuationRatio w b) = 0 ∧ firstPairValuationRatio w b ≠ 0 ∧ 0 ≤ primrecSucc (pairedWronskianRatio D w b) ∧
    0 ≤ primrecSucc (eighthPowerGapRatio w b) ∧ 0 ≤ primrecSucc (firstWronskianRatio D w b) := by
  obtain ⟨hNeInProof, _, _, _, hμ, hordImpl, hmax, _⟩ := maxEqPrimrecSucc D w u δ a z h b hb
  obtain ⟨logHeightLeNum, hplImpl, hbe, _⟩ := equivPerm_39 D w u δ a z h b hb
  obtain ⟨mvPolynomialInProof, hw, hu, hle⟩ := mvPolynomialIdentity_542 D w u δ a z h b hb
  obtain ⟨hD2Impl, -, hPowEqOneLePow_8⟩ := equivPermLePow_2 D u δ b (maxCoordinateValuation u a) h.reg h.del hle
  have hP : ∀ p q, 0 ≤ primrecSucc (w (coordinateWronskian D b p q) / maxCoordinateValuation w b ^ 2) := fun p q =>
    primrecSuccNonneg_24 w u b _ mvPolynomialInProof 2 _ hw hu hμ (hD2Impl p q) (hplImpl p q mvPolynomialInProof)
  have hem : ∃ j, w (b j) = max (w (b 0)) (w (b 1)) ∧ u (b j) = maxCoordinateValuation u a := by
    rcases le_total (w (b 0)) (w (b 1)) with h01Impl | h10Impl
    · refine ⟨1, (max_eq_right h01Impl).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_right (hordImpl 0 1 h01Impl)] at this
    · refine ⟨0, (max_eq_left h10Impl).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_left (hordImpl 1 0 h10Impl)] at this
  obtain ⟨j, hj, hujImpl⟩ := hem
  have hValuation_4 : firstPairValuationRatio w b = w (b j / b mvPolynomialInProof) := by
    show max (w (b 0)) (w (b 1)) / maxCoordinateValuation w b = _
    rw [Valuation.map_div, hw, hj]
  refine ⟨?_, ?_, ?_, ?_, primrecSuccNonneg_24 w u b _ mvPolynomialInProof 8 _ hw hu hμ hPowEqOneLePow_8 (hbe mvPolynomialInProof), hP 0 1⟩
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
    show 0 ≤ primrecSucc ((Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) / maxCoordinateValuation w b ^ 2)
    rw [hq]
    exact hP q.1 q.2
  · rw [hValuation_4, (logHeightLeNum j mvPolynomialInProof).1, Valuation.map_div, hujImpl, hu, div_self hμ, valuationEq, primrecSuccIdentity_3, neg_zero]
  · rw [hValuation_4]
    exact (Valuation.ne_zero_iff w).mpr (div_ne_zero (hNeInProof j) (hNeInProof mvPolynomialInProof))
  · show 0 ≤ primrecSucc (max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) / maxCoordinateValuation w b ^ 2)
    rcases max_choice (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) with hm | hm <;> rw [hm]
    · exact hP 0 1
    · exact hP 2 3

theorem existsExistsMemEqSupUniv_4 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ∃ j, w (b j) = maxCoordinateValuation w b := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  exact ⟨j, hj.symm⟩

theorem leAntisymmLeSupEq {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F)
    (hmono : ∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) (j0Impl : Fin 4)
    (hj0 : w (b j0Impl) = maxCoordinateValuation w b) : u (b j0Impl) = maxCoordinateValuation u b := by
  apply le_antisymm
  · exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j0Impl)
  · refine Finset.sup_le fun j _ => hmono j j0Impl ?_
    rw [hj0]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem leSupMemUnivEq_10 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hPowIdentity_36 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : w (b 0) ≠ maxCoordinateValuation w b)
    (h2 : w (b 2) ≠ maxCoordinateValuation w b) : w (b 1) = maxCoordinateValuation w b := by
  have hle : ∀ j, w (b j) ≤ maxCoordinateValuation w b := fun j =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
  by_contra h1
  obtain ⟨j0Impl, hj0⟩ := existsExistsMemEqSupUniv_4 w b
  have h3 : w (b 3) = maxCoordinateValuation w b := by
    fin_cases j0Impl
    exacts [absurd hj0 h0, absurd hj0 h1, absurd hj0 h2, hj0]
  have analyticAtInProof : w (b 0) < maxCoordinateValuation w b := lt_of_le_of_ne (hle 0) h0
  have l1 : w (b 1) < maxCoordinateValuation w b := lt_of_le_of_ne (hle 1) h1
  have l2Impl : w (b 2) < maxCoordinateValuation w b := lt_of_le_of_ne (hle 2) h2
  have e1 : w (b 0 ^ 8 + b 3 ^ 8) = maxCoordinateValuation w b ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact pow_lt_pow_left₀ analyticAtInProof zero_le (by norm_num)
  have e2 : w (b 1 ^ 8 + b 2 ^ 8) < maxCoordinateValuation w b ^ 8 := by
    apply Valuation.map_add_lt
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ l2Impl zero_le (by norm_num)
  rw [hPowIdentity_36] at e1
  exact absurd e1 (ne_of_lt e2)

theorem primrecSuccBound_21 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : IndepCondition D w u δ a z) (b : Fin 4 → F) (hb : EtaleCoordinates a (algebraMap K F z) b) :
    (∀ k, 0 ≤ primrecSucc (scaledMinorValuationRatio D w δ b k)) ∧ 0 ≤ primrecSucc (derivativeInProof_2 D w δ b) := by
  obtain ⟨hNeInProof, hPowIdentity_36, -, hnuImpl, hDerivativeLeMul, hmono, -, hu2, -, -⟩ := maxEqPrimrecSucc D w u δ a z h b hb
  obtain ⟨-, -, -, hEquivPerm_4, encodeInProof_10, branchInProof_26, hEquivPerm_5, -⟩ := equivPerm_39 D w u δ a z h b hb
  have hbu : ∀ j, u (b j) ≤ maxCoordinateValuation u b := fun j =>
    Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  have hE := equivPerm_58 D u δ b (maxCoordinateValuation u b) h.reg h.del hu2 hbu hNeInProof
  constructor
  · intro k
    obtain ⟨j0Impl, hj0⟩ := existsExistsMemEqSupUniv_4 w b
    have hHmonoIdentity_16 := leAntisymmLeSupEq w u b hmono j0Impl hj0
    have hD := (equivPermLePow_2 D u δ b (maxCoordinateValuation u b) h.reg h.del hbu).2.1 k
    have hPowIdentity_10 : u 4 = 1 := by
      have h4 : (4 : F) = 2 * 2 := by norm_num
      rw [h4, map_mul, hu2, one_mul]
    have hle : u (scaledDifferentialMinor D δ b k / b j0Impl ^ 3) ≤ 1 := by
      rw [map_div₀, map_pow, hHmonoIdentity_16, scaledDifferentialMinor, map_mul, hPowIdentity_10, one_mul]
      exact div_le_one_of_le₀ hD zero_le
    have hk := (hEquivPerm_4 k j0Impl).2 hle
    rw [map_div₀, map_pow, hj0] at hk
    exact hk
  · unfold derivativeInProof_2
    split_ifs with hA hB
    · have hk := (encodeInProof_10 0).2 (hE.1 (leAntisymmLeSupEq w u b hmono 0 hA))
      rw [map_mul, hA, mul_comm] at hk
      exact hk
    · have hk := (branchInProof_26 2).2 (hE.2.1 (leAntisymmLeSupEq w u b hmono 2 hB))
      rw [map_mul, hB, mul_comm] at hk
      exact hk
    · have hw1 := leSupMemUnivEq_10 w b hPowIdentity_36 hA hB
      have hb' : ∀ j, u (![b 0, b 2, b 1, b 3] j) ≤ maxCoordinateValuation u b := by
        intro j
        fin_cases j <;> simp [hbu]
      have hne' : ∀ j, ![b 0, b 2, b 1, b 3] j ≠ 0 := by
        intro j
        fin_cases j <;> simp [hNeInProof]
      have hEImpl := equivPerm_58 D u δ ![b 0, b 2, b 1, b 3] (maxCoordinateValuation u b) h.reg h.del hu2 hb' hne'
      have hu1 : u (b 1) = maxCoordinateValuation u b := leAntisymmLeSupEq w u b hmono 1 hw1
      have hle : u (equivPerm_8 D δ ![b 0, b 2, b 1, b 3] * b 1) ≤ 1 := hEImpl.2.1 hu1
      have hk := (hEquivPerm_5 1).2 hle
      rw [map_mul, hw1, mul_comm] at hk
      exact hk

theorem maxIdentity_204 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ _)

theorem ltOrGtOfNeMapPowEq_4 {F : Type} [Field F] (v : Valuation F Γ) (x y : F)
    (h : v (x ^ 8 - y ^ 8) < max (v x) (v y) ^ 8) : v x = v y := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
  · have h8Impl : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h8Impl : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem primrecSuccNonneg_38 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : IndepCondition D w u δ a z) (b : Fin 4 → F) (hb : EtaleCoordinates a (algebraMap K F z) b) :
    ToMultisetCondition D w δ b → eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8 → 0 ≤ primrecSucc (w (equivPermLam_2 D δ b)) := by
  intro hR hnb
  obtain ⟨hNeInProof, hPowIdentity_36, -, -, -, hmono, hmax, hu2, -, -⟩ := maxEqPrimrecSucc D w u δ a z h b hb
  have hw0 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hN : maxCoordinateValuation w b ≠ 0 := by
    have hle : w (b 0) ≤ maxCoordinateValuation w b := by
      rw [maxIdentity_204]; exact le_max_of_le_left (le_max_left _ _)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hw0) hle)
  have inlInr : 0 < maxCoordinateValuation w b ^ 8 := pow_pos (zero_lt_iff.mpr hN) 8
  have hbe : w (eighthPowerDifference b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold eighthPowerGapRatio firstPairValuationRatio at hnb
    rw [div_pow] at hnb
    exact (div_lt_div_iff_of_pos_right inlInr).mp hnb
  have h01Impl : w (b 0) = w (b 1) := ltOrGtOfNeMapPowEq_4 w _ _ hbe
  have hMaxEqMvPolynomial : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with hem
    · unfold firstPairValuationRatio at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hN), maxIdentity_204] at hem
      rw [maxIdentity_204]
      have hP : max (w (b 0)) (w (b 1)) < max (w (b 2)) (w (b 3)) := by
        rcases lt_max_iff.mp hem with h' | h'
        · exact absurd h' (lt_irrefl _)
        · exact h'
      exact (max_eq_right hP.le).symm
    · have valuationCondition_95 : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
        rw [maxIdentity_204, maxIdentity_204]
        simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        exact max_comm _ _
      have hA := hR.1
      unfold firstPairValuationRatio at hA
      rw [valuationCondition_95, div_eq_one_iff_eq hN] at hA
      simpa only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hA
  have h23 : w (b 2) = w (b 3) := by
    apply ltOrGtOfNeMapPowEq_4 w
    have hSubEqMvPolynomial : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hPowIdentity_36
    rw [← hSubEqMvPolynomial, hMaxEqMvPolynomial]
    have hM : max (w (b 0)) (w (b 1)) ≤ maxCoordinateValuation w b := by rw [maxIdentity_204]; exact le_max_left _ _
    exact lt_of_lt_of_le hbe (pow_le_pow_left₀ zero_le hM 8)
  have hLeAntisymmIdentity_2 : u (b 0) = u (b 1) := le_antisymm (hmono 0 1 h01Impl.le) (hmono 1 0 h01Impl.ge)
  have hLeAntisymmIdentity_4 : u (b 2) = u (b 3) := le_antisymm (hmono 2 3 h23.le) (hmono 3 2 h23.ge)
  have hPermIdentity := hmax 0 1 (by decide)
  have epsInProof_12 := hmax 2 3 (by decide)
  rw [← hLeAntisymmIdentity_2, max_self] at hPermIdentity
  rw [← hLeAntisymmIdentity_4, max_self] at epsInProof_12
  have hallImpl : ∀ j, u (b j) = maxCoordinateValuation u a := by
    intro j
    fin_cases j
    exacts [hPermIdentity, hLeAntisymmIdentity_2 ▸ hPermIdentity, epsInProof_12, hLeAntisymmIdentity_4 ▸ epsInProof_12]
  have hE := (equivPerm_58 D u δ b (maxCoordinateValuation u a) h.reg h.del hu2 (fun j => (hallImpl j).le) hNeInProof).2.2 hallImpl
  exact (equivPerm_39 D w u δ a z h b hb).2.2.2.2.2.2.2.2 hE

theorem primrecSuccEqZero_163 : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

theorem primrecSuccEqZero_115 : primrecSucc (1 : Γ) = 0 := by rw [valuationEq, primrecSuccIdentity_3, neg_zero]

theorem primrecSuccIdentity_98 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y :=
  (mulEqPrimrecSucc_2 hx hy).2

theorem primrecSuccIdentity_75 (x : Γ) : primrecSucc x⁻¹ = -primrecSucc x := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, primrecSuccEqZero_163, neg_zero]
  have h1 := primrecSuccIdentity_98 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, primrecSuccEqZero_115] at h1
  omega

theorem primrecSuccIdentity_205 (x : Γ) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  by_cases hx : x = 0
  · subst hx
    rcases n with _ | n
    · rw [pow_zero, primrecSuccEqZero_115, primrecSuccEqZero_163, mul_zero]
    · rw [zero_pow (Nat.succ_ne_zero n), primrecSuccEqZero_163, mul_zero]
  induction n with
  | zero => rw [pow_zero, primrecSuccEqZero_115]; simp
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_98 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem primrecSuccNonneg_57 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : 0 ≤ primrecSucc y) : 0 ≤ primrecSucc (x * y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, primrecSuccEqZero_163]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, primrecSuccEqZero_163]
  rw [primrecSuccIdentity_98 h0 h1]
  omega

theorem primrecSuccNonneg_25 {x : Γ} (hx : 0 ≤ primrecSucc x) (n : ℕ) : 0 ≤ primrecSucc (x ^ n) := by
  rw [primrecSuccIdentity_205]
  exact mul_nonneg (Int.natCast_nonneg n) hx

theorem primrecSuccNonneg_29 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : 0 ≤ primrecSucc y) : 0 ≤ primrecSucc (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem primrecSuccNonneg_72 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, 0 ≤ primrecSucc (f i)) :
    0 ≤ primrecSucc (s.sup f) := by
  apply Finset.sup_induction (p := fun x : Γ => 0 ≤ primrecSucc x)
  · have hb : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
    show 0 ≤ primrecSucc ⊥
    rw [hb, primrecSuccEqZero_163]
  · intro x hx y hy
    rcases le_total x y with h | h
    · rw [sup_of_le_right h]; exact hy
    · rw [sup_of_le_left h]; exact hx
  · intro i _
    exact hf i

theorem primrecSuccNonneg_55 {e n m f : Γ} (he : 0 ≤ primrecSucc e) (hn : 0 ≤ primrecSucc n) (hm : primrecSucc m = 0)
    (hm0 : m ≠ 0) (hf : primrecSucc f = 0) (rEqZero : f ≠ 0) :
    0 ≤ primrecSucc (e ^ 4 * n ^ 2 / (m ^ 4 * max n (f * m ^ 8))) := by
  by_cases he0 : e = 0
  · rw [he0, zero_pow (by norm_num), zero_mul, zero_div, primrecSuccEqZero_163]
  by_cases hn0Impl : n = 0
  · rw [hn0Impl, zero_pow (by norm_num), mul_zero, zero_div, primrecSuccEqZero_163]
  have hc : primrecSucc (f * m ^ 8) = 0 := by
    rw [primrecSuccIdentity_98 rEqZero (pow_ne_zero _ hm0), primrecSuccIdentity_205, hf, hm]
    simp
  have hM0Impl : max n (f * m ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hn0Impl) (le_max_left _ _))
  have hM : primrecSucc (max n (f * m ^ 8)) = primrecSucc n ∨ primrecSucc (max n (f * m ^ 8)) = 0 := by
    rcases le_total n (f * m ^ 8) with h | h
    · right; rw [max_eq_right h, hc]
    · left; rw [max_eq_left h]
  rw [div_eq_mul_inv, primrecSuccIdentity_98 (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ hn0Impl))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hm0) hM0Impl)), primrecSuccIdentity_75,
    primrecSuccIdentity_98 (pow_ne_zero _ he0) (pow_ne_zero _ hn0Impl),
    primrecSuccIdentity_98 (pow_ne_zero _ hm0) hM0Impl, primrecSuccIdentity_205, primrecSuccIdentity_205,
    primrecSuccIdentity_205, hm]
  push_cast
  rcases hM with h | h <;> rw [h] <;> omega

theorem primrecSuccNonneg_65 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h4 : primrecSucc (w 4) = 0) (h4Impl : w 4 ≠ 0)
    (hc : ∀ b, EtaleCoordinates a ζ b → 0 ≤ primrecSucc (maxWronskianRatio D w b) ∧ primrecSucc (firstPairValuationRatio w b) = 0 ∧ firstPairValuationRatio w b ≠ 0 ∧
      0 ≤ primrecSucc (pairedWronskianRatio D w b) ∧ 0 ≤ primrecSucc (eighthPowerGapRatio w b) ∧ 0 ≤ primrecSucc (firstWronskianRatio D w b) ∧ (∀ k, 0 ≤ primrecSucc (scaledMinorValuationRatio D w δ b k)) ∧
      0 ≤ primrecSucc (derivativeInProof_2 D w δ b) ∧ (ToMultisetCondition D w δ b → eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8 → 0 ≤ primrecSucc (w (equivPermLam_2 D δ b)))) :
    0 ≤ primrecSucc (xi2 D w δ a ζ) ∧ 0 ≤ primrecSucc (padicIntIffValuation D w δ a ζ) := by
  have hB := etaleCoordinatesEqPow a ζ
  have hz2 : ∀ b, EtaleCoordinates a ζ b → ToMultisetCondition D w δ b → 0 ≤ primrecSucc (maxNonnegative_3 D w δ b) := by
    intro b hb hR
    obtain ⟨hep, hem, hEmNeZero, hnn, hnb, -, -, -, symbolInProof_6⟩ := hc b hb
    unfold maxNonnegative_3
    refine primrecSuccNonneg_29 (primrecSuccNonneg_29 (primrecSuccNonneg_25 (primrecSuccNonneg_57 hnn hep) 2) ?_) ?_
    · unfold weightedWronskianRatio
      exact primrecSuccNonneg_55 hep hnb hem hEmNeZero h4 h4Impl
    · split_ifs with hlt
      · exact primrecSuccNonneg_25 (symbolInProof_6 hR hlt) 2
      · rw [primrecSuccEqZero_163]
  have algebraMapInProof_177 : ∀ b, EtaleCoordinates a ζ b → 0 ≤ primrecSucc (univSup_4 D w δ b) := by
    intro b hb
    unfold univSup_4
    exact primrecSuccNonneg_72 _ _ fun k => (hc _ (hB.2.2.1 b k hb)).2.2.2.2.2.2.2.1
  obtain ⟨hPowIdentity_157, -, -, -, -, -, hDel, -, -⟩ := hc a hB.1
  refine ⟨?_, ?_⟩
  · unfold xi2
    split_ifs with h1 h2
    · exact hz2 _ (hB.2.1 _) h1.choose_spec
    · obtain ⟨-, -, -, -, -, hpn, hmn, -, -⟩ := hc _ (hB.2.1 h2.choose)
      exact primrecSuccNonneg_25 (primrecSuccNonneg_29 (primrecSuccNonneg_57 hpn hPowIdentity_157)
        (primrecSuccNonneg_25 (hmn 2) 2)) 2
    · exact primrecSuccNonneg_25 (primrecSuccNonneg_29 hPowIdentity_157 (primrecSuccNonneg_72 _ _ hDel)) 4
  · unfold padicIntIffValuation
    split_ifs with h1 h2
    · unfold maxNonnegativeNonnegative
      split_ifs
      · obtain ⟨hep, -, -, hnn, -⟩ := hc _ (hB.2.1 h1.choose)
        exact primrecSuccNonneg_57 hnn hep
      · exact algebraMapInProof_177 _ (hB.2.1 _)
    · exact algebraMapInProof_177 _ (hB.2.1 _)
    · exact algebraMapInProof_177 _ hB.1

end primrecSucc_2

theorem primrecSucc_2 : SubmonoidEndPlaceCondition := by
  intro K F _ _ _ _ _ D S a z X hz aevalElim_16 hmiss d n hn shrinkInProof
  obtain ⟨u, hlg, hcst, hD, hdel, hRangeEqBy_2⟩ := shrinkInProof
  have reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
    intro g hg
    by_cases hCastSuccIdentity : D g = 0
    · rw [hCastSuccIdentity, map_zero]; exact zero_le
    have hg0 : g ≠ 0 := fun h0 => hCastSuccIdentity (by rw [h0, map_zero])
    have hugImpl : u g ≠ 0 := (Valuation.ne_zero_iff u).mpr hg0
    have hCoeffEqMulValInv : u (D g) ≠ 0 := (Valuation.ne_zero_iff u).mpr hCastSuccIdentity
    rw [primrecSucc_2.maximalIdealIff_4 hugImpl (hlg g)] at hg
    rw [primrecSucc_2.maximalIdealIff_4 hCoeffEqMulValInv (hlg _)]
    exact le_trans hn ((hD g hCastSuccIdentity).1 hg)
  have hS : primrecSucc_2.IndepCondition D (S.w d) u (S.δ d) a z :=
    ⟨hz, aevalElim_16, hmiss, ⟨hlg, hcst⟩, reg, hdel, hRangeEqBy_2⟩
  have hB := primrecSucc_2.etaleCoordinatesEqPow a (algebraMap K F z)
  have hc : ∀ b, primrecSucc_2.EtaleCoordinates a (algebraMap K F z) b → _ := fun b hb =>
    let h1 := primrecSucc_2.primrecSuccIdentity_163 D (S.w d) u (S.δ d) a z hS b hb
    let h2 := primrecSucc_2.primrecSuccBound_21 D (S.w d) u (S.δ d) a z hS b hb
    let h3 := primrecSucc_2.primrecSuccNonneg_38 D (S.w d) u (S.δ d) a z hS b hb
    And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1 (And.intro
      h1.2.2.2.2.1 (And.intro h1.2.2.2.2.2 (And.intro h2.1 (And.intro h2.2 h3)))))))
  have hF := primrecSucc_2.maxEqPrimrecSucc D (S.w d) u (S.δ d) a z hS a hB.1
  obtain ⟨hx, he⟩ := primrecSucc_2.primrecSuccNonneg_65 D (S.w d) (S.δ d) a (algebraMap K F z)
    hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 hc
  refine ⟨hx, he, (primrecSucc_2.primrecSuccIdentity_163 D (S.w d) u (S.δ d) a z hS a hB.1).1, fun q => ?_⟩
  have hq := primrecSucc_2.primrecSuccIdentity_163 D (S.w d) u (S.δ d) a z hS _ (hB.2.1 q)
  exact ⟨hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩

end Arithmetic.FourTermEighthPowers
