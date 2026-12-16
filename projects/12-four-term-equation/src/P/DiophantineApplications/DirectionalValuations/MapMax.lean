import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace WronskianDirectionInvariance

theorem multiplicativeIdentity_16 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl

theorem multiplicativeEqR_9 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold logLeNatAbs
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem primrecSuccIdentity_210 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold primrecSucc
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem existsMonotonePrimrecSucc_2 : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, primrecSucc γ = 0 → φ γ = γ) ∧
    ∀ a b : Γ, logLeNatAbs a = logLeNatAbs b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)) : ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0 : ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have hmkImpl : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases multiplicativeIdentity_16 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [primrecSuccIdentity_210] at hγ
      have hn : n = 0 := by omega
      rw [hmkImpl, hn]
  · rcases multiplicativeIdentity_16 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases multiplicativeIdentity_16 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [multiplicativeEqR_9, multiplicativeEqR_9] at hab
        rw [hmkImpl, hmkImpl, hab]

theorem powLeMax_20 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 ∧ S.finsuppStrictBound 2 < 1 ∧
      ∀ v : Fin 4 → F, pairedWronskianRatio D S.finsuppStrictBound v < maxWronskianRatio D S.finsuppStrictBound v → pairedWronskianRatio D (S.w d) v < maxWronskianRatio D (S.w d) v := by
  obtain ⟨φ, measurableInProof_43, ratFunc_97, hCompDerIdentity⟩ := existsMonotonePrimrecSucc_2
  have hw : ∀ g, φ (S.w d g) = S.finsuppStrictBound g := by
    intro g
    rw [hCompDerIdentity (S.w d g) (S.finsuppStrictBound g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact ratFunc_97 _ (S.hPrimrecSuccEqZero g)
  have h2 : S.w d 2 = S.finsuppStrictBound 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← ratFunc_97 _ hc, hw]
  have hs : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v hvImpl => ?_⟩
  have hb0Impl : (⊥ : Γ) = 0 := rfl
  have hbot : φ ⊥ = ⊥ := by rw [hb0Impl, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => measurableInProof_43.map_sup x y
  have hnA : φ (maxCoordinateValuation (S.w d) v) = maxCoordinateValuation S.finsuppStrictBound v := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp : ∀ i j, φ (pp D (S.w d) v i j) = pp D S.finsuppStrictBound v i j := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (maxWronskianRatio D (S.w d) v) = maxWronskianRatio D S.finsuppStrictBound v := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (pairedWronskianRatio D (S.w d) v) = pairedWronskianRatio D S.finsuppStrictBound v := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := measurableInProof_43 (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd hvImpl (not_lt.mpr hle)

theorem subEqSubringIdentity (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    jjImpl D δ' g h - jjImpl D δ g h =
      ((δ' g - δ g - φ * D g) / g * subringIdentity D h - (δ' h - δ h - φ * D h) / h * subringIdentity D g) / 2 := by
  unfold jjImpl symbol subringIdentity
  rw [← sub_div]
  congr 1
  field_simp
  ring

theorem powLeMax_17 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g h : F) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg : g = 0
  · simp [hg, jjImpl, symbol]
  by_cases hh : h = 0
  · simp [hh, jjImpl, symbol]
  by_cases h2 : (2 : F) = 0
  · rw [subEqSubringIdentity K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have hw2Impl : 0 < S.finsuppStrictBound 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he : ∀ x : F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.finsuppStrictBound 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [subEqSubringIdentity K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ hw2Impl]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)

theorem existsWithZeroMultiplicative_2 : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → logLeNatAbs x = logLeNatAbs y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → logLeNatAbs x = logLeNatAbs y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ), logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold logLeNatAbs
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem prodIdentity_191 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) (X : F) :
    ρ (maxWronskianRatio D w v) = ρ (maxWronskianRatio D w' v) ∧
      ρ (w ((∏ i, v i) * X ^ 7) / maxCoordinateValuation w v ^ 4) = ρ (w' ((∏ i, v i) * X ^ 7) / maxCoordinateValuation w' v ^ 4) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (maxCoordinateValuation w v) = ρ (maxCoordinateValuation w' v) := by
    unfold maxCoordinateValuation; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold maxWronskianRatio; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]

theorem prodBound_30 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (X : F)
    (h : w X ≤ max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3)))) :
    w ((∏ i, v i) * X ^ 7) / maxCoordinateValuation w v ^ 4 ≤ maxWronskianRatio D w v := by
  have hn : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN : maxCoordinateValuation w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2 : (0 : Γ) < maxCoordinateValuation w v ^ 2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq : ∀ a b, w (v a) * w (v b) / maxCoordinateValuation w v ^ 2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4 : maxCoordinateValuation w v ^ 4 = maxCoordinateValuation w v ^ 2 * maxCoordinateValuation w v ^ 2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / maxCoordinateValuation w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (subringIdentity D (v 2 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3 * (w (v 0) * w (v 1) / maxCoordinateValuation w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3 * 1 := mul_le_mul_right (hq 0 1) _
      _ ≤ maxWronskianRatio D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / maxCoordinateValuation w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3 * (w (v 0) * w (v 2) / maxCoordinateValuation w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3 * 1 := mul_le_mul_right (hq 0 2) _
      _ ≤ maxWronskianRatio D w v := by rw [mul_one]; exact hpe 1 3

theorem algebraMapIdentity_263 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    logLeNatAbs (max (maxWronskianRatio D (S.w d) v) (matrixIdentityEqToP D (S.w d) (S.δ d) v)) = logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound v) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := existsWithZeroMultiplicative_2
  apply hlg
  have hw : ∀ g, ρ (S.w d g) = ρ (S.finsuppStrictBound g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0 : ∀ g, ρ (S.finsuppStrictBound g) = ρ (S.finsuppStrictBound g) := fun _ => rfl
  set xNeZeroIsHomogeneousXNotMem := jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3) with hClosedBallMembership
  set lamInProof_124 := jjImpl D (S.δ d) (v 1 / v 3) (v 2 / v 3) with hDerivativeIdentity_3
  have hjd : matrixIdentityEqToP D (S.w d) (S.δ d) v = S.w d ((∏ i, v i) * lamInProof_124 ^ 7) / maxCoordinateValuation (S.w d) v ^ 4 := rfl
  have hj0 : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound ((∏ i, v i) * xNeZeroIsHomogeneousXNotMem ^ 7) / maxCoordinateValuation S.finsuppStrictBound v ^ 4 := rfl
  obtain ⟨he, hAlgebraMapIdentity_12⟩ := prodIdentity_191 D ρ hm (S.w d) S.finsuppStrictBound hw v lamInProof_124
  rw [hm.map_max, hm.map_max, he, hjd, hAlgebraMapIdentity_12, hj0]
  have hB : S.finsuppStrictBound (lamInProof_124 - xNeZeroIsHomogeneousXNotMem) ≤ max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 2 / v 3))) :=
    powLeMax_17 K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc : max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 2 / v 3))) < S.finsuppStrictBound xNeZeroIsHomogeneousXNotMem
  · have hx : S.finsuppStrictBound lamInProof_124 = S.finsuppStrictBound xNeZeroIsHomogeneousXNotMem := by
      have := Valuation.map_add_eq_of_lt_left S.finsuppStrictBound (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd : S.finsuppStrictBound lamInProof_124 ≤ max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 2 / v 3))) := by
      have := Valuation.map_add S.finsuppStrictBound xNeZeroIsHomogeneousXNotMem (lamInProof_124 - xNeZeroIsHomogeneousXNotMem)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (prodBound_30 D S.finsuppStrictBound v lamInProof_124 hd)),
      max_eq_left (hm (prodBound_30 D S.finsuppStrictBound v xNeZeroIsHomogeneousXNotMem hc))]

theorem powEqMul_72 (γ : Γ) (n : ℕ) (hn : n ≠ 0) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  by_cases h : γ = 0
  · subst h; simp [logLeNatAbs, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [logLeNatAbs, toAdd_pow]

theorem maxIdentity_175 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (max a b) = max (logLeNatAbs a) (logLeNatAbs b) := by
  have key : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → x ≤ y → logLeNatAbs x ≤ logLeNatAbs y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]

theorem univEqMax_5 (f : Fin 4 → Γ) (hf : ∀ k, f k ≠ 0) :
    logLeNatAbs (Finset.univ.sup f) = max (logLeNatAbs (f 0)) (max (logLeNatAbs (f 1)) (max (logLeNatAbs (f 2)) (logLeNatAbs (f 3)))) := by
  have hs : Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have hNeInProof : ∀ a b : Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, maxIdentity_175 (hf 0) (hNeInProof _ _ (hf 1)), maxIdentity_175 (hf 1) (hNeInProof _ _ (hf 2)),
    maxIdentity_175 (hf 2) (hf 3)]

theorem unfoldLeAntisymmEq_41 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem unfoldLeAntisymmEq_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [unfoldLeAntisymmEq_41]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem valueNeZero_526 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) : maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
  have hij : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom : subringIdentity D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA : maxCoordinateValuation w u ≠ 0 := by
    intro h0
    have : w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp : pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have : pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')

theorem maxEqUniv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (maxWronskianRatio D w (u ∘ Equiv.swap 0 k)) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [unfoldLeAntisymmEq_55]
  rw [show (fun k : Fin 4 => max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _ : Fin 4 => maxWronskianRatio D w u) ⊔ (fun k : Fin 4 => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]

theorem algebraMapIdentity_292 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u) :
    logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  have hZ0 : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u := by
    rintro ⟨i, hi⟩
    apply hZImpl
    refine ⟨i, ?_⟩
    have h1 : pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) < maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
      rw [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, unfoldLeAntisymmEq_55]; exact hi
    have h2 := (powLeMax_20 K F D S d).2.2 _ h1
    rwa [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, unfoldLeAntisymmEq_55] at h2
  have hNeInProof : ∀ (w : Valuation F Γ) (δ : F → F) (k : Fin 4),
      max (maxWronskianRatio D w (u ∘ Equiv.swap 0 k)) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [unfoldLeAntisymmEq_55] at h
    exact valueNeZero_526 D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold dEqAdd
  rw [dif_neg hZImpl, dif_neg hZ0, powEqMul_72 _ _ (by norm_num),
    powEqMul_72 _ _ (by norm_num), maxEqUniv, maxEqUniv,
    univEqMax_5 _ (hNeInProof _ _), univEqMax_5 _ (hNeInProof _ _)]
  simp only [algebraMapIdentity_263 K F D S d]

def expInProof_108 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (logLeNatAbs γ)

theorem ofLexIdentity_6 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_5 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]

theorem expIdentity_239 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    expInProof_108 (x : Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [expInProof_108, ofLexIdentity_6]

theorem expEqZero_7 : expInProof_108 0 = 0 := by simp [expInProof_108]

theorem expNonneg_10 (γ : Γ) : 0 ≤ expInProof_108 γ := by
  unfold expInProof_108; split_ifs <;> positivity

theorem expPos_21 {γ : Γ} (h : γ ≠ 0) : 0 < expInProof_108 γ := by
  simp [expInProof_108, h, Real.exp_pos]

theorem expIdentity_227 (a b : Γ) :
    expInProof_108 (a * b) = expInProof_108 a * expInProof_108 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [expInProof_108]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [expInProof_108]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [expIdentity_239, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]

theorem expEqOne_41 : expInProof_108 1 = 1 := by
  rw [← WithZero.coe_one, expIdentity_239]
  simp

theorem expIdentity_200 (a : Γ) : expInProof_108 a⁻¹ = (expInProof_108 a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [expInProof_108]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [expIdentity_239, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]

theorem expIdentity_232 (a b : Γ) :
    expInProof_108 (a / b) = expInProof_108 a / expInProof_108 b := by
  rw [div_eq_mul_inv, expIdentity_227, expIdentity_200, div_eq_mul_inv]

theorem expIdentity_304 (a : Γ) (n : ℕ) : expInProof_108 (a ^ n) = expInProof_108 a ^ n := by
  induction n with
  | zero => simp [expEqOne_41]
  | succ n ih => rw [pow_succ, expIdentity_227, ih, pow_succ]

theorem monotoneExp_2 : Monotone expInProof_108 := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [expEqZero_7]; exact expNonneg_10 b
  have hb : b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [expIdentity_239, expIdentity_239]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))

theorem expEqMax_3 (a b : Γ) :
    expInProof_108 (max a b) = max (expInProof_108 a) (expInProof_108 b) :=
  monotoneExp_2.map_max

theorem expEqMin (a b : Γ) :
    expInProof_108 (min a b) = min (expInProof_108 a) (expInProof_108 b) :=
  monotoneExp_2.map_min

theorem expStrictBound_17 {a b : Γ} (h : a < b) (ho : primrecSucc a = primrecSucc b) :
    expInProof_108 a < expInProof_108 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [expEqZero_7]; exact expPos_21 hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [primrecSuccEqOfLex_5, primrecSuccEqOfLex_5, neg_inj] at ho
  rw [expIdentity_239, expIdentity_239]
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)

theorem logIdentity_247 (a : Γ) : logLeNatAbs a = Real.log (expInProof_108 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [logLeNatAbs, expInProof_108]
  · simp [expInProof_108, ha]

theorem expIdentity_229 {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → Γ)
    (h : ∀ i, expInProof_108 (f i) = expInProof_108 (g i)) :
    expInProof_108 (Finset.univ.sup f) = expInProof_108 (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact monotoneExp_2 (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact monotoneExp_2 (Finset.le_sup (f := f) (Finset.mem_univ j))

theorem expIdentity_264 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    expInProof_108 (S.w d g) = expInProof_108 (S.finsuppStrictBound g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [expInProof_108, if_neg h1, if_neg h2, S.size d g]

theorem expStrictBound_20 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) :
    expInProof_108 (S.finsuppStrictBound g) < expInProof_108 (S.finsuppStrictBound h) :=
  expStrictBound_17 hgh ((S.hPrimrecSuccEqZero g).trans (S.hPrimrecSuccEqZero h).symm)

theorem expIdentity_208 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, expInProof_108 (w g) = expInProof_108 (w' g))
    (u : Fin 4 → F) : expInProof_108 (maxCoordinateValuation w u) = expInProof_108 (maxCoordinateValuation w' u) :=
  expIdentity_229 _ _ fun i => hw (u i)

theorem expIdentity_238 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expInProof_108 (w g) = expInProof_108 (w' g))
    (u : Fin 4 → F) (i j : Fin 4) :
    expInProof_108 (pp D w u i j) = expInProof_108 (pp D w' u i j) := by
  unfold pp
  rw [expIdentity_232, expIdentity_232, expIdentity_304, expIdentity_304, hw,
    expIdentity_208 w w' hw]

theorem expIdentity_250 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expInProof_108 (w g) = expInProof_108 (w' g))
    (u : Fin 4 → F) : expInProof_108 (maxWronskianRatio D w u) = expInProof_108 (maxWronskianRatio D w' u) :=
  expIdentity_229 _ _ fun c => expIdentity_238 D w w' hw u c.1 c.2

theorem expIdentity_301 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expInProof_108 (w g) = expInProof_108 (w' g))
    (u : Fin 4 → F) : expInProof_108 (pairedWronskianRatio D w u) = expInProof_108 (pairedWronskianRatio D w' u) := by
  unfold pairedWronskianRatio
  rw [expEqMax_3, expEqMax_3, expIdentity_238 D w w' hw, expIdentity_238 D w w' hw]

theorem expIdentity_175 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, expInProof_108 (w g) = expInProof_108 (w' g))
    (u : Fin 4 → F) : expInProof_108 (smallerPairValuationRatio w u) = expInProof_108 (smallerPairValuationRatio w' u) := by
  unfold smallerPairValuationRatio
  simp only [expIdentity_232, expEqMin, expEqMax_3, hw, expIdentity_208 w w' hw]

theorem expEqMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h : CondSuccCondition D w u) :
    expInProof_108 (maxNonnegative_2 D w δ u) =
      max (max ((expInProof_108 (maxWronskianRatio D w u) * expInProof_108 (pairedWronskianRatio D w u)) ^ 7)
        (((expInProof_108 (w (u 0 + u 1)) / expInProof_108 (maxCoordinateValuation w u)) ^ 7 *
          expInProof_108 (maxWronskianRatio D w u) ^ 2 / expInProof_108 (smallerPairValuationRatio w u) ^ 5) ^ 7))
      (max ((expInProof_108 (smallerPairValuationRatio w u) * expInProof_108 (maxWronskianRatio D w u)) ^ 6 *
          (expInProof_108 (w (∏ i, u i)) * expInProof_108 (w (nonnegativeMaxNonnegative D δ u)) ^ 7 *
            expInProof_108 (maxCoordinateValuation w u) ^ 3) ^ 8)
        ((expInProof_108 (w (∏ i, u i)) * expInProof_108 (w (nonnegativeMaxNonnegative D δ u)) ^ 7 *
            expInProof_108 (maxCoordinateValuation w u) ^ 3) ^ 14)) := by
  simp only [maxNonnegative_2, maxNonnegative, if_pos h, map_mul, map_pow, expEqMax_3, expIdentity_227,
    expIdentity_304, expIdentity_232]

theorem subringIdentityIdentity_167 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) :
    (u 0 + u 1) * subringIdentity D ((u 0 + u 1) / u 3) =
      u 0 * subringIdentity D (u 0 / u 1) + (u 0 + u 1) * subringIdentity D (u 1 / u 3) := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring

theorem subringIdentityIdentity_220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    (u 0 + u 1) * subringIdentity D ((u 0 + u 1) / u 3) = -(u 2 * subringIdentity D (u 2 / u 3)) := by
  have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem maxBound_142 (E n s t Y : ℝ) (hn : 0 ≤ n) (hNLtE : n ≤ E) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht1Impl : t ≤ 1) (hY : 0 ≤ Y) (hYLeMax : Y ≤ max (t ^ 7 * s * E) n) :
    max ((s * E) ^ 6 * Y ^ 8) (Y ^ 14) ≤ max ((E * n) ^ 7) ((t ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
  have hE : 0 ≤ E := hn.trans hNLtE
  rcases le_max_iff.1 hYLeMax with h | h
  · have hPowEqLeTrans_6 : t ^ 56 ≤ t ^ 49 := pow_le_pow_of_le_one ht ht1Impl (by norm_num)
    have hLogEqLogLeSubOneOfPos_4 : t ^ 98 ≤ t ^ 49 := pow_le_pow_of_le_one ht ht1Impl (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (s * E) ^ 6 * (t ^ 7 * s * E) ^ 8 := by gcongr
        _ = t ^ 56 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
    · calc Y ^ 14 ≤ (t ^ 7 * s * E) ^ 14 := by gcongr
        _ = t ^ 98 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (1 * E) ^ 6 * n ^ 8 := by gcongr
        _ = E ^ 6 * n * n ^ 7 := by ring
        _ ≤ E ^ 6 * E * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring
    · calc Y ^ 14 ≤ n ^ 14 := by gcongr
        _ = n ^ 7 * n ^ 7 := by ring
        _ ≤ E ^ 7 * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring

theorem powLeMax_54 (a1 a3 m N B E n acRflInProof_3 mapMax_14 δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (hmN : a1 * a3 = m * N) (subringIdentity_61 : 0 ≤ acRflInProof_3) (hValueNonneg : 0 ≤ δ)
    (hδ : δ ≤ B / (a1 * a3) * max acRflInProof_3 mapMax_14) (h13 : m * N * acRflInProof_3 ^ 7 ≤ E * N ^ 2)
    (hq : (B * mapMax_14) ^ 7 ≤ max ((B * acRflInProof_3) ^ 7) (m ^ 5 * N ^ 2 * n)) :
    (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 ≤ max ((B / m) ^ 7 * (m / N) * E) n := by
  rw [hmN] at hδ ⊢
  have hX : 0 ≤ max acRflInProof_3 mapMax_14 := le_max_of_le_left subringIdentity_61
  have k : 0 < m ^ 5 * N ^ 2 := by positivity
  have step1Impl : (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (B * max acRflInProof_3 mapMax_14) ^ 7 / (m ^ 5 * N ^ 2) := by
    calc (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (m * N) ^ 2 * (B / (m * N) * max acRflInProof_3 mapMax_14) ^ 7 * N ^ 3 := by
          gcongr
      _ = (B * max acRflInProof_3 mapMax_14) ^ 7 / (m ^ 5 * N ^ 2) := by field_simp
  have hValuation_2 : (B * acRflInProof_3) ^ 7 ≤ B ^ 7 * (E * N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX : (B * max acRflInProof_3 mapMax_14) ^ 7 ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total acRflInProof_3 mapMax_14 with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max hValuation_2 le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left hValuation_2
  calc _ ≤ (B * max acRflInProof_3 mapMax_14) ^ 7 / (m ^ 5 * N ^ 2) := step1Impl
    _ ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) / (m ^ 5 * N ^ 2) := by gcongr
    _ = max (B ^ 7 * (E * N / m) / (m ^ 5 * N ^ 2)) (m ^ 5 * N ^ 2 * n / (m ^ 5 * N ^ 2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m) ^ 7 * (m / N) * E) n := by
        congr 1
        · field_simp
        · field_simp

theorem maxIdentity_291 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    maxCoordinateValuation w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)

theorem maxIdentity_268 (A B C ContainsSpecialLinearPtsCondition spanRangeIndicatorBase : ℝ)
    (h : ContainsSpecialLinearPtsCondition = spanRangeIndicatorBase ∨ (max (C * ContainsSpecialLinearPtsCondition ^ 8) (ContainsSpecialLinearPtsCondition ^ 14) ≤ max A B ∧ max (C * spanRangeIndicatorBase ^ 8) (spanRangeIndicatorBase ^ 14) ≤ max A B)) :
    max (max A B) (max (C * spanRangeIndicatorBase ^ 8) (spanRangeIndicatorBase ^ 14)) = max (max A B) (max (C * ContainsSpecialLinearPtsCondition ^ 8) (ContainsSpecialLinearPtsCondition ^ 14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]

theorem maxBound_211 (a0 a1 a2 a3 B E n s N P acRflInProof acRflInProof_3 acRflInProof_2 mapMax_14 J δ tendstoGtAtTop fractionRingAlgebraMap : ℝ)
    (ha0 : a0 = a1) (ha2Impl : a2 = a3) (h1 : 0 < a1) (h3 : 0 < a3) (hB : 0 < B)
    (hN : N = max a1 a3) (hs : s = min a1 a3 / max a1 a3) (hP : P = (a1 * a3) ^ 2)
    (h13 : a1 * a3 * acRflInProof_3 ^ 7 / N ^ 2 ≤ E) (h01Impl : a0 * a1 * acRflInProof ^ 7 / N ^ 2 ≤ n)
    (h23 : a2 * a3 * acRflInProof_2 ^ 7 / N ^ 2 ≤ n) (hn : 0 ≤ n) (hNLtE : n ≤ E)
    (hB1 : B ≤ a1) (frameInProof_3 : B ≤ a3) (subringIdentity_61 : 0 ≤ acRflInProof_3) (hValueNonneg_171 : 0 ≤ mapMax_14)
    (hq1Impl : B * mapMax_14 ≤ max (a0 * acRflInProof) (B * acRflInProof_3)) (hq2Impl : B * mapMax_14 = a2 * acRflInProof_2)
    (hJImpl : J ≤ max acRflInProof_3 mapMax_14) (hδ : δ = B * J / (a1 * a3))
    (hr0 : tendstoGtAtTop ≤ δ) (hrd : fractionRingAlgebraMap ≤ δ) (hValueNonneg_54 : 0 ≤ tendstoGtAtTop) (hValueNonneg_91 : 0 ≤ fractionRingAlgebraMap) :
    max ((s * E) ^ 6 * (P * tendstoGtAtTop ^ 7 * N ^ 3) ^ 8) ((P * tendstoGtAtTop ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) ∧
      max ((s * E) ^ 6 * (P * fractionRingAlgebraMap ^ 7 * N ^ 3) ^ 8) ((P * fractionRingAlgebraMap ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) := by
  rw [ha0] at h01Impl hq1Impl
  rw [ha2Impl] at h23 hq2Impl
  set m := min a1 a3 with hMulEqUnits
  have hm : 0 < m := lt_min h1 h3
  have hNpos : 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN : a1 * a3 = m * N := by
    rw [hN, hMulEqUnits]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have hValueNonneg : 0 ≤ δ := hValueNonneg_54.trans hr0
  have hLe_2 : δ ≤ B / (a1 * a3) * max acRflInProof_3 mapMax_14 := by
    rw [hδ]
    calc B * J / (a1 * a3) ≤ B * max acRflInProof_3 mapMax_14 / (a1 * a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJImpl hB.le) (by positivity)
      _ = B / (a1 * a3) * max acRflInProof_3 mapMax_14 := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_iff₀ hN2] at h13 h01Impl h23
  have hValuation_2 : m * N * acRflInProof_3 ^ 7 ≤ E * N ^ 2 := by rw [← hmN]; exact h13
  have hq : (B * mapMax_14) ^ 7 ≤ max ((B * acRflInProof_3) ^ 7) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total a1 a3 with h | h
    · have hm1 : m = a1 := min_eq_left h
      rcases le_max_iff.1 hq1Impl with h' | h'
      · apply le_max_of_le_right
        calc (B * mapMax_14) ^ 7 ≤ (a1 * acRflInProof) ^ 7 := by gcongr
          _ = a1 ^ 5 * (a1 * a1 * acRflInProof ^ 7) := by ring
          _ ≤ a1 ^ 5 * (n * N ^ 2) := by gcongr
          _ = m ^ 5 * N ^ 2 * n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have hMBound : m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [hq2Impl]
      calc (a3 * acRflInProof_2) ^ 7 = a3 ^ 5 * (a3 * a3 * acRflInProof_2 ^ 7) := by ring
        _ ≤ a3 ^ 5 * (n * N ^ 2) := by gcongr
        _ = m ^ 5 * N ^ 2 * n := by rw [hMBound]; ring
  have hHNposIdentity_3 := powLeMax_54 a1 a3 m N B E n acRflInProof_3 mapMax_14 δ hm hNpos hB hmN subringIdentity_61 hValueNonneg hLe_2
    hValuation_2 hq
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hNpos, hN]; exact min_le_max
  have ht1Impl : B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 frameInProof_3
  have hT : (B / N) ^ 7 * E ^ 2 / s ^ 5 = (B / m) ^ 7 * s ^ 2 * E ^ 2 := by
    rw [hs]; field_simp
  rw [hT]
  have key : ∀ r, 0 ≤ r → r ≤ δ →
      max ((s * E) ^ 6 * (P * r ^ 7 * N ^ 3) ^ 8) ((P * r ^ 7 * N ^ 3) ^ 14) ≤
      max ((E * n) ^ 7) (((B / m) ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
    intro r hr hAevalEqNeZero
    apply maxBound_142 E n s (B / m) _ hn hNLtE hs0 hs1 (by positivity) ht1Impl (by rw [hP]; positivity)
    calc P * r ^ 7 * N ^ 3 ≤ (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 := by rw [hP]; gcongr
      _ ≤ _ := hHNposIdentity_3
      _ = max ((B / m) ^ 7 * s * E) n := by rw [hs]
  exact ⟨key tendstoGtAtTop hValueNonneg_54 hr0, key fractionRingAlgebraMap hValueNonneg_91 hrd⟩

theorem algebraMapIdentity_272 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hz0Impl : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (distMvPolynomial : pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (inlInr : CondSuccCondition D S.finsuppStrictBound u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  classical
  have hw : ∀ g, expInProof_108 (S.w d g) = expInProof_108 (S.finsuppStrictBound g) := expIdentity_264 S d
  have hNeInProof := hu.ne
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, coeffInProof_53⟩ := inlInr
  have hNdImpl : CondSuccCondition D (S.w d) u := by
    refine ⟨distMvPolynomial, ?_, ?_⟩
    · by_contra hc
      have h1 := monotoneExp_2 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (expStrictBound_20 S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := monotoneExp_2 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (expStrictBound_20 S coeffInProof_53) (not_lt.2 h1)
  have hPermIdentity : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
    have h : u 0 = (u 0 + u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have epsInProof_12 : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    have h : u 2 = -(u 0 + u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [logIdentity_247, logIdentity_247]
  congr 1
  rw [expEqMax D _ _ _ hNdImpl, expEqMax D _ _ _ ⟨hz0Impl, hb1, coeffInProof_53⟩,
    expIdentity_250 D _ _ hw, expIdentity_301 D _ _ hw, expIdentity_175 _ _ hw, expIdentity_208 _ _ hw]
  simp only [hw]
  apply maxIdentity_268
  set jd := nonnegativeMaxNonnegative D (S.δ d) u with hjd
  set j0Impl := nonnegativeMaxNonnegative D S.δ0 u with hj0
  by_cases hlt : S.finsuppStrictBound (jd - j0Impl) < S.finsuppStrictBound j0Impl
  · left
    have h : S.finsuppStrictBound jd = S.finsuppStrictBound j0Impl := by
      have e : jd = j0Impl + (jd - j0Impl) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have hFinrankIdentity_13 : S.finsuppStrictBound jd ≤ S.finsuppStrictBound (jd - j0Impl) := by
    have e : jd = j0Impl + (jd - j0Impl) := by ring
    calc S.finsuppStrictBound jd = S.finsuppStrictBound (j0Impl + (jd - j0Impl)) := by rw [← e]
      _ ≤ max (S.finsuppStrictBound j0Impl) (S.finsuppStrictBound (jd - j0Impl)) := Valuation.map_add _ _ _
      _ = S.finsuppStrictBound (jd - j0Impl) := max_eq_right hlt
  have hr0 := monotoneExp_2 hlt
  have hrd := monotoneExp_2 hFinrankIdentity_13
  have hjj := monotoneExp_2 (powLeMax_17 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
  rw [expEqMax_3] at hjj
  have hdiff : jd - j0Impl = (u 0 + u 1) * (jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
      jjImpl D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) / (u 1 * u 3) := by
    rw [hjd, hj0]; unfold nonnegativeMaxNonnegative; ring
  have hEvalIdentity_3 : expInProof_108 (S.finsuppStrictBound (jd - j0Impl)) = expInProof_108 (S.finsuppStrictBound (u 0 + u 1)) *
      expInProof_108 (S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        jjImpl D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3))) /
      (expInProof_108 (S.finsuppStrictBound (u 1)) * expInProof_108 (S.finsuppStrictBound (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, expIdentity_232, expIdentity_227, expIdentity_227]
  have hq1Impl := monotoneExp_2 (Valuation.map_add S.finsuppStrictBound (u 0 * subringIdentity D (u 0 / u 1))
    ((u 0 + u 1) * subringIdentity D (u 1 / u 3)))
  rw [← subringIdentityIdentity_167 D u (hNeInProof 0) (hNeInProof 1) (hNeInProof 3) hbe] at hq1Impl
  simp only [map_mul, expEqMax_3, expIdentity_227] at hq1Impl
  have hq2Impl := congrArg (fun z => expInProof_108 (S.finsuppStrictBound z))
    (subringIdentityIdentity_220 D u (hNeInProof 2) (hNeInProof 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, expIdentity_227] at hq2Impl
  have hpp : ∀ i j, expInProof_108 (pp D S.finsuppStrictBound u i j) = expInProof_108 (S.finsuppStrictBound (u i)) *
      expInProof_108 (S.finsuppStrictBound (u j)) * expInProof_108 (S.finsuppStrictBound (subringIdentity D (u i / u j))) ^ 7 /
        expInProof_108 (maxCoordinateValuation S.finsuppStrictBound u) ^ 2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, expIdentity_232, expIdentity_227, expIdentity_304]
  have h13 : expInProof_108 (pp D S.finsuppStrictBound u 1 3) ≤ expInProof_108 (maxWronskianRatio D S.finsuppStrictBound u) :=
    monotoneExp_2 (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4))))
  have h01Impl : expInProof_108 (pp D S.finsuppStrictBound u 0 1) ≤ expInProof_108 (pairedWronskianRatio D S.finsuppStrictBound u) :=
    monotoneExp_2 (le_max_left _ _)
  have h23 : expInProof_108 (pp D S.finsuppStrictBound u 2 3) ≤ expInProof_108 (pairedWronskianRatio D S.finsuppStrictBound u) :=
    monotoneExp_2 (le_max_right _ _)
  rw [hpp] at h13 h01Impl h23
  have aevalInProof_81 : expInProof_108 (maxCoordinateValuation S.finsuppStrictBound u) =
      max (expInProof_108 (S.finsuppStrictBound (u 1))) (expInProof_108 (S.finsuppStrictBound (u 3))) := by
    rw [maxIdentity_291, expEqMax_3, expEqMax_3, expEqMax_3, hPermIdentity, epsInProof_12,
      max_self, max_self]
  have hsvImpl : expInProof_108 (smallerPairValuationRatio S.finsuppStrictBound u) = min (expInProof_108 (S.finsuppStrictBound (u 1)))
      (expInProof_108 (S.finsuppStrictBound (u 3))) /
        max (expInProof_108 (S.finsuppStrictBound (u 1))) (expInProof_108 (S.finsuppStrictBound (u 3))) := by
    unfold smallerPairValuationRatio
    rw [expIdentity_232, expEqMin, expEqMax_3, expEqMax_3, hPermIdentity, epsInProof_12,
      max_self, max_self, aevalInProof_81]
  have hPv : expInProof_108 (S.finsuppStrictBound (∏ i, u i)) =
      (expInProof_108 (S.finsuppStrictBound (u 1)) * expInProof_108 (S.finsuppStrictBound (u 3))) ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, expIdentity_227]
    rw [hPermIdentity, epsInProof_12]
    ring
  have hpos : ∀ g, g ≠ 0 → 0 < expInProof_108 (S.finsuppStrictBound g) :=
    fun g hg => expPos_21 ((Valuation.ne_zero_iff _).2 hg)
  exact maxBound_211 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hPermIdentity]) (by rw [epsInProof_12])
    (hpos _ (hNeInProof 1)) (hpos _ (hNeInProof 3)) (hpos _ hbe) aevalInProof_81 hsvImpl hPv h13 h01Impl h23
    (expNonneg_10 _) (monotoneExp_2 hz0Impl.le) (monotoneExp_2 hb1.le)
    (monotoneExp_2 coeffInProof_53.le) (expNonneg_10 _) (expNonneg_10 _) hq1Impl hq2Impl hjj hEvalIdentity_3
    hr0 hrd (expNonneg_10 _) (expNonneg_10 _)

theorem multiplicativeIdentity_44 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm

theorem multiplicativeEqR_5 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold logLeNatAbs
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem primrecSuccIdentity_235 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem existsMonotonePrimrecSucc : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, primrecSucc γ = 0 → φ γ = γ) ∧
    (∀ a b : Γ, logLeNatAbs a = logLeNatAbs b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, logLeNatAbs (φ γ) = logLeNatAbs γ := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0 : ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1 : (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have hmkImpl : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases multiplicativeIdentity_44 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [primrecSuccIdentity_235] at hγ
      have hn : n = 0 := by omega
      rw [hmkImpl, hn]
  · rcases multiplicativeIdentity_44 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases multiplicativeIdentity_44 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [multiplicativeEqR_5, multiplicativeEqR_5] at hab
        rw [hmkImpl, hmkImpl, hab]
  · rcases multiplicativeIdentity_44 γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [hmkImpl, multiplicativeEqR_5, multiplicativeEqR_5]

theorem divEqMulInvMulLeMulLe {a b : Γ} (h : a ≤ b) (c : Γ) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem maxBound_48 (e n b s j : Γ) (hn : n ≤ e) (hs : s ≤ 1) (hs0 : s ≠ 0) (hb : s ≤ b)
    (hj : j ≤ max (s * e) n) :
    max (max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7)) (max ((s * e) ^ 6 * j ^ 8) (j ^ 14)) =
      max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7) := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs0
  have ht : (s * e) ^ 14 ≤ (b ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
    have h2 : (s * e) ^ 2 = s ^ 7 * e ^ 2 / s ^ 5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3 : (s * e) ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
      rw [h2]
      exact divEqMulInvMulLeMulLe (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr : n ^ 14 ≤ (e * n) ^ 7 := by
    calc n ^ 14 = n ^ 7 * n ^ 7 := by rw [← pow_add]
      _ ≤ e ^ 7 * n ^ 7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e * n) ^ 7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s * e) n with constantZeroNumberField | constantZeroNumberField
  · rw [max_eq_right constantZeroNumberField] at hj
    have h6Impl : (s * e) ^ 6 * n ^ 8 ≤ (e * n) ^ 7 := by
      calc (s * e) ^ 6 * n ^ 8 = s ^ 6 * (e ^ 6 * n * n ^ 7) := by
            rw [mul_pow, show (8 : ℕ) = 1 + 7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1 * (e ^ 6 * e * n ^ 7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e * n) ^ 7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans h6Impl)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left constantZeroNumberField] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s * e) ^ 14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)

theorem maxIdentity_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (h0 : w (u 0) = maxCoordinateValuation w u)
    (hN : ¬ (w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3))) :
    smallerPairValuationRatio w u = max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u ∧ smallerPairValuationRatio w u ≤ 1 ∧ smallerPairValuationRatio w u ≠ 0 ∧
      smallerPairValuationRatio w u ≤ w (u 0 + u 1) / maxCoordinateValuation w u := by
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM : max (w (u 2)) (w (u 3)) ≤ maxCoordinateValuation w u := max_le (hle 2) (hle 3)
  have h10Impl : w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have hscImpl : smallerPairValuationRatio w u = max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [max_eq_left h10Impl, h0, min_eq_right hM]
  have h2 : u 2 = -(u 0 + u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe : max (w (u 2)) (w (u 3)) ≤ w (u 0 + u 1) := by
    by_cases h3 : w (u 3) ≤ w (u 0 + u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1 : w (u 1) ≤ w (u 0 + u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have h00Impl : w (u 0) ≤ w (u 0 + u 1) := by
        have := Valuation.map_sub w (u 0 + u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at h00Impl
      exact hM.trans h00Impl
  have hM0Impl : max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨hscImpl, ?_, ?_, ?_⟩
  · rw [hscImpl]
    exact (divEqMulInvMulLeMulLe hM _).trans (div_self inlInr).le
  · rw [hscImpl]
    exact div_ne_zero hM0Impl inlInr
  · rw [hscImpl]
    exact divEqMulInvMulLeMulLe hbe _

theorem prodLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (h0 : w (u 0) = maxCoordinateValuation w u)
    (hscImpl : smallerPairValuationRatio w u = max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u) (x : F)
    (hx : w x ≤ max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) :
    w ((∏ i, u i) * x ^ 7) / maxCoordinateValuation w u ^ 4 ≤ max (smallerPairValuationRatio w u * maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have extInProof_11 : maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u * maxCoordinateValuation w u ^ 3 := by rw [pow_succ']
  have hPowBound_4 : maxCoordinateValuation w u ^ 3 = maxCoordinateValuation w u * maxCoordinateValuation w u ^ 2 := by rw [pow_succ']
  have hprodImpl : w ((∏ i, u i) * x ^ 7) =
      maxCoordinateValuation w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp : pp D w u 1 3 ≤ maxWronskianRatio D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL : w ((∏ i, u i) * x ^ 7) / maxCoordinateValuation w u ^ 4 =
        w (u 2) * (w (u 1) * w (u 3) * w x ^ 7) / maxCoordinateValuation w u ^ 3 := by
      rw [hprodImpl, extInProof_11, show maxCoordinateValuation w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        maxCoordinateValuation w u * (w (u 2) * (w (u 1) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ inlInr]
    have hR : smallerPairValuationRatio w u * pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1) * w (u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7) / maxCoordinateValuation w u ^ 3 := by
      unfold Arithmetic.LevelSeven.pp
      rw [hscImpl, div_mul_div_comm, ← hPowBound_4, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i) * x ^ 7) / maxCoordinateValuation w u ^ 4 ≤ smallerPairValuationRatio w u * pp D w u 1 3 := by
          rw [hL, hR]
          exact divEqMulInvMulLeMulLe
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ smallerPairValuationRatio w u * maxWronskianRatio D w u := mul_le_mul' le_rfl hpp
  · have hL : w ((∏ i, u i) * x ^ 7) / maxCoordinateValuation w u ^ 4 =
        w (u 1) * (w (u 2) * w (u 3) * w x ^ 7) / maxCoordinateValuation w u ^ 3 := by
      rw [hprodImpl, extInProof_11, show maxCoordinateValuation w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        maxCoordinateValuation w u * (w (u 1) * (w (u 2) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ inlInr]
    have hR : pp D w u 2 3 = maxCoordinateValuation w u *
        (w (u 2) * w (u 3) * w (subringIdentity D (u 2 / u 3)) ^ 7) / maxCoordinateValuation w u ^ 3 := by
      unfold Arithmetic.LevelSeven.pp
      rw [hPowBound_4, mul_div_mul_left _ _ inlInr, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact divEqMulInvMulLeMulLe
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _

theorem algebraMapIdentity_202 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hz0Impl : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (distMvPolynomial : pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hNdImpl : ¬ CondSuccCondition D (S.w d) u) (hd : S.w d (u 0) = maxCoordinateValuation (S.w d) u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  obtain ⟨φ, measurableInProof_43, ratFunc_97, hCompDerIdentity, hMapMax_6⟩ := existsMonotonePrimrecSucc
  have hw : ∀ g, φ (S.w d g) = S.finsuppStrictBound g := by
    intro g
    rw [hCompDerIdentity (S.w d g) (S.finsuppStrictBound g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact ratFunc_97 _ (S.hPrimrecSuccEqZero g)
  have hb0Impl : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot : φ ⊥ = ⊥ := by rw [hb0Impl, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => measurableInProof_43.map_sup x y
  have hnA : φ (maxCoordinateValuation (S.w d) u) = maxCoordinateValuation S.finsuppStrictBound u := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp : ∀ i j, φ (pp D (S.w d) u i j) = pp D S.finsuppStrictBound u i j := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (maxWronskianRatio D (S.w d) u) = maxWronskianRatio D S.finsuppStrictBound u := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (pairedWronskianRatio D (S.w d) u) = pairedWronskianRatio D S.finsuppStrictBound u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [measurableInProof_43.map_max, hpp, hpp]
  have hscImpl : φ (smallerPairValuationRatio (S.w d) u) = smallerPairValuationRatio S.finsuppStrictBound u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [map_div₀, measurableInProof_43.map_min, measurableInProof_43.map_max, measurableInProof_43.map_max, hw, hw, hw, hw, hnA]
  have hd0Impl : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := by rw [← hw, ← hnA, hd]
  have hlt : ∀ g h, S.finsuppStrictBound g < S.finsuppStrictBound h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := measurableInProof_43 (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have inlInr : ¬ (S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (u 1) ∧ S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (u 3)) :=
    fun h => hNdImpl ⟨distMvPolynomial, hlt _ _ h.1, hlt _ _ h.2⟩
  have hMaxNonnegativeIdentity : maxNonnegative D (S.w d) (S.δ d) u = matrixIdentityEqToP D (S.w d) (S.δ d) u := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_neg hNdImpl, if_pos hd]
  have hMaxNonnegativeNeNeZeroPow : maxNonnegative D S.finsuppStrictBound S.δ0 u = matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_neg (fun h => inlInr ⟨h.2.1, h.2.2⟩), if_pos hd0Impl]
  obtain ⟨JdImpl, hJdImpl⟩ : ∃ JdImpl, JdImpl = S.finsuppStrictBound ((∏ i, u i) *
      jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3) ^ 7) / maxCoordinateValuation S.finsuppStrictBound u ^ 4 := ⟨_, rfl⟩
  obtain ⟨J0Impl, hJ0Impl⟩ : ∃ J0Impl, J0Impl = S.finsuppStrictBound ((∏ i, u i) *
      jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) ^ 7) / maxCoordinateValuation S.finsuppStrictBound u ^ 4 := ⟨_, rfl⟩
  have hjk : φ (matrixIdentityEqToP D (S.w d) (S.δ d) u) = JdImpl := by
    rw [hJdImpl]; unfold Arithmetic.LevelSeven.matrixIdentityEqToP; rw [map_div₀, map_pow, hw, hnA]
  have hUnivEqBy_6 : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u = J0Impl := by rw [hJ0Impl]; rfl
  have hz : ∀ (w : Valuation F Γ) (δ : F → F), maxNonnegative_2 D w δ u =
      max (max ((maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7)
        (((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7))
      (max ((smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8) (maxNonnegative D w δ u ^ 14)) := fun _ _ => rfl
  have key : φ (maxNonnegative_2 D (S.w d) (S.δ d) u) = maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
    rw [hz, hz, hMaxNonnegativeIdentity, hMaxNonnegativeNeNeZeroPow, hUnivEqBy_6]
    simp only [measurableInProof_43.map_max, map_mul, map_pow, map_div₀, hep, hnn, hscImpl, hw, hnA, hjk]
    obtain ⟨hScNeZero, hs1, hsn, hsbImpl⟩ := maxIdentity_104 D S.finsuppStrictBound u hu hd0Impl inlInr
    have hnle : pairedWronskianRatio D S.finsuppStrictBound u ≤ maxWronskianRatio D S.finsuppStrictBound u := hz0Impl.le
    have hB := powLeMax_17 K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit : jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3) = jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3) - jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt : max (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) <
        S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq : S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [hJdImpl, hJ0Impl, map_mul, map_mul, map_pow, map_pow, heq]
    · have h0le := not_lt.mp hgt
      have hdle : S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le h0le hB)
      have gam_3 := hJdImpl ▸ prodLeMax_2 D S.finsuppStrictBound u hu hd0Impl hScNeZero _ hdle
      have hA0Impl := hJ0Impl ▸ prodLeMax_2 D S.finsuppStrictBound u hu hd0Impl hScNeZero _ h0le
      rw [maxBound_48 _ _ _ _ _ hnle hs1 hsn hsbImpl gam_3,
        maxBound_48 _ _ _ _ _ hnle hs1 hsn hsbImpl hA0Impl]
  rw [← hMapMax_6, key]

theorem ofLexIdentity_23 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_11 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]

theorem mulEqAdd_185 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, ofLexIdentity_23, ofLexIdentity_23, ofLexIdentity_23, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem withZeroNeZeroIffExistsEq_5 (x : Γ) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  by_cases hx : x = 0
  · simp [hx, logLeNatAbs]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, ofLexIdentity_23, ofLexIdentity_23, toAdd_inv, ofLex_neg, Prod.fst_neg]

theorem powEqMul_71 (x : Γ) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  by_cases hx : x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, ofLexIdentity_23]
      simp
    · simp [hx, logLeNatAbs]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, ofLexIdentity_23, ofLexIdentity_23, toAdd_pow]
  simp [nsmul_eq_mul]

theorem ltOfLtOfLeZeroLtIffLe_9 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_23, ofLexIdentity_23]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))

theorem xLtY_17 {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  by_contra h'
  linarith [ltOfLtOfLeZeroLtIffLe_9 hy (not_lt.1 h')]

theorem xEqY_81 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : primrecSucc x = primrecSucc y)
    (h : logLeNatAbs x = logLeNatAbs y) : x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_23, ofLexIdentity_23] at h
  rw [primrecSuccEqOfLex_11, primrecSuccEqOfLex_11, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho

theorem maxIdentity_159 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (ltOfLtOfLeZeroLtIffLe_9 hx h)]
  · rw [max_eq_left h, max_eq_left (ltOfLtOfLeZeroLtIffLe_9 hy h)]

theorem minIdentity_25 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (min x y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (ltOfLtOfLeZeroLtIffLe_9 hx h)]
  · rw [min_eq_right h, min_eq_right (ltOfLtOfLeZeroLtIffLe_9 hy h)]

def MapMaxCondition (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ logLeNatAbs x = logLeNatAbs y

theorem mulEqZero_76 {x x' y y' : Γ} (h : MapMaxCondition x x') (k : MapMaxCondition y y') :
    MapMaxCondition (x * y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy : y = 0
  · simp [hy, k.1.1 hy]
  rw [mulEqAdd_185 hx hy, mulEqAdd_185 (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]

theorem mapMax_7 {x x' : Γ} (h : MapMaxCondition x x') : MapMaxCondition x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [withZeroNeZeroIffExistsEq_5, withZeroNeZeroIffExistsEq_5, h.2]⟩

theorem divEqMulInv_2 {x x' y y' : Γ} (h : MapMaxCondition x x') (k : MapMaxCondition y y') :
    MapMaxCondition (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mulEqZero_76 h (mapMax_7 k)

theorem powEqZeroIff {x x' : Γ} (h : MapMaxCondition x x') (n : ℕ) :
    MapMaxCondition (x ^ n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [powEqMul_71, powEqMul_71, h.2]⟩

theorem maxInProof_85 {x x' y y' : Γ} (h : MapMaxCondition x x') (k : MapMaxCondition y y') :
    MapMaxCondition (max x y) (max x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le : (0 : Γ) ≤ y), max_eq_right (zero_le : (0 : Γ) ≤ y')]
    exact k
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le : (0 : Γ) ≤ x), max_eq_left (zero_le : (0 : Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [maxIdentity_159 hx hy, maxIdentity_159 hx' hy', h.2, k.2]

theorem minInProof_11 {x x' y y' : Γ} (h : MapMaxCondition x x') (k : MapMaxCondition y y') :
    MapMaxCondition (min x y) (min x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le : (0 : Γ) ≤ y), min_eq_left (zero_le : (0 : Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le : (0 : Γ) ≤ x), min_eq_right (zero_le : (0 : Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [minIdentity_25 hx hy, minIdentity_25 hx' hy', h.2, k.2]

theorem supInProof_10 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, MapMaxCondition (f i) (g i)) : MapMaxCondition (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxInProof_85 (h a) ih


theorem mapMax_5 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (g : F) :
    MapMaxCondition (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩

theorem supInProof_11 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (a : Fin 4 → F) :
    MapMaxCondition (maxCoordinateValuation v1 a) (maxCoordinateValuation v2 a) :=
  supInProof_10 _ _ _ fun _ => mapMax_5 hl _

theorem unfoldSup {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u : Fin 4 → F) :
    MapMaxCondition (maxWronskianRatio D v1 u) (maxWronskianRatio D v2 u) := by
  unfold maxWronskianRatio
  exact supInProof_10 _ _ _ fun c => by
    unfold pp
    exact divEqMulInv_2 (mapMax_5 hl _) (powEqZeroIff (supInProof_11 hl _) 2)

theorem nonnegativeInProof_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u : Fin 4 → F) :
    MapMaxCondition (pairedWronskianRatio D v1 u) (pairedWronskianRatio D v2 u) := by
  unfold pairedWronskianRatio pp
  exact maxInProof_85
    (divEqMulInv_2 (mapMax_5 hl _) (powEqZeroIff (supInProof_11 hl _) 2))
    (divEqMulInv_2 (mapMax_5 hl _) (powEqZeroIff (supInProof_11 hl _) 2))

theorem unfoldMin {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u : Fin 4 → F) :
    MapMaxCondition (smallerPairValuationRatio v1 u) (smallerPairValuationRatio v2 u) := by
  unfold smallerPairValuationRatio
  exact divEqMulInv_2 (minInProof_11 (maxInProof_85 (mapMax_5 hl _)
    (mapMax_5 hl _)) (maxInProof_85 (mapMax_5 hl _) (mapMax_5 hl _)))
    (supInProof_11 hl _)

def mapMax_6 {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  w ((∏ i, existsFrameFlat u i) * m ^ 7) / maxCoordinateValuation w (existsFrameFlat u) ^ 4

def maxNonnegative_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  max (max ((maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7)
      (((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7))
    (max ((smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * mapMax_6 u w m ^ 8) (mapMax_6 u w m ^ 14))

theorem maxNonnegativeIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F) (hN : ¬ CondSuccCondition D w u)
    (h0 : w (u 0) ≠ maxCoordinateValuation w u) :
    maxNonnegative_2 D w δ u = maxNonnegative_5 D u w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [maxNonnegative_2, maxNonnegative, hN, h0, ↓reduceIte]
  rfl

theorem maxNonnegative_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, logLeNatAbs (v1 g) = logLeNatAbs (v2 g)) (u : Fin 4 → F)
    (m : F) : MapMaxCondition (maxNonnegative_5 D u v1 m) (maxNonnegative_5 D u v2 m) := by
  have hJImpl : MapMaxCondition (mapMax_6 u v1 m) (mapMax_6 u v2 m) :=
    divEqMulInv_2 (mapMax_5 hl _) (powEqZeroIff (supInProof_11 hl _) 4)
  have he := unfoldSup D hl u
  have hs := unfoldMin hl u
  exact maxInProof_85 (maxInProof_85 (powEqZeroIff (mulEqZero_76 he
    (nonnegativeInProof_5 D hl u)) 7) (powEqZeroIff (divEqMulInv_2 (mulEqZero_76
    (powEqZeroIff (divEqMulInv_2 (mapMax_5 hl _) (supInProof_11 hl _)) 7)
    (powEqZeroIff he 2)) (powEqZeroIff hs 5)) 7))
    (maxInProof_85 (mulEqZero_76 (powEqZeroIff (mulEqZero_76 hs he) 6)
    (powEqZeroIff hJImpl 8)) (powEqZeroIff hJImpl 14))

theorem maxNonnegativeIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m = w m') :
    maxNonnegative_5 D u w m = maxNonnegative_5 D u w m' := by
  simp only [maxNonnegative_5, mapMax_6, map_mul, map_pow, h]



theorem leSupMemUnivLe_17 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem valuePos_211 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < maxCoordinateValuation w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (leSupMemUnivLe_17 w u 0)

theorem leAntisymmSupLeEq_8 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact leSupMemUnivLe_17 w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact leSupMemUnivLe_17 w (existsFrameFlat u) 2
    · exact leSupMemUnivLe_17 w (existsFrameFlat u) 3
    · exact leSupMemUnivLe_17 w (existsFrameFlat u) 0
    · exact leSupMemUnivLe_17 w (existsFrameFlat u) 1

theorem prodEqMul_4 {F : Type} [Field F]
    (u : Fin 4 → F) : ∏ i, existsFrameFlat u i = u 0 * u 1 * u 2 * u 3 := by
  rw [Fin.prod_univ_four]
  show u 2 * u 3 * u 0 * u 1 = _
  ring

theorem subringIdentityLeMul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    mapMax_6 u w (subringIdentity D (u 3 / u 1)) ≤ smallerPairValuationRatio w u * maxWronskianRatio D w u := by
  have hn := valuePos_211 w u hu
  have hp : pp D w u 3 1 ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key : mapMax_6 u w (subringIdentity D (u 3 / u 1)) =
      w (u 0) * w (u 2) / maxCoordinateValuation w u ^ 2 * pp D w u 3 1 := by
    unfold mapMax_6 pp
    rw [leAntisymmSupLeEq_8]
    rw [prodEqMul_4]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold smallerPairValuationRatio
  have h1 : w (u 0) * w (u 2) / maxCoordinateValuation w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (leSupMemUnivLe_17 w u 2)
  have h2 : w (u 0) * w (u 2) / maxCoordinateValuation w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (leSupMemUnivLe_17 w u 0)
  calc w (u 0) * w (u 2) / maxCoordinateValuation w u ^ 2 = w (u 0) * w (u 2) / maxCoordinateValuation w u / maxCoordinateValuation w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le

theorem subringIdentityLeNonnegative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    mapMax_6 u w (subringIdentity D (u 0 / u 1)) ≤ pairedWronskianRatio D w u := by
  have hn := valuePos_211 w u hu
  have key : mapMax_6 u w (subringIdentity D (u 0 / u 1)) =
      w (u 2) * w (u 3) / maxCoordinateValuation w u ^ 2 * pp D w u 0 1 := by
    unfold mapMax_6 pp
    rw [leAntisymmSupLeEq_8]
    rw [prodEqMul_4]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h : w (u 2) * w (u 3) / maxCoordinateValuation w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (leSupMemUnivLe_17 w u 2) (leSupMemUnivLe_17 w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)

theorem unfoldMapMulLe {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m ≤ w m') :
    mapMax_6 u w m ≤ mapMax_6 u w m' := by
  unfold mapMax_6
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le

theorem addBound_700 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) :
    smallerPairValuationRatio w u ≤ w (u 0 + u 1) / maxCoordinateValuation w u := by
  unfold smallerPairValuationRatio
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e : w (u 0) = w ((u 0 + u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e : w (u 2) = w (-(u 0 + u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h

theorem valuePos_271 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < smallerPairValuationRatio w u := by
  unfold smallerPairValuationRatio
  refine zero_lt_iff.2 (div_ne_zero ?_ (valuePos_211 w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'

theorem oneBound_246 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : smallerPairValuationRatio w u ≤ 1 := by
  unfold smallerPairValuationRatio
  rw [div_le_one₀ (valuePos_211 w u hu)]
  exact min_le_of_left_le (max_le (leSupMemUnivLe_17 w u 0) (leSupMemUnivLe_17 w u 1))

theorem maxNonnegativeEqMax_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hz : pairedWronskianRatio D w u < maxWronskianRatio D w u) (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) (m : F)
    (hm : mapMax_6 u w m ≤ smallerPairValuationRatio w u * maxWronskianRatio D w u ∨ mapMax_6 u w m ≤ pairedWronskianRatio D w u) :
    maxNonnegative_5 D u w m = max ((maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7)
      (((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7) := by
  unfold maxNonnegative_5
  apply max_eq_left
  have hs1 := oneBound_246 w u hu.ne
  have hs0 := valuePos_271 w u hu.ne
  have hst := addBound_700 D w u hu hb
  have hNe := hz.le
  generalize mapMax_6 u w m = j at hm ⊢
  generalize smallerPairValuationRatio w u = s at *
  generalize maxWronskianRatio D w u = e at *
  generalize pairedWronskianRatio D w u = N at *
  generalize w (u 0 + u 1) / maxCoordinateValuation w u = t at *
  rcases hm with h | h
  · have key : (s * e) ^ 14 ≤ (t ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
      rw [show (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s * e) ^ 14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have k1Impl : e ^ 6 * N ^ 8 ≤ (e * N) ^ 7 :=
      calc e ^ 6 * N ^ 8 = e ^ 6 * N ^ 7 * N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e ^ 6 * N ^ 7 * e := mul_le_mul_right hNe _
        _ = (e * N) ^ 7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ e ^ 6 * N ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := k1Impl.trans (le_max_left _ _)
    · calc j ^ 14 ≤ N ^ 14 := pow_le_pow_left' h 14
        _ = N ^ 6 * N ^ 8 := by rw [← pow_add]
        _ ≤ e ^ 6 * N ^ 8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := k1Impl.trans (le_max_left _ _)


theorem valuationPosIffLt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {a b : F} (h : S.finsuppStrictBound a < S.finsuppStrictBound b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0 : S.finsuppStrictBound a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb0Impl : S.finsuppStrictBound b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply xLtY_17 ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (ltOfLtOfLeZeroLtIffLe_9 ha0 h.le) fun e => h.ne ?_
  exact xEqY_81 ha0 hb0Impl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) e

theorem algebraMapIdentity_175 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hz0Impl : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (distMvPolynomial : pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hNdImpl : ¬ CondSuccCondition D (S.w d) u) (h0 : S.finsuppStrictBound (u 0) ≠ maxCoordinateValuation S.finsuppStrictBound u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  have hNeInProof := hu.ne
  have hl : ∀ g, logLeNatAbs (S.w d g) = logLeNatAbs (S.finsuppStrictBound g) := S.size d
  have inlInr : ¬ CondSuccCondition D S.finsuppStrictBound u := by
    rintro ⟨_, h1, h3⟩
    exact hNdImpl ⟨distMvPolynomial, valuationPosIffLt D S d h1, valuationPosIffLt D S d h3⟩
  have hd0Impl : S.w d (u 0) ≠ maxCoordinateValuation (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
    have hlg : logLeNatAbs (S.finsuppStrictBound (u 0)) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [← hl, e]
      exact (supInProof_11 hl u).2
    refine xEqY_81 ((Valuation.ne_zero_iff _).2 (hNeInProof 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (hNeInProof k)
    · rw [hk', S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  rw [maxNonnegativeIdentity_9 D u (S.w d) (S.δ d) hNdImpl hd0Impl, maxNonnegativeIdentity_9 D u S.finsuppStrictBound S.δ0 inlInr h0]
  have hamb := powLeMax_17 K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize jjImpl D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at hamb ⊢
  generalize jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at hamb ⊢
  have hZImpl : maxNonnegative_5 D u S.finsuppStrictBound M' = maxNonnegative_5 D u S.finsuppStrictBound M := by
    by_cases hMulEqOne_2 : S.finsuppStrictBound M' = S.finsuppStrictBound M
    · exact maxNonnegativeIdentity_11 D u S.finsuppStrictBound hMulEqOne_2
    have hmax : S.finsuppStrictBound M' ≤ max (S.finsuppStrictBound (subringIdentity D (u 3 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) ∧
        S.finsuppStrictBound M ≤ max (S.finsuppStrictBound (subringIdentity D (u 3 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne hMulEqOne_2 with h | h
      · have e : S.finsuppStrictBound (M' - M) = S.finsuppStrictBound M := Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound h
        rw [e] at hamb
        exact ⟨h.le.trans hamb, hamb⟩
      · have e : S.finsuppStrictBound (M' - M) = S.finsuppStrictBound M' := Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound h
        rw [e] at hamb
        exact ⟨hamb, h.le.trans hamb⟩
    have hb : S.finsuppStrictBound (u 1) ≤ S.finsuppStrictBound (u 0 + u 1) ∨ S.finsuppStrictBound (u 3) ≤ S.finsuppStrictBound (u 0 + u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact inlInr ⟨hz0Impl, hc.1, hc.2⟩
    have hm : ∀ m, S.finsuppStrictBound m ≤ max (S.finsuppStrictBound (subringIdentity D (u 3 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) →
        mapMax_6 u S.finsuppStrictBound m ≤ smallerPairValuationRatio S.finsuppStrictBound u * maxWronskianRatio D S.finsuppStrictBound u ∨ mapMax_6 u S.finsuppStrictBound m ≤ pairedWronskianRatio D S.finsuppStrictBound u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((unfoldMapMulLe u S.finsuppStrictBound h).trans (subringIdentityLeMul D S.finsuppStrictBound u hNeInProof))
      · exact Or.inr ((unfoldMapMulLe u S.finsuppStrictBound h).trans (subringIdentityLeNonnegative D S.finsuppStrictBound u hNeInProof))
    rw [maxNonnegativeEqMax_4 D S.finsuppStrictBound u hu hz0Impl hb M' (hm _ hmax.1),
      maxNonnegativeEqMax_4 D S.finsuppStrictBound u hu hz0Impl hb M (hm _ hmax.2)]
  rw [← hZImpl]
  exact (maxNonnegative_8 D hl u M').2

theorem subringIdentityEqSub_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : subringIdentity D (a / b) = D a / a - D b / b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem powIdentity_914 {F : Type} [Field F] (w : Valuation F Γ) (a b x y : F) :
    w (a * b * (x - y) ^ 7) = w (b * a * (y - x) ^ 7) := by
  rw [show b * a * (y - x) ^ 7 = -(a * b * (x - y) ^ 7) by ring, Valuation.map_neg]

theorem powBoundInProof_1936 (m a b c x A : Γ) (hm : m ≠ 0) (hb : b ≤ m) (hc : c ≤ m)
    (h : m * x ≤ c * A) : a * b * x ^ 7 ≤ a * c * A ^ 7 := by
  have h7 : (m * x) ^ 7 ≤ (c * A) ^ 7 := pow_le_pow_left' h 7
  have hk : b * c ^ 6 ≤ m ^ 7 := by
    calc b * c ^ 6 ≤ m * m ^ 6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m ^ 7 := by rw [pow_succ' m 6]
  have hmainImpl : m ^ 7 * (a * b * x ^ 7) ≤ m ^ 7 * (a * c * A ^ 7) := by
    calc m ^ 7 * (a * b * x ^ 7) = a * b * (m * x) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ a * b * (c * A) ^ 7 := mul_le_mul' le_rfl h7
      _ = (b * c ^ 6) * (a * c * A ^ 7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m ^ 7 * (a * c * A ^ 7) := mul_le_mul' hk le_rfl
  have hPowEqPowLtPowLeft : m ^ 7 ≠ 0 := pow_ne_zero _ hm
  calc a * b * x ^ 7 = (m ^ 7)⁻¹ * (m ^ 7 * (a * b * x ^ 7)) := (inv_mul_cancel_left₀ hPowEqPowLtPowLeft _).symm
    _ ≤ (m ^ 7)⁻¹ * (m ^ 7 * (a * c * A ^ 7)) := mul_le_mul' le_rfl hmainImpl
    _ = a * c * A ^ 7 := inv_mul_cancel_left₀ hPowEqPowLtPowLeft _

theorem powLeMax_40 {F : Type} [Field F] (w : Valuation F Γ) (m P Q : Γ)
    (a b c e la lb lc le : F) (hm : w (a + b) = m) (hm0 : m ≠ 0) (ha : w a ≤ m) (hb : w b ≤ m)
    (hc : w c ≤ m) (he : w e ≤ m) (hs : c + e = -(a + b))
    (hl : a * la + b * lb + c * lc + e * le = 0)
    (hP : w (a * b * (la - lb) ^ 7) = P) (hQ : w (c * e * (lc - le) ^ 7) = Q) :
    w (a * c * (la - lc) ^ 7) ≤ max P Q := by
  have hidImpl : (a + b) * (la - lc) = -(b * (lb - la) + e * (le - lc)) := by
    linear_combination hl - lc * hs
  have hx : m * w (la - lc) ≤ max (w b * w (la - lb)) (w e * w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, hidImpl, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (powBoundInProof_1936 m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a * w c * w (la - lc) ^ 7 = w c * w a * w (la - lc) ^ 7 := by ac_rfl
      _ ≤ _ := powBoundInProof_1936 m (w c) (w a) (w e) _ _ hm0 ha he h

theorem leSupMemUnivLe_19 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem addStrictBound_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hz : Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) : w (u 0 + u 1) < maxCoordinateValuation w u := by
  have hle : w (u 0 + u 1) ≤ maxCoordinateValuation w u :=
    (Valuation.map_add _ _ _).trans (max_le (leSupMemUnivLe_19 w u 0) (leSupMemUnivLe_19 w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0 : maxCoordinateValuation w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl : u 0 * (D (u 0) / u 0) + u 1 * (D (u 1) / u 1) + u 2 * (D (u 2) / u 2) +
      u 3 * (D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have hAddEqValuation_3 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hLe_89 : u 3 + u 2 = -(u 0 + u 1) := by linear_combination h4
  have hAddEqAddComm_5 : w (u 1 + u 0) = maxCoordinateValuation w u := by rw [add_comm]; exact hm
  have hb := leSupMemUnivLe_19 w u
  have hpp : ∀ i j, Arithmetic.LevelSeven.pp D w u i j =
      w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / maxCoordinateValuation w u ^ 2 := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [subringIdentityEqSub_9 D (hu.ne i) (hu.ne j)]
  have key : ∀ i j, w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) ≤
      max (w (u 0 * u 1 * (D (u 0) / u 0 - D (u 1) / u 1) ^ 7))
        (w (u 2 * u 3 * (D (u 2) / u 2 - D (u 3) / u 3) ^ 7)) := by
    have hMapMax_4 := powLeMax_40 w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) hAddEqValuation_3 hl rfl rfl
    have hMapMax_5 := powLeMax_40 w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) hLe_89 (by linear_combination hl) rfl (powIdentity_914 w _ _ _ _)
    have hAddLeC := powLeMax_40 w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) hAddEqAddComm_5 hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (powIdentity_914 w _ _ _ _) rfl
    have hMapMax := powLeMax_40 w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) hAddEqAddComm_5 hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (powIdentity_914 w _ _ _ _) (powIdentity_914 w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (powIdentity_914 w _ _ _ _).le.trans (le_max_left _ _)
      | exact (powIdentity_914 w _ _ _ _).le.trans (le_max_right _ _)
      | exact hMapMax_4 | exact hMapMax_5 | exact hAddLeC | exact hMapMax
      | exact (powIdentity_914 w _ _ _ _).le.trans hMapMax_4
      | exact (powIdentity_914 w _ _ _ _).le.trans hMapMax_5
      | exact (powIdentity_914 w _ _ _ _).le.trans hAddLeC
      | exact (powIdentity_914 w _ _ _ _).le.trans hMapMax
  unfold Arithmetic.LevelSeven.maxWronskianRatio Arithmetic.LevelSeven.pairedWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  have hdivImpl : ∀ x y : Γ, x ≤ y → x / maxCoordinateValuation w u ^ 2 ≤ y / maxCoordinateValuation w u ^ 2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (hdivImpl _ _ h)
  · exact le_max_of_le_right (hdivImpl _ _ h)

theorem xLtY_4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem withZeroNeZeroIffExistsLt_12 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : primrecSucc x = 0) (hy0 : primrecSucc y = 0)
    (h : x < y) : logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)

theorem algebraMapIdentity_191 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hz0Impl : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (distMvPolynomial : pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hNdImpl : ¬ CondSuccCondition D (S.w d) u) (h0 : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u) (hd : S.w d (u 0) ≠ maxCoordinateValuation (S.w d) u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  exfalso
  apply hNdImpl
  have hNeInProof : ∀ (v : Valuation F Γ) {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have hb0Impl := addStrictBound_30 D S.finsuppStrictBound u hu hz0Impl
  have hbdImpl := addStrictBound_30 D (S.w d) u hu distMvPolynomial
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1 : S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := by
    have hlt : S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (-u 0) := by rw [Valuation.map_neg, h0]; exact hb0Impl
    have := Valuation.map_add_eq_of_lt_right S.finsuppStrictBound hlt
    rw [show u 0 + u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have hd0Impl : S.w d (u 0) < maxCoordinateValuation (S.w d) u := lt_of_le_of_ne (leSupMemUnivLe_19 _ u 0) hd
  have hd1Impl : S.w d (u 1) < maxCoordinateValuation (S.w d) u := by
    refine lt_of_le_of_ne (leSupMemUnivLe_19 _ u 1) fun lamInProof_83 => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (hd0Impl.trans_eq lamInProof_83.symm)
    exact absurd (this.trans lamInProof_83) (ne_of_lt hbdImpl)
  have h23 : S.w d (u 2 + u 3) < maxCoordinateValuation (S.w d) u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]; exact hbdImpl
  have h3 : S.w d (u 3) = maxCoordinateValuation (S.w d) u := by
    by_contra h3
    have h3Impl : S.w d (u 3) < maxCoordinateValuation (S.w d) u := lt_of_le_of_ne (leSupMemUnivLe_19 _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change maxCoordinateValuation (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt hd0Impl)
    · exact absurd hk (ne_of_gt hd1Impl)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (h3Impl.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt h3Impl)
  refine ⟨distMvPolynomial, ?_, h3 ▸ hbdImpl⟩
  apply xLtY_4 (hNeInProof _ (hu.off 0 1 (by decide))) (hNeInProof _ (hu.ne 1))
  rw [S.size, S.size]
  apply withZeroNeZeroIffExistsLt_12 (hNeInProof _ (hu.off 0 1 (by decide))) (hNeInProof _ (hu.ne 1)) (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)
  rw [h1]
  exact hb0Impl

theorem ofLexIdentity_12 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_9 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]

def toFunExp_3 : Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (logLeNatAbs γ)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, ofLexIdentity_12]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, ofLexIdentity_12, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]

theorem expIdentity_186 {a : Γ} (ha : a ≠ 0) : toFunExp_3 a = Real.exp (logLeNatAbs a) := by
  simp [toFunExp_3, ha]

theorem iffExpIdentityExpPos {a : Γ} : toFunExp_3 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [expIdentity_186 ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp

theorem valueNonneg_333 (a : Γ) : 0 ≤ toFunExp_3 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [expIdentity_186 ha]
    exact (Real.exp_pos _).le

theorem monotoneInProof_79 : Monotone toFunExp_3 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using valueNonneg_333 b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [expIdentity_186 ha, expIdentity_186 hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [ofLexIdentity_12, ofLexIdentity_12]
  apply Real.exp_le_exp.mpr
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1

theorem eqOrNeExpIdentityEq {a b : Γ} (h : logLeNatAbs a = logLeNatAbs b) (hz : a = 0 ↔ b = 0) :
    toFunExp_3 a = toFunExp_3 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [expIdentity_186 ha, expIdentity_186 (fun hb => ha (hz.mpr hb)), h]

theorem eqOrNeExpIdentityEq_2 {a b : Γ} (h : toFunExp_3 a = toFunExp_3 b) : logLeNatAbs a = logLeNatAbs b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 0 := iffExpIdentityExpPos.mp (by rw [← h]; simp)
    rw [hb]
  have hb : b ≠ 0 := fun hb => ha (iffExpIdentityExpPos.mp (by rw [h, hb]; simp))
  rw [expIdentity_186 ha, expIdentity_186 hb] at h
  exact Real.exp_injective h

theorem aEqB_115 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0)
    (h : toFunExp_3 a = toFunExp_3 b) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (iffExpIdentityExpPos.mp (by rw [← h]; simp)).symm
  have hb0Impl : b ≠ 0 := fun hb => ha0 (iffExpIdentityExpPos.mp (by rw [h, hb]; simp))
  have hl := eqOrNeExpIdentityEq_2 h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb0Impl
  rw [ofLexIdentity_12, ofLexIdentity_12] at hl
  rw [primrecSuccEqOfLex_9] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem maxIdentity_250 (a b : Γ) :
    toFunExp_3 (max a b) = max (toFunExp_3 a) (toFunExp_3 b) :=
  monotoneInProof_79.map_max

theorem minIdentity_12 (a b : Γ) :
    toFunExp_3 (min a b) = min (toFunExp_3 a) (toFunExp_3 b) :=
  monotoneInProof_79.map_min

theorem univEqMax_8 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩

def mapMax_4 {F : Type} [Field F] (w : Valuation F Γ) (x : F) : ℝ := toFunExp_3 (w x)

theorem mapMaxIdentity_4 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    mapMax_4 w (x * y) = mapMax_4 w x * mapMax_4 w y := by
  simp [mapMax_4]

theorem mapDivEq_4 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    mapMax_4 w (x / y) = mapMax_4 w x / mapMax_4 w y := by
  simp [mapMax_4, map_div₀]

theorem mapInvEq {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    mapMax_4 w x⁻¹ = (mapMax_4 w x)⁻¹ := by
  simp [mapMax_4, map_inv₀]

theorem mapMaxIdentity_8 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (n : ℕ) :
    mapMax_4 w (x ^ n) = mapMax_4 w x ^ n := by
  simp [mapMax_4]

theorem mapMaxIdentity_9 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    mapMax_4 w (-x) = mapMax_4 w x := by
  simp [mapMax_4]

theorem mapMaxEqOne {F : Type} [Field F] (w : Valuation F Γ) : mapMax_4 w 1 = 1 := by
  simp [mapMax_4]

theorem valueNonneg_423 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    0 ≤ mapMax_4 w x := valueNonneg_333 _

theorem valuePos_260 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    0 < mapMax_4 w x := by
  refine lt_of_le_of_ne (valueNonneg_423 w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (iffExpIdentityExpPos.mp h.symm)

theorem monotoneLe_5 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {c : Γ} (h : w x ≤ c) :
    mapMax_4 w x ≤ toFunExp_3 c := monotoneInProof_79 h

theorem addLeMax_30 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    mapMax_4 w (x + y) ≤ max (mapMax_4 w x) (mapMax_4 w y) := by
  unfold mapMax_4
  rw [← maxIdentity_250]
  exact monotoneInProof_79 (w.map_add x y)

theorem subLeMax_25 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    mapMax_4 w (x - y) ≤ max (mapMax_4 w x) (mapMax_4 w y) := by
  rw [sub_eq_add_neg, ← mapMaxIdentity_9 w y]
  exact addLeMax_30 w x (-y)

theorem maxBound_209 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    mapMax_4 w x ≤ max (mapMax_4 w (x - y)) (mapMax_4 w y) := by
  have := addLeMax_30 w (x - y) y
  rwa [sub_add_cancel] at this

theorem addLeMax_33 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) :
    mapMax_4 w (δ (g + h) - δ g - δ h) ≤
      mapMax_4 w 2 * max (mapMax_4 w g) (mapMax_4 w h) := by
  have := monotoneInProof_79 (hδ.add g h)
  simpa [mapMax_4, maxIdentity_250] using this

theorem mulBoundInProof_495 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) :
    mapMax_4 w (δ (g * h) - g * δ h - h * δ g) ≤
      mapMax_4 w 2 * (mapMax_4 w g * mapMax_4 w h) := by
  have := monotoneInProof_79 (hδ.mul g h)
  simpa [mapMax_4] using this

theorem valueEqZero_1159 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)

theorem mulBoundOneMulLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : mapMax_4 w (δ 1) ≤ mapMax_4 w 2 := by
  have := mulBoundInProof_495 hδ 1 1
  simp only [mapMaxEqOne, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, mapMaxIdentity_9] at this

theorem addNegCancelMaxSelfLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : mapMax_4 w (δ (-1)) ≤ mapMax_4 w 2 := by
  have h1 := addLeMax_33 hδ 1 (-1)
  rw [add_neg_cancel, valueEqZero_1159 hδ, mapMaxIdentity_9, mapMaxEqOne, max_self, mul_one] at h1
  have h2 := maxBound_209 w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, mapMaxIdentity_9, mapMaxIdentity_9] at h2
  exact h2.trans (max_le (mulBoundOneMulLe hδ) h1)

theorem cBound_32 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) {x : F} {c : ℝ}
    (h : mapMax_4 w x ≤ mapMax_4 w 2 * c) : mapMax_4 w (x / 2) ≤ c := by
  rw [mapDivEq_4, div_le_iff₀ (valuePos_260 w h2)]
  linarith

theorem mulLeSubringIdentity_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g h h' : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    mapMax_4 w (jjImpl D δ g (h * h') - jjImpl D δ g h - jjImpl D δ g h') ≤ mapMax_4 w (subringIdentity D g) := by
  have e : jjImpl D δ g (h * h') - jjImpl D δ g h - jjImpl D δ g h' =
      (-(δ (h * h') - h * δ h' - h' * δ h) * (D g / g) / (h * h')) / 2 := by
    unfold jjImpl symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply cBound_32 w h2
  rw [mapDivEq_4, mapMaxIdentity_4, mapMaxIdentity_9, mapMaxIdentity_4,
    div_le_iff₀ (mul_pos (valuePos_260 w hh) (valuePos_260 w hh'))]
  have := mulBoundInProof_495 hδ h h'
  have hn := valueNonneg_423 w (subringIdentity D g)
  unfold subringIdentity at hn ⊢
  nlinarith [valueNonneg_423 w (D g / g)]

theorem subringIdentityBound_34 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    mapMax_4 w (jjImpl D δ g (-1)) ≤ mapMax_4 w (subringIdentity D g) := by
  have e : jjImpl D δ g (-1) = δ (-1) * (D g / g) / 2 := by
    unfold jjImpl symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply cBound_32 w h2
  rw [mapMaxIdentity_4]
  unfold subringIdentity
  exact mul_le_mul_of_nonneg_right (addNegCancelMaxSelfLe hδ) (valueNonneg_423 _ _)

theorem subLeSubringIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    mapMax_4 w (jjImpl D δ g (-h) - jjImpl D δ g h) ≤ mapMax_4 w (subringIdentity D g) := by
  have h1 := mulLeSubringIdentity_15 D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := addLeMax_30 w (jjImpl D δ g (-h) - jjImpl D δ g (-1) - jjImpl D δ g h) (jjImpl D δ g (-1))
  rw [show jjImpl D δ g (-h) - jjImpl D δ g (-1) - jjImpl D δ g h + jjImpl D δ g (-1) =
    jjImpl D δ g (-h) - jjImpl D δ g h by ring] at h3
  exact h3.trans (max_le h1 (subringIdentityBound_34 D hδ h2 hg))

theorem valueEqZero_1044 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp

theorem addLeSubringIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    mapMax_4 w (jjImpl D δ g⁻¹ h + jjImpl D δ g h) ≤ mapMax_4 w (subringIdentity D h) := by
  have e : jjImpl D δ g⁻¹ h + jjImpl D δ g h =
      (δ 1 - (δ (g * g⁻¹) - g * δ g⁻¹ - g⁻¹ * δ g)) * (D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold jjImpl symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply cBound_32 w h2
  rw [mapMaxIdentity_4]
  unfold subringIdentity
  apply mul_le_mul_of_nonneg_right _ (valueNonneg_423 _ _)
  have hm := mulBoundInProof_495 hδ g g⁻¹
  have hgg : mapMax_4 w g * mapMax_4 w g⁻¹ = 1 := by
    rw [← mapMaxIdentity_4, mul_inv_cancel₀ hg, mapMaxEqOne]
  rw [hgg, mul_one] at hm
  exact (subLeMax_25 w _ _).trans (max_le (mulBoundOneMulLe hδ) hm)

theorem addLeMax_24 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh1Impl : 1 + h ≠ 0) :
    mapMax_4 w ((1 + h) * jjImpl D δ g (1 + h) - h * jjImpl D δ g h) ≤
      max 1 (mapMax_4 w h) * mapMax_4 w (subringIdentity D g) := by
  have e : (1 + h) * jjImpl D δ g (1 + h) - h * jjImpl D δ g h =
      -((δ (1 + h) - δ 1 - δ h) + δ 1) * (D g / g) / 2 := by
    unfold jjImpl symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply cBound_32 w h2
  rw [mapMaxIdentity_4, mapMaxIdentity_9]
  unfold subringIdentity
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (valueNonneg_423 _ _)
  have ha := addLeMax_33 hδ 1 h
  rw [mapMaxEqOne] at ha
  have h1 := mulBoundOneMulLe hδ
  have h2p := valueNonneg_423 w 2
  refine (addLeMax_30 w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (mapMax_4 w h)]

theorem subringIdentityIdentity_208 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : F) :
    mapMax_4 w (subringIdentity D x) = mapMax_4 w (D x) / mapMax_4 w x := by
  unfold subringIdentity
  rw [mapDivEq_4]

theorem subringIdentityIdentity_71 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_187 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    mapMax_4 w (subringIdentity D x⁻¹) = mapMax_4 w (subringIdentity D x) := by
  have e : subringIdentity D x⁻¹ = -subringIdentity D x := by
    unfold subringIdentity
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, mapMaxIdentity_9]

theorem subringIdentityLeMax_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    mapMax_4 w (subringIdentity D (x * y)) ≤ max (mapMax_4 w (subringIdentity D x)) (mapMax_4 w (subringIdentity D y)) := by
  have e : subringIdentity D (x * y) = subringIdentity D x + subringIdentity D y := by
    unfold subringIdentity
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact addLeMax_30 w _ _

theorem subringIdentityIdentity_90 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {c : F} (h : mapMax_4 w (1 + c) = mapMax_4 w c) :
    mapMax_4 w (subringIdentity D (1 + c)) = mapMax_4 w (subringIdentity D c) := by
  rw [subringIdentityIdentity_208, subringIdentityIdentity_208, h, map_add, D.map_one_eq_zero, zero_add]

theorem addLeMax_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {U h : F}
    (hU : U ≠ 0) (hh : h ≠ 0) (hk : 1 + h ≠ 0)
    (coefficientNormInProof : mapMax_4 w (jjImpl D δ' U (-(1 + h)) - jjImpl D δ U (-(1 + h))) ≤
      max (mapMax_4 w (subringIdentity D U)) (mapMax_4 w (subringIdentity D (-(1 + h)))))
    (hrh : mapMax_4 w h = 1) (hrk : mapMax_4 w (1 + h) = 1) :
    mapMax_4 w (-(1 + h) * jjImpl D δ' U (-(1 + h)) + h * jjImpl D δ U h) ≤
      max (mapMax_4 w (subringIdentity D U)) (mapMax_4 w (subringIdentity D h)) := by
  have hSubringIdentityIdentity_3 : mapMax_4 w (subringIdentity D (-(1 + h))) = mapMax_4 w (subringIdentity D h) := by
    rw [subringIdentityIdentity_71, subringIdentityIdentity_90 D w (hrk.trans hrh.symm)]
  rw [hSubringIdentityIdentity_3] at coefficientNormInProof
  have e : -(1 + h) * jjImpl D δ' U (-(1 + h)) + h * jjImpl D δ U h =
      -(1 + h) * (jjImpl D δ' U (-(1 + h)) - jjImpl D δ U (-(1 + h))) +
      (-(1 + h) * (jjImpl D δ U (-(1 + h)) - jjImpl D δ U (1 + h))) +
      -((1 + h) * jjImpl D δ U (1 + h) - h * jjImpl D δ U h) := by ring
  rw [e]
  have t2 := subLeSubringIdentity_7 D hδ h2 hU hk
  have t3Impl := addLeMax_24 D hδ h2 hU hh hk
  rw [hrh, max_self, one_mul] at t3Impl
  refine (addLeMax_30 w _ _).trans (max_le ((addLeMax_30 w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [mapMaxIdentity_4, mapMaxIdentity_9, hrk, one_mul]
    exact coefficientNormInProof
  · rw [mapMaxIdentity_4, mapMaxIdentity_9, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [mapMaxIdentity_9]
    exact t3Impl.trans (le_max_left _ _)

theorem addLeMax_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {U b : F}
    (hU : U ≠ 0) (hb : b ≠ 0) (hA : 1 + -(b * U⁻¹) ≠ 0)
    (coefficientNormInProof : mapMax_4 w (jjImpl D δ' U b - jjImpl D δ U b) ≤
      max (mapMax_4 w (subringIdentity D U)) (mapMax_4 w (subringIdentity D b)))
    (depGt_2 : mapMax_4 w b = mapMax_4 w U) (hABound_2 : mapMax_4 w (1 + -(b * U⁻¹)) ≤ 1) :
    mapMax_4 w (b * jjImpl D δ' U b - U * (1 + -(b * U⁻¹)) * jjImpl D δ U⁻¹ (-(1 + -(b * U⁻¹)))) ≤
      mapMax_4 w U * max (mapMax_4 w (subringIdentity D U)) (mapMax_4 w (subringIdentity D b)) := by
  set V := U⁻¹ with hV
  set m := -(b * V) with hm
  set A := 1 + m with hAEqAdd
  have hV0 : V ≠ 0 := inv_ne_zero hU
  have hbV : b * V ≠ 0 := mul_ne_zero hb hV0
  have hm0 : m ≠ 0 := neg_ne_zero.mpr hbV
  have hrUImpl := valuePos_260 w hU
  have hrm : mapMax_4 w m = 1 := by
    rw [hm, mapMaxIdentity_9, mapMaxIdentity_4, hV, mapInvEq, depGt_2]
    field_simp
  have hSubringIdentityIdentity_9 : mapMax_4 w (subringIdentity D V) = mapMax_4 w (subringIdentity D U) := subringIdentityIdentity_187 D w hU
  have e : b * jjImpl D δ' U b - U * A * jjImpl D δ V (-A) =
      b * (jjImpl D δ' U b - jjImpl D δ U b) + b * (jjImpl D δ V b + jjImpl D δ U b) +
      b * ((jjImpl D δ V (-(b * V)) - jjImpl D δ V (b * V)) +
        (jjImpl D δ V (b * V) - jjImpl D δ V b - jjImpl D δ V V) + jjImpl D δ V V) -
      U * (A * jjImpl D δ V A - m * jjImpl D δ V m) + U * A * (-(jjImpl D δ V (-A) - jjImpl D δ V A)) := by
    have measurableSetInProof_34 : U * m = -b := by rw [hm, hV]; field_simp
    rw [hAEqAdd, ← hm]
    linear_combination (-(jjImpl D δ V m)) * measurableSetInProof_34
  rw [e]
  have univPiFinset := addLeSubringIdentity_4 D hδ h2 hU hb
  have hMemRestrictTotalDegree_2 := subLeSubringIdentity_7 D hδ h2 hV0 hbV
  have hMemRestrictTotalDegree := mulLeSubringIdentity_15 D hδ h2 hV0 hb hV0
  have powBoundInProof_10 := addLeMax_24 D hδ h2 hV0 hm0 hA
  have submoduleIffSubalgebra := subLeSubringIdentity_7 D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at powBoundInProof_10
  rw [valueEqZero_1044] at hMemRestrictTotalDegree ⊢
  rw [hSubringIdentityIdentity_9] at hMemRestrictTotalDegree_2 hMemRestrictTotalDegree powBoundInProof_10 submoduleIffSubalgebra
  set M := max (mapMax_4 w (subringIdentity D U)) (mapMax_4 w (subringIdentity D b))
  have hM1 : mapMax_4 w (subringIdentity D U) ≤ M := le_max_left _ _
  have hM2 : mapMax_4 w (subringIdentity D b) ≤ M := le_max_right _ _
  have hMaxEqMaxLe : 0 ≤ M := (valueNonneg_423 _ _).trans hM1
  have cardGt : mapMax_4 w ((jjImpl D δ V (-(b * V)) - jjImpl D δ V (b * V)) +
      (jjImpl D δ V (b * V) - jjImpl D δ V b - 0) + 0) ≤ M := by
    rw [add_zero]
    refine (addLeMax_30 w _ _).trans (max_le (hMemRestrictTotalDegree_2.trans hM1) ?_)
    rw [sub_zero]
    simpa using hMemRestrictTotalDegree.trans hM1
  refine (addLeMax_30 w _ _).trans (max_le ((subLeMax_25 w _ _).trans (max_le
    ((addLeMax_30 w _ _).trans (max_le ((addLeMax_30 w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [mapMaxIdentity_4, depGt_2]
    exact mul_le_mul_of_nonneg_left coefficientNormInProof hrUImpl.le
  · rw [mapMaxIdentity_4, depGt_2]
    exact mul_le_mul_of_nonneg_left (univPiFinset.trans hM2) hrUImpl.le
  · rw [mapMaxIdentity_4, depGt_2]
    exact mul_le_mul_of_nonneg_left cardGt hrUImpl.le
  · rw [mapMaxIdentity_4]
    exact mul_le_mul_of_nonneg_left (powBoundInProof_10.trans hM1) hrUImpl.le
  · rw [mapMaxIdentity_4, mapMaxIdentity_4, mapMaxIdentity_9]
    calc mapMax_4 w U * mapMax_4 w A * mapMax_4 w (jjImpl D δ V (-A) - jjImpl D δ V A)
        ≤ mapMax_4 w U * 1 * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hABound_2 hrUImpl.le) (submoduleIffSubalgebra.trans hM1)
            (valueNonneg_423 _ _) (by positivity)
      _ = mapMax_4 w U * M := by ring

theorem maxBound_140 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    mapMax_4 w x ≤ max (mapMax_4 w (x + y)) (mapMax_4 w y) := by
  have := subLeMax_25 w (x + y) y
  rwa [add_sub_cancel_right] at this

theorem maxIdentity_196 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    toFunExp_3 (maxCoordinateValuation w v) = max (max (max (mapMax_4 w (v 0)) (mapMax_4 w (v 1)))
      (mapMax_4 w (v 2))) (mapMax_4 w (v 3)) := by
  unfold maxCoordinateValuation
  rw [univEqMax_8]
  simp only [maxIdentity_250, mapMax_4]

theorem supIdentity_30 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (h : ∀ i, toFunExp_3 (f i) = toFunExp_3 (g i)) :
    toFunExp_3 (s.sup f) = toFunExp_3 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, hgjImpl⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact monotoneInProof_79 (Finset.le_sup hi)
  · rw [hgjImpl, ← h j]
    exact monotoneInProof_79 (Finset.le_sup hj)

theorem arithmeticEqSubringIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    toFunExp_3 (Arithmetic.LevelSeven.pp D w u i j) =
      mapMax_4 w (u i * u j * subringIdentity D (u i / u j) ^ 7) / toFunExp_3 (maxCoordinateValuation w u) ^ 2 := by
  unfold Arithmetic.LevelSeven.pp
  rw [map_div₀, map_pow]
  rfl

theorem minIdentity_22 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    toFunExp_3 (smallerPairValuationRatio w u) = min (max (mapMax_4 w (u 0)) (mapMax_4 w (u 1)))
      (max (mapMax_4 w (u 2)) (mapMax_4 w (u 3))) / toFunExp_3 (maxCoordinateValuation w u) := by
  unfold smallerPairValuationRatio
  rw [map_div₀, minIdentity_12, maxIdentity_250, maxIdentity_250]
  rfl

def maxInProof_101 (e n b N s j : ℝ) : ℝ :=
  max (max ((e * n) ^ 7) (((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7))
    (max ((s * e) ^ 6 * j ^ 8) (j ^ 14))

theorem arithmeticEqMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    toFunExp_3 (Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) = maxInProof_101 (toFunExp_3 (Arithmetic.LevelSeven.maxWronskianRatio D w u))
      (toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D w u)) (mapMax_4 w (u 0 + u 1))
      (toFunExp_3 (maxCoordinateValuation w u)) (toFunExp_3 (smallerPairValuationRatio w u))
      (toFunExp_3 (Arithmetic.LevelSeven.maxNonnegative D w δ u)) := by
  unfold Arithmetic.LevelSeven.maxNonnegative_2 maxInProof_101
  simp only [maxIdentity_250, map_mul, map_pow, map_div₀]
  rfl

theorem maxIdentity_157 {e n b N s j j' : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (hNeInProof : n ≤ e) (hs : 0 < s)
    (hb : b / N = s) (hj : 0 ≤ j) (hj' : 0 ≤ j')
    (h1 : j ≤ max j' (max (s * e) n)) (h2 : j' ≤ max j (max (s * e) n)) :
    maxInProof_101 e n b N s j = maxInProof_101 e n b N s j' := by
  have ht1Impl : ((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7 = (s * e) ^ 14 := by
    rw [hb]
    field_simp
  have constantZeroNumberField : 0 ≤ s * e := mul_nonneg hs.le he
  have key : ∀ x, 0 ≤ x → x ≤ max (s * e) n →
      max ((s * e) ^ 6 * x ^ 8) (x ^ 14) ≤ max ((e * n) ^ 7) ((s * e) ^ 14) := by
    intro x hx hxm
    rcases le_total (s * e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have depCondition_6 : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hNeInProof 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ n ^ 6 * n ^ 8 :=
              mul_le_mul (pow_le_pow_left₀ constantZeroNumberField hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n ^ 14 := by ring
          _ ≤ _ := depCondition_6
      · exact (pow_le_pow_left₀ hx hxm 14).trans depCondition_6
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg constantZeroNumberField 6)
          _ = (s * e) ^ 14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold maxInProof_101
  rw [ht1Impl]
  by_cases hjm : j ≤ max (s * e) n
  · by_cases hMaxBound_5 : j' ≤ max (s * e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' hMaxBound_5)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) hMaxBound_5
  · have hj1 : j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have hMaxBound_5 : ¬ j' ≤ max (s * e) n := fun h => hjm (hj1.trans h)
    have hj2 : j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h hMaxBound_5
    rw [le_antisymm hj1 hj2]

theorem powLeMax_72 {P N x z E M : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h1 : x ≤ max z E) (h2 : z ≤ max x E) (hM : P * E ^ 7 * N ^ 3 ≤ M) :
    P * x ^ 7 * N ^ 3 ≤ max (P * z ^ 7 * N ^ 3) M ∧
      P * z ^ 7 * N ^ 3 ≤ max (P * x ^ 7 * N ^ 3) M := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P * a ^ 7 * N ^ 3 ≤ P * b ^ 7 * N ^ 3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)

theorem primrecSuccEqZero_102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) : primrecSucc (maxCoordinateValuation S.finsuppStrictBound u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (u i))
  unfold maxCoordinateValuation
  rw [hk]
  exact S.hPrimrecSuccEqZero _

theorem prodIdentity_134 {F : Type} [Field F] (u : Fin 4 → F) :
    (∏ i, existsFrameFlat u i) = ∏ i, u i := by
  simp [existsFrameFlat, Fin.prod_univ_four]
  ring

theorem maxIdentityMatrixEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    toFunExp_3 (maxCoordinateValuation w (existsFrameFlat u)) = toFunExp_3 (maxCoordinateValuation w u) := by
  rw [maxIdentity_196, maxIdentity_196]
  simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

theorem mulIdentity_1262 (a N M : ℝ) (ha : a ≠ 0) : a / N * M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp

theorem algebraMapIdentity_186 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hz0Impl : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (distMvPolynomial : pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u) (hNdImpl : CondSuccCondition D (S.w d) u) (inlInr : ¬ CondSuccCondition D S.finsuppStrictBound u) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) u) = logLeNatAbs (maxNonnegative_2 D S.finsuppStrictBound S.δ0 u) := by
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have heightLeFinrank : ∀ g, mapMax_4 (S.w d) g = mapMax_4 S.finsuppStrictBound g := fun g =>
    eqOrNeExpIdentityEq (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA : toFunExp_3 (maxCoordinateValuation (S.w d) u) = toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := by
    rw [maxIdentity_196, maxIdentity_196]
    simp only [heightLeFinrank]
  have hpp : ∀ i j, toFunExp_3 (Arithmetic.LevelSeven.pp D (S.w d) u i j) =
      toFunExp_3 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j) := by
    intro i j
    rw [arithmeticEqSubringIdentity_4, arithmeticEqSubringIdentity_4, heightLeFinrank, hnA]
  have hep : toFunExp_3 (Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u) =
      toFunExp_3 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :=
    supIdentity_30 _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn : toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) u) =
      toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [maxIdentity_250, maxIdentity_250, hpp, hpp]
  have hscImpl : toFunExp_3 (smallerPairValuationRatio (S.w d) u) = toFunExp_3 (smallerPairValuationRatio S.finsuppStrictBound u) := by
    rw [minIdentity_22, minIdentity_22]
    simp only [heightLeFinrank, hnA]
  have hMaxNonnegativeIdentity : toFunExp_3 (Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) u) =
      mapMax_4 S.finsuppStrictBound ((∏ i, u i) * Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u ^ 7) *
        toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    simp only [hNdImpl, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (heightLeFinrank _)
  apply eqOrNeExpIdentityEq_2
  rw [arithmeticEqMax_2, arithmeticEqMax_2, hep, hnn, heightLeFinrank, hnA, hscImpl, hMaxNonnegativeIdentity]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hNeInProof := hu.ne
  have h01Impl : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hPermIdentity : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact hNdImpl.2.1),
      Valuation.map_neg]
  have epsInProof_12 : S.w d (u 2) = S.w d (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hNdImpl.2.2), Valuation.map_neg]
  have hGcdDvdRightIdentity_2 : mapMax_4 S.finsuppStrictBound (u 0) = mapMax_4 S.finsuppStrictBound (u 1) := by
    rw [← heightLeFinrank (u 0), ← heightLeFinrank (u 1)]
    unfold mapMax_4
    rw [hPermIdentity]
  have hLogIdentity_139 : mapMax_4 S.finsuppStrictBound (u 2) = mapMax_4 S.finsuppStrictBound (u 3) := by
    rw [← heightLeFinrank (u 2), ← heightLeFinrank (u 3)]
    unfold mapMax_4
    rw [epsInProof_12]
  have hb1 : mapMax_4 S.finsuppStrictBound (u 0 + u 1) ≤ mapMax_4 S.finsuppStrictBound (u 1) := by
    rw [← heightLeFinrank (u 0 + u 1), ← heightLeFinrank (u 1)]
    exact monotoneInProof_79 hNdImpl.2.1.le
  have coeffInProof_53 : mapMax_4 S.finsuppStrictBound (u 0 + u 1) ≤ mapMax_4 S.finsuppStrictBound (u 3) := by
    rw [← heightLeFinrank (u 0 + u 1), ← heightLeFinrank (u 3)]
    exact monotoneInProof_79 hNdImpl.2.2.le
  have dirInProof_16 : mapMax_4 S.finsuppStrictBound (u 1) ≤ mapMax_4 S.finsuppStrictBound (u 0 + u 1) ∨
      mapMax_4 S.finsuppStrictBound (u 3) ≤ mapMax_4 S.finsuppStrictBound (u 0 + u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply inlInr
    refine ⟨hz0Impl, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (monotoneInProof_79 h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (monotoneInProof_79 h) (not_le.mpr hc.2)
  have hN := maxIdentity_196 S.finsuppStrictBound u
  have hs := minIdentity_22 S.finsuppStrictBound u
  have hne' : toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) ≤ toFunExp_3 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :=
    monotoneInProof_79 hz0Impl.le
  have hPowBound_90 : toFunExp_3 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 1 3) ≤
      toFunExp_3 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :=
    monotoneInProof_79 (Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have hPowBound_93 : toFunExp_3 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 2 3) ≤
      toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) :=
    monotoneInProof_79 (le_max_right _ _)
  have hPowBound_94 : toFunExp_3 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 0 1) ≤
      toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u) :=
    monotoneInProof_79 (le_max_left _ _)
  have hP : mapMax_4 S.finsuppStrictBound (∏ i, u i) = mapMax_4 S.finsuppStrictBound (u 0) * mapMax_4 S.finsuppStrictBound (u 1) *
      mapMax_4 S.finsuppStrictBound (u 2) * mapMax_4 S.finsuppStrictBound (u 3) := by
    rw [Fin.prod_univ_four, mapMaxIdentity_4, mapMaxIdentity_4, mapMaxIdentity_4]
  have hpos : ∀ i, 0 < mapMax_4 S.finsuppStrictBound (u i) := fun i => valuePos_260 _ (hNeInProof i)
  have hβ := valuePos_260 S.finsuppStrictBound h01Impl
  rw [mapMaxIdentity_4, mapMaxIdentity_8]
  have hu0 := hNeInProof 0
  have hu1 := hNeInProof 1
  have hu2 := hNeInProof 2
  have hu3 := hNeInProof 3
  have hNpos : 0 < toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have hFractionalIdealDistinct : toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ≠ 0 := hNpos.ne'
  have hRpowPosOfPosIdentity_2 : 0 < toFunExp_3 (smallerPairValuationRatio S.finsuppStrictBound u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) hNpos
  have he0 := valueNonneg_333 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u)
  have hn0Impl := valueNonneg_333 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u)
  have hP0 := valueNonneg_423 S.finsuppStrictBound (∏ i, u i)
  have hArithmeticEqSubringIdentity : toFunExp_3 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 1 3) = mapMax_4 S.finsuppStrictBound (u 1) *
      mapMax_4 S.finsuppStrictBound (u 3) * mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 /
        toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 2 := by
    rw [arithmeticEqSubringIdentity_4, mapMaxIdentity_4, mapMaxIdentity_4, mapMaxIdentity_8]
  have hEquivIdentity_12 : toFunExp_3 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 2 3) = mapMax_4 S.finsuppStrictBound (u 2) *
      mapMax_4 S.finsuppStrictBound (u 3) * mapMax_4 S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) ^ 7 /
        toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 2 := by
    rw [arithmeticEqSubringIdentity_4, mapMaxIdentity_4, mapMaxIdentity_4, mapMaxIdentity_8]
  have hEquivIdentity_10 : toFunExp_3 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound u 0 1) = mapMax_4 S.finsuppStrictBound (u 0) *
      mapMax_4 S.finsuppStrictBound (u 1) * mapMax_4 S.finsuppStrictBound (subringIdentity D (u 0 / u 1)) ^ 7 /
        toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 2 := by
    rw [arithmeticEqSubringIdentity_4, mapMaxIdentity_4, mapMaxIdentity_4, mapMaxIdentity_8]
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u
  ·
    have hMaxNonnegativeNeNeZeroPow : toFunExp_3 (Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 u) = mapMax_4 S.finsuppStrictBound (∏ i, u i) *
        mapMax_4 S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 /
          toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 4 := by
      unfold Arithmetic.LevelSeven.maxNonnegative Arithmetic.LevelSeven.matrixIdentityEqToP
      simp only [inlInr, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change mapMax_4 S.finsuppStrictBound _ / _ = _
      rw [mapMaxIdentity_4, mapMaxIdentity_8]
    rw [hMaxNonnegativeNeNeZeroPow]
    have hMapMaxIdentity_2 : mapMax_4 S.finsuppStrictBound (u 0) = toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := congrArg toFunExp_3 hc
    have hMapMaxIdentity : mapMax_4 S.finsuppStrictBound (u 1) = toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := hGcdDvdRightIdentity_2 ▸ hMapMaxIdentity_2
    have hMapMaxEqBy : mapMax_4 S.finsuppStrictBound (u 3) ≤ toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [hN]
      exact le_max_right _ _
    have hCBound_5 : mapMax_4 S.finsuppStrictBound (u 0 + u 1) = mapMax_4 S.finsuppStrictBound (u 3) := by
      refine le_antisymm coeffInProof_53 ?_
      rcases dirInProof_16 with h' | h'
      · linarith
      · exact h'
    have hh : u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have evalIdentity : (u 0 + u 1) / u 3 = -(1 + u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk : 1 + u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero h01Impl hu3
      rw [evalIdentity, h0, neg_zero]
    have hrh : mapMax_4 S.finsuppStrictBound (u 2 / u 3) = 1 := by
      rw [mapDivEq_4, hLogIdentity_139]
      exact div_self (hpos 3).ne'
    have hrk : mapMax_4 S.finsuppStrictBound (1 + u 2 / u 3) = 1 := by
      have e : 1 + u 2 / u 3 = -((u 0 + u 1) / u 3) := by rw [evalIdentity, neg_neg]
      rw [e, mapMaxIdentity_9, mapDivEq_4, hCBound_5]
      exact div_self (hpos 3).ne'
    have coefficientNormInProof : mapMax_4 S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) -
        jjImpl D S.δ0 (u 1 / u 3) (-(1 + u 2 / u 3))) ≤ max (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3)))
          (mapMax_4 S.finsuppStrictBound (subringIdentity D (-(1 + u 2 / u 3)))) := by
      have := monotoneInProof_79 (powLeMax_17 K F D S d (u 1 / u 3) (-(1 + u 2 / u 3)))
      rwa [maxIdentity_250] at this
    have colIdentity := addLeMax_43 D S.subgroupEquivIdentity h2 hU hh hk coefficientNormInProof hrh hrk
    have eXImpl : Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u =
        -(1 + u 2 / u 3) * jjImpl D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) / u 1 := by
      unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
      rw [← evalIdentity]
      field_simp
    have hXZ : Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u + u 2 / u 3 * jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1 + u 2 / u 3) * jjImpl D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) +
          u 2 / u 3 * jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [eXImpl]
      ring
    set X := Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u
    set Z := u 2 / u 3 * jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) /
      toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u)
    have hMapMaxEqBy_3 : mapMax_4 S.finsuppStrictBound (X + Z) ≤ E := by
      rw [hXZ, mapDivEq_4, hMapMaxIdentity]
      exact div_le_div_of_nonneg_right colIdentity hNpos.le
    have hx : mapMax_4 S.finsuppStrictBound X ≤ max (mapMax_4 S.finsuppStrictBound Z) E := by
      refine (maxBound_140 S.finsuppStrictBound X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl hMapMaxEqBy_3
    have hz : mapMax_4 S.finsuppStrictBound Z ≤ max (mapMax_4 S.finsuppStrictBound X) E := by
      refine (maxBound_140 S.finsuppStrictBound Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl hMapMaxEqBy_3
    have rZ : mapMax_4 S.finsuppStrictBound Z = mapMax_4 S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := by
      simp only [Z]
      rw [mapDivEq_4, mapMaxIdentity_4, hrh, one_mul, hMapMaxIdentity]
    have hB : mapMax_4 S.finsuppStrictBound (∏ i, u i) *
        mapMax_4 S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 / toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 4 =
        mapMax_4 S.finsuppStrictBound (∏ i, u i) * mapMax_4 S.finsuppStrictBound Z ^ 7 *
          toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 3 := by
      rw [rZ]
      field_simp
    have hE0 : 0 ≤ E := div_nonneg ((valueNonneg_423 _ _).trans (le_max_left _ _)) hNpos.le
    have hMb : mapMax_4 S.finsuppStrictBound (∏ i, u i) * E ^ 7 * toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 3 ≤
        max (toFunExp_3 (smallerPairValuationRatio S.finsuppStrictBound u) * toFunExp_3 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u))
          (toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u)) := by
      simp only [E]
      rcases le_total (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) hPowBound_93)
        rw [hEquivIdentity_12, hP, hMapMaxIdentity_2, hMapMaxIdentity, hLogIdentity_139]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left hPowBound_90 hRpowPosOfPosIdentity_2.le))
        rw [hArithmeticEqSubringIdentity, hP, hs, hMapMaxIdentity_2, hMapMaxIdentity, hLogIdentity_139, max_self, max_self, min_eq_right hMapMaxEqBy]
        field_simp
    have cl := powLeMax_72 hP0 hNpos.le (valueNonneg_423 _ _) (valueNonneg_423 _ _)
      hx hz hMb
    rw [hB]
    have isIntegralAdjoin_72 : mapMax_4 S.finsuppStrictBound (u 0 + u 1) / toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) =
        toFunExp_3 (smallerPairValuationRatio S.finsuppStrictBound u) := by
      rw [hs, hGcdDvdRightIdentity_2, hLogIdentity_139, max_self, max_self, hMapMaxIdentity, min_eq_right hMapMaxEqBy, hCBound_5]
    exact maxIdentity_157 he0 hn0Impl hne' hRpowPosOfPosIdentity_2 isIntegralAdjoin_72 
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valueNonneg_423 _ _) 7))
        (pow_nonneg hNpos.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valueNonneg_423 _ _) 7))
        (pow_nonneg hNpos.le 3)) cl.1 cl.2
  ·
    have hMaxNonnegativeNeNeZeroPow : toFunExp_3 (Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 u) = mapMax_4 S.finsuppStrictBound (∏ i, u i) *
        mapMax_4 S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 /
          toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 4 := by
      unfold Arithmetic.LevelSeven.maxNonnegative Arithmetic.LevelSeven.matrixIdentityEqToP
      simp only [inlInr, hc, ↓reduceIte]
      rw [map_div₀, map_pow, maxIdentityMatrixEq_2]
      change mapMax_4 S.finsuppStrictBound _ / _ = _
      rw [prodIdentity_134, mapMaxIdentity_4, mapMaxIdentity_8]
      rfl
    rw [hMaxNonnegativeNeNeZeroPow]
    have hAlgebraMapDistinct_15 : mapMax_4 S.finsuppStrictBound (u 1) ≠ 0 := (hpos 1).ne'
    have hMapMaxIdentity_2 : mapMax_4 S.finsuppStrictBound (u 0) ≠ toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := fun h =>
      hc (aEqB_115 (S.hPrimrecSuccEqZero _) (primrecSuccEqZero_102 S u) h)
    have hN' : toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) =
        max (mapMax_4 S.finsuppStrictBound (u 1)) (mapMax_4 S.finsuppStrictBound (u 3)) := by
      rw [hN, hGcdDvdRightIdentity_2, hLogIdentity_139]
      simp only [max_self, max_assoc]
    have hAlgebraicIndepOn : mapMax_4 S.finsuppStrictBound (u 1) ≤ mapMax_4 S.finsuppStrictBound (u 3) := by
      by_contra h
      rw [not_le] at h
      apply hMapMaxIdentity_2
      rw [hN', hGcdDvdRightIdentity_2, max_eq_left h.le]
    have hMapMaxEqBy : mapMax_4 S.finsuppStrictBound (u 3) = toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [hN', max_eq_right hAlgebraicIndepOn]
    have hMapMaxEqBy_2 : mapMax_4 S.finsuppStrictBound (u 1) < mapMax_4 S.finsuppStrictBound (u 3) := by
      refine lt_of_le_of_ne hAlgebraicIndepOn (fun h => hMapMaxIdentity_2 ?_)
      rw [hGcdDvdRightIdentity_2, h, hMapMaxEqBy]
    have hAddBound_15 : mapMax_4 S.finsuppStrictBound (u 0 + u 1) = mapMax_4 S.finsuppStrictBound (u 1) := by
      refine le_antisymm hb1 ?_
      rcases dirInProof_16 with h' | h'
      · exact h'
      · linarith
    have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero h01Impl hu3
    have e3Impl : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2 : -(1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [e3Impl, neg_neg]
    have eVImpl : (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) ≠ 0 := by
      rw [e3Impl]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have depGt_2 : mapMax_4 S.finsuppStrictBound ((u 0 + u 1) / u 3) = mapMax_4 S.finsuppStrictBound (u 1 / u 3) := by
      rw [mapDivEq_4, mapDivEq_4, hAddBound_15]
    have hABound_2 : mapMax_4 S.finsuppStrictBound (1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [e3Impl, mapMaxIdentity_9, mapDivEq_4, hGcdDvdRightIdentity_2, div_self (hpos 1).ne']
    have coefficientNormInProof : mapMax_4 S.finsuppStrictBound (jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        jjImpl D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ max (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3)))
          (mapMax_4 S.finsuppStrictBound (subringIdentity D ((u 0 + u 1) / u 3))) := by
      have := monotoneInProof_79 (powLeMax_17 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
      rwa [maxIdentity_250] at this
    have colIdentity := addLeMax_22 D S.subgroupEquivIdentity h2 hU hb hA coefficientNormInProof depGt_2 hABound_2
    rw [e2, e3Impl, eVImpl] at colIdentity
    have hobImpl : mapMax_4 S.finsuppStrictBound (subringIdentity D ((u 0 + u 1) / u 3)) ≤
        max (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) := by
      have eg : (u 0 + u 1) / u 3 = u 1 / u 3 * (1 + u 0 / u 1) := by
        field_simp
        ring
      have hg : 1 + u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have hrgImpl : mapMax_4 S.finsuppStrictBound (1 + u 0 / u 1) = mapMax_4 S.finsuppStrictBound (u 0 / u 1) := by
        have e : 1 + u 0 / u 1 = (u 0 + u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, mapDivEq_4, mapDivEq_4, hAddBound_15, hGcdDvdRightIdentity_2]
      rw [eg]
      exact (subringIdentityLeMax_15 D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (subringIdentityIdentity_90 D _ hrgImpl)))
    have eXImpl : Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u =
        (u 0 + u 1) / u 3 * jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
      unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
      field_simp
    have hXZ : Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u + u 0 / u 3 * jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0 + u 1) / u 3 * jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1) * jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [eXImpl]
      field_simp
      ring
    set X := Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u
    set Z := u 0 / u 3 * jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) /
      toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u)
    have hMapMaxEqBy_3 : mapMax_4 S.finsuppStrictBound (X + Z) ≤ E := by
      rw [hXZ, mapDivEq_4]
      refine (div_le_div_of_nonneg_right (colIdentity.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) hobImpl) (valueNonneg_423 _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [mapDivEq_4, hMapMaxEqBy]
      exact mulIdentity_1262 _ _ _ hAlgebraMapDistinct_15
    have hx : mapMax_4 S.finsuppStrictBound X ≤ max (mapMax_4 S.finsuppStrictBound Z) E := by
      refine (maxBound_140 S.finsuppStrictBound X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl hMapMaxEqBy_3
    have hz : mapMax_4 S.finsuppStrictBound Z ≤ max (mapMax_4 S.finsuppStrictBound X) E := by
      refine (maxBound_140 S.finsuppStrictBound Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl hMapMaxEqBy_3
    have rZ : mapMax_4 S.finsuppStrictBound Z = mapMax_4 S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := by
      simp only [Z]
      rw [mapDivEq_4, mapMaxIdentity_4, mapDivEq_4, hGcdDvdRightIdentity_2, hMapMaxEqBy]
      field_simp
    have hB : mapMax_4 S.finsuppStrictBound (∏ i, u i) *
        mapMax_4 S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 / toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 4 =
        mapMax_4 S.finsuppStrictBound (∏ i, u i) * mapMax_4 S.finsuppStrictBound Z ^ 7 *
          toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 3 := by
      rw [rZ]
      field_simp
    have hE0 : 0 ≤ E := div_nonneg ((valueNonneg_423 _ _).trans (le_max_left _ _)) hNpos.le
    have hsa : toFunExp_3 (smallerPairValuationRatio S.finsuppStrictBound u) =
        mapMax_4 S.finsuppStrictBound (u 1) / toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) := by
      rw [hs, hGcdDvdRightIdentity_2, hLogIdentity_139, max_self, max_self, min_eq_left hAlgebraicIndepOn]
    have hMb : mapMax_4 S.finsuppStrictBound (∏ i, u i) * E ^ 7 * toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) ^ 3 ≤
        max (toFunExp_3 (smallerPairValuationRatio S.finsuppStrictBound u) * toFunExp_3 (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u))
          (toFunExp_3 (Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u)) := by
      simp only [E]
      rcases le_total (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (mapMax_4 S.finsuppStrictBound (subringIdentity D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) hPowBound_94)
        rw [hEquivIdentity_10, hP, hGcdDvdRightIdentity_2, hLogIdentity_139, ← hMapMaxEqBy]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left hPowBound_90 hRpowPosOfPosIdentity_2.le))
        rw [hArithmeticEqSubringIdentity, hP, hsa, hGcdDvdRightIdentity_2, hLogIdentity_139, ← hMapMaxEqBy]
        field_simp
    have cl := powLeMax_72 hP0 hNpos.le (valueNonneg_423 _ _) (valueNonneg_423 _ _)
      hx hz hMb
    rw [hB]
    have isIntegralAdjoin_72 : mapMax_4 S.finsuppStrictBound (u 0 + u 1) / toFunExp_3 (maxCoordinateValuation S.finsuppStrictBound u) =
        toFunExp_3 (smallerPairValuationRatio S.finsuppStrictBound u) := by
      rw [hsa, hAddBound_15]
    exact maxIdentity_157 he0 hn0Impl hne' hRpowPosOfPosIdentity_2 isIntegralAdjoin_72
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valueNonneg_423 _ _) 7))
        (pow_nonneg hNpos.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valueNonneg_423 _ _) 7))
        (pow_nonneg hNpos.le 3)) cl.1 cl.2

namespace algebraMapIdentity_254

theorem maxIdentityEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem unfoldProdCongrEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [maxIdentityEq]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem arithmeticLevelSeven {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem subIdentity_246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g h : F) : jjImpl D δ g h = - jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring

theorem valueEqZero_1163 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g : F) : jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp

theorem valueEqZero_1317 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'

theorem mulOneValuationLe_2 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h

theorem addNegCancelValuationLe_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e : δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) := by
    rw [add_neg_cancel, valueEqZero_1317 w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2 : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (mulOneValuationLe_2 w δ hδ))

theorem addLeMul_46 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (y : F) : w (δ (-y) + δ y) ≤ w 2 * w y := by
  have h := hδ.mul (-1) y
  have e : δ (-1 * y) - -1 * δ y - y * δ (-1) = δ (-y) + δ y - y * δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2 : w (y * δ (-1)) ≤ w 2 * w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (addNegCancelValuationLe_3 w δ hδ) _
  have e2 : δ (-y) + δ y = (δ (-y) + δ y - y * δ (-1)) + y * δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)

theorem subLeSubringIdentity_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g y : F)
    (hg : g ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ g (-y) - jjImpl D δ g y) ≤ w (subringIdentity D g) ∧ w (jjImpl D δ g 1) ≤ w (subringIdentity D g) := by
  have hw2Impl : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy : (0 : Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key : 2 * y * (jjImpl D δ g (-y) - jjImpl D δ g y) = (δ (-y) + δ y) * subringIdentity D g := by
      unfold jjImpl symbol subringIdentity
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle : w 2 * w y * w (jjImpl D δ g (-y) - jjImpl D δ g y) ≤ w 2 * w y * w (subringIdentity D g) := by
      rw [hk]
      exact mul_le_mul_left (addLeMul_46 w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos hw2Impl hwy)).1 hle
  · have key : 2 * jjImpl D δ g 1 = -(δ 1) * subringIdentity D g := by
      unfold jjImpl symbol subringIdentity
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle : w 2 * w (jjImpl D δ g 1) ≤ w 2 * w (subringIdentity D g) := by
      rw [hk]
      exact mul_le_mul_left (mulOneValuationLe_2 w δ hδ) _
    exact (mul_le_mul_iff_right₀ hw2Impl).1 hle

theorem addLeMax_35 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) :
    w ((1 + h) * jjImpl D δ g (1 + h) - h * jjImpl D δ g h) ≤ max 1 (w h) * w (subringIdentity D g) := by
  have hD : D (1 + h) = D h := by simp
  have hidImpl : (1 + h) * jjImpl D δ g (1 + h) - h * jjImpl D δ g h =
      -((δ (1 + h) - δ h) * subringIdentity D g) / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [hD]
    field_simp
    ring
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hd1Impl : w (δ 1) ≤ w (2 : F) := by
    have hm := hδ.mul 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda : w (δ (1 + h) - δ 1 - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff : w (δ (1 + h) - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have e : δ (1 + h) - δ h = δ 1 + (δ (1 + h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans hd1Impl (le_mul_of_one_le_right' (le_max_left _ _))
  rw [hidImpl, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr hw2Impl)]
  calc w (δ (1 + h) - δ h) * w (subringIdentity D g) ≤ w (2 : F) * max 1 (w h) * w (subringIdentity D g) :=
        by gcongr
    _ = max 1 (w h) * w (subringIdentity D g) * w 2 := by rw [mul_assoc, mul_comm]

theorem mulLeSubringIdentity_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g x y : F)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ g (x * y) - jjImpl D δ g x - jjImpl D δ g y) ≤ w (subringIdentity D g) := by
  have hE := hδ.mul x y
  have hcast : ((2 : ℕ) : F) = 2 := by norm_num
  rw [hcast] at hE
  have key : jjImpl D δ g (x * y) - jjImpl D δ g x - jjImpl D δ g y =
      -((δ (x * y) - x * δ y - y * δ x) / (x * y)) * subringIdentity D g / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have hOneStrictBound_8 : w 2 ≠ 0 := by simpa using h2
  have hxw : w x ≠ 0 := by simpa using hx
  have hyw : w y ≠ 0 := by simpa using hy
  have hb : w 2 * (w x * w y) ≠ 0 := mul_ne_zero hOneStrictBound_8 (mul_ne_zero hxw hyw)
  have hle : w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x * y) - x * δ y - y * δ x) / (w x * w y) * w (subringIdentity D g) / w 2
      = w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) * w (subringIdentity D g) := by
        field_simp
    _ ≤ 1 * w (subringIdentity D g) := by gcongr
    _ = w (subringIdentity D g) := one_mul _

theorem maxIdentity_288 {F : Type} [Field F] (w : Valuation F Γ) (A B : F) (e : Γ)
    (h : w (A - B) ≤ e) : max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B) + B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))

theorem maxIdentity_84 (P x y e E : Γ) (hxy : max x e = max y e) (hP : P * e ^ 7 ≤ E) :
    max E (P * x ^ 7) = max E (P * y ^ 7) := by
  have hm : Monotone fun z : Γ => P * z ^ 7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key : ∀ z : Γ, max E (P * z ^ 7) = max E (P * max z e ^ 7) := by
    intro z
    rw [show P * max z e ^ 7 = max (P * z ^ 7) (P * e ^ 7) from hm.map_max,
      max_comm (P * z ^ 7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]

theorem addLeSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g t : F)
    (hg : g ≠ 0) (ht0Impl : t ≠ 0) (ht : w t < 1) (h1t : 1 - t ≠ 0) :
    w ((1 - t) * jjImpl D δ g ((-1) * (g * (1 - t))) + t * jjImpl D δ g (g * t)) ≤ w (subringIdentity D g) := by
  have hwt : w t ≤ 1 := ht.le
  have hAddIdentity_163 : w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := subLeSubringIdentity_8 D w δ hδ h2 g 1 hg one_ne_zero
  have a3 : w (jjImpl D δ g (-1)) ≤ w (subringIdentity D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := mulLeSubringIdentity_8 D w δ hδ h2 g (-1) (g * (1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := mulLeSubringIdentity_8 D w δ hδ h2 g g (1 - t) hg hg h1t
  have a4Impl := addLeMax_35 D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr ht0Impl)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at a4Impl
  have ackBound_2 := (subLeSubringIdentity_8 D w δ hδ h2 g t hg ht0Impl).1
  have ackBound_3 := mulLeSubringIdentity_8 D w δ hδ h2 g g t hg hg ht0Impl
  have hE : (1 - t) * jjImpl D δ g ((-1) * (g * (1 - t))) + t * jjImpl D δ g (g * t) =
      (1 - t) * ((jjImpl D δ g ((-1) * (g * (1 - t))) - jjImpl D δ g (-1) - jjImpl D δ g (g * (1 - t)))
        + (jjImpl D δ g (g * (1 - t)) - jjImpl D δ g g - jjImpl D δ g (1 - t)) + jjImpl D δ g (-1))
      + ((1 - t) * jjImpl D δ g (1 - t) - -t * jjImpl D δ g (-t))
      - t * (jjImpl D δ g (-t) - jjImpl D δ g t) + t * (jjImpl D δ g (g * t) - jjImpl D δ g g - jjImpl D δ g t) := by
    rw [valueEqZero_1163]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ a4Impl) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' hAddIdentity_163).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans ackBound_2
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans ackBound_3

theorem maxIdentity_274 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN : CondSuccCondition D w v) (h3 : w (v 3) = maxCoordinateValuation w v) :
    max (maxWronskianRatio D w v) (matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2)) = max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
  have hNeInProof := hvImpl.ne
  have hv0Impl := hNeInProof 0
  have hv1 := hNeInProof 1
  have hv2Impl := hNeInProof 2
  have hOneIdentity_14 := hNeInProof 3
  have hPowBound_74 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof 3)
  have hValuationEqMulLeOne : 0 < w (v 3) := zero_lt_iff.mpr hPowBound_74
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hb0Impl : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  have hg : v 1 / v 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have ht0Impl : (v 0 + v 1) / v 1 ≠ 0 := div_ne_zero hb0Impl (hNeInProof 1)
  have hwt : w ((v 0 + v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 1)))).mpr hN.2.1
  have h1t : w (1 - (v 0 + v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have hAddDistinct_5 : 1 - (v 0 + v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy : v 0 / v 3 = (-1) * (v 1 / v 3 * (1 - (v 0 + v 1) / v 1)) := by
    field_simp; ring
  have hh : (v 0 + v 1) / v 3 = v 1 / v 3 * ((v 0 + v 1) / v 1) := by
    field_simp
  have hErrBound := addLeSubringIdentity_2 D w δ hδ h2 (v 1 / v 3) ((v 0 + v 1) / v 1) hg ht0Impl hwt hAddDistinct_5
  rw [← hy, ← hh] at hErrBound
  have hmax := maxIdentity_288 w ((1 - (v 0 + v 1) / v 1) * jjImpl D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0 + v 1) / v 1 * jjImpl D δ (v 1 / v 3) ((v 0 + v 1) / v 3))) (w (subringIdentity D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1 : (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have e3Impl : (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hprodImpl : ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk : matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3 ^ 4) * w (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    unfold matrixIdentityEqToP
    rw [hprodImpl, maxIdentityEq, ← h3, e1, e2, e3Impl, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs : maxNonnegative D w δ v = w ((∏ i, v i) / v 3 ^ 4) *
      w ((v 0 + v 1) / v 1 * jjImpl D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
    unfold maxNonnegative nonnegativeMaxNonnegative
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP : w ((∏ i, v i) / v 3 ^ 4) * w (subringIdentity D (v 1 / v 3)) ^ 7 ≤ maxWronskianRatio D w v := by
    have hidImpl : (∏ i, v i) / v 3 ^ 4 * subringIdentity D (v 1 / v 3) ^ 7 =
        (v 0 / v 3) * (v 2 / v 3) * (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7 / v 3 ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0 : w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ hValuationEqMulLeOne).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ hValuationEqMulLeOne).mpr (hle 2)
    calc w ((∏ i, v i) / v 3 ^ 4) * w (subringIdentity D (v 1 / v 3)) ^ 7
        = w (v 0 / v 3) * w (v 2 / v 3) * pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, hidImpl, w.map_mul, w.map_mul,
            w.map_div (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ maxWronskianRatio D w v := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact maxIdentity_84 _ _ _ _ _ hmax hP

theorem addLeMax_47 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (jjImpl D δ g (-(1 + h))) ≤ max (w h * w (jjImpl D δ g h)) (w (subringIdentity D g)) := by
  obtain ⟨hA, -⟩ := subLeSubringIdentity_8 D w δ hδ h2 g (1 + h) hg h1
  have hB := addLeMax_35 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy : w (1 + h) = 1 := w.map_one_add_of_lt hlt
  have hjy : w (jjImpl D δ g (1 + h)) ≤ max (w h * w (jjImpl D δ g h)) (w (subringIdentity D g)) := by
    have e : (1 + h) * jjImpl D δ g (1 + h) =
        ((1 + h) * jjImpl D δ g (1 + h) - h * jjImpl D δ g h) + h * jjImpl D δ g h := by ring
    have hm := w.map_add ((1 + h) * jjImpl D δ g (1 + h) - h * jjImpl D δ g h) (h * jjImpl D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2 : jjImpl D δ g (-(1 + h)) =
      (jjImpl D δ g (-(1 + h)) - jjImpl D δ g (1 + h)) + jjImpl D δ g (1 + h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) hjy)

theorem maxBound_143 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN : CondSuccCondition D w v) (h3 : w (v 3) = maxCoordinateValuation w v) :
    matrixIdentityEqToP D w δ v ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
  have hNeInProof := hvImpl.ne
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  have hle : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn : maxCoordinateValuation w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  have hpos : ∀ k : ℕ, 0 < maxCoordinateValuation w v ^ k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have hb0Impl : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  set h := (v 0 + v 1) / v 3 with hdefImpl
  set g := v 1 / v 3 with mapMax_12
  have hh : h ≠ 0 := div_ne_zero hb0Impl (hNeInProof 3)
  have hg : g ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have heq : v 2 / v 3 = -(1 + h) := by
    rw [hdefImpl]; field_simp [hNeInProof 3]; linear_combination hsum
  have h1 : 1 + h ≠ 0 := by
    intro h0; apply div_ne_zero (hNeInProof 2) (hNeInProof 3); rw [heq, h0, neg_zero]
  have hlt : w h < 1 := by
    rw [hdefImpl, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNeInProof 3)))]
    exact hN.2.2
  have hJImpl := addLeMax_47 D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with mapMax_13
  unfold matrixIdentityEqToP
  rw [← mapMax_12, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 hJImpl with hInrEqEval | hJb
  ·
    have argInProof : nonnegativeMaxNonnegative D δ v = h * jjImpl D δ g h / v 1 := by
      unfold nonnegativeMaxNonnegative; rw [← mapMax_12, hdefImpl]; ring
    have hjs : maxNonnegative D w δ v = w (P * (h * jjImpl D δ g h / v 1) ^ 7) * maxCoordinateValuation w v ^ 3 := by
      unfold maxNonnegative; rw [if_pos hN, argInProof]
    have e1 : P * (h * jjImpl D δ g h) ^ 7 = P * (h * jjImpl D δ g h / v 1) ^ 7 * v 1 ^ 7 := by
      field_simp [hNeInProof 1]
    calc w (P * jjImpl D δ g (-(1 + h)) ^ 7) = w P * w (jjImpl D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * (w h * w (jjImpl D δ g h)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le hInrEqEval 7) _
      _ = w (P * (h * jjImpl D δ g h / v 1) ^ 7) * w (v 1) ^ 7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P * (h * jjImpl D δ g h / v 1) ^ 7) * maxCoordinateValuation w v ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = maxNonnegative D w δ v * maxCoordinateValuation w v ^ 4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) * maxCoordinateValuation w v ^ 4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp : pp D w v 1 3 ≤ maxWronskianRatio D w v :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have e4 : pp D w v 1 3 * maxCoordinateValuation w v ^ 4 = w (v 1) * w (v 3) * w (subringIdentity D g) ^ 7 * maxCoordinateValuation w v ^ 2 := by
      unfold pp
      rw [← mapMax_12, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have : maxCoordinateValuation w v ^ 4 / maxCoordinateValuation w v ^ 2 = maxCoordinateValuation w v ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P * jjImpl D δ g (-(1 + h)) ^ 7) = w P * w (jjImpl D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * w (subringIdentity D g) ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le hJb 7) _
      _ = w (v 1) * w (v 3) * w (subringIdentity D g) ^ 7 * (w (v 0) * w (v 2)) := by
          rw [mapMax_13, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1) * w (v 3) * w (subringIdentity D g) ^ 7 * (maxCoordinateValuation w v * maxCoordinateValuation w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3 * maxCoordinateValuation w v ^ 4 := by rw [e4, sq]
      _ ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) * maxCoordinateValuation w v ^ 4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _

theorem mBound_45 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h1 : w (x - y) ≤ M) (h2 : w y ≤ M) : w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this

theorem addLeM_4 {F : Type} [Field F] (w : Valuation F Γ) {a b c : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) (hc : w c ≤ M) : w (a + b + c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc

theorem oneBound_454 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ w y * (w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'

theorem mulBoundInProof_288 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (hc : w c ≤ 1) :
    w (x * c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc

theorem powBoundInProof_1813 {F : Type} [Field F] (w : Valuation F Γ) (P x y : F)
    (h : w x ≤ w y) : w (P * x ^ 7) ≤ w (P * y ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr

theorem addLeMax_41 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (jjImpl D δ g (-(1 + h))) ≤ max (w (h * jjImpl D δ g h)) (w (subringIdentity D g)) := by
  have hA := (subLeSubringIdentity_8 D w δ hδ h2 g (1 + h) hg h1).1
  have hB := addLeMax_35 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu : w (1 + h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1 : w (jjImpl D δ g (1 + h)) ≤ max (w (h * jjImpl D δ g h)) (w (subringIdentity D g)) := by
    have := mBound_45 w (x := (1 + h) * jjImpl D δ g (1 + h)) (y := h * jjImpl D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact mBound_45 w (hA.trans (le_max_right _ _)) e1

theorem mulLeMax_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (ht : w (h / g) < 1) :
    w (jjImpl D δ h (-(g * (1 - h / g)))) ≤ max (w (jjImpl D δ g h)) (w (subringIdentity D h)) := by
  set M := max (w (jjImpl D δ g h)) (w (subringIdentity D h)) with hMdefImpl
  set t := h / g with htdef
  have hM : w (subringIdentity D h) ≤ M := le_max_right _ _
  have hJImpl : w (jjImpl D δ h g) ≤ M := by
    rw [subIdentity_246, Valuation.map_neg]
    exact le_max_left _ _
  have ht0Impl : t ≠ 0 := div_ne_zero hh hg
  have hnt : w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu : w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t : 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have hMvPolynomialIdentity_38 : 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have hByIdentity_408 : w (jjImpl D δ h g⁻¹) ≤ M := by
    have c := mulLeSubringIdentity_8 D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (subLeSubringIdentity_8 D w δ hδ h2 h 1 hh one_ne_zero).2
    have e : jjImpl D δ h g⁻¹ =
        jjImpl D δ h 1 - jjImpl D δ h g - (jjImpl D δ h 1 - jjImpl D δ h g - jjImpl D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) hJImpl) (c.trans hM)
  have eT : w (jjImpl D δ h t) ≤ M := by
    have c := mulLeSubringIdentity_8 D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [valueEqZero_1163, sub_zero, ← div_eq_mul_inv] at c
    exact mBound_45 w (c.trans hM) hByIdentity_408
  have hMapMax_3 : w (jjImpl D δ h (-t)) ≤ M :=
    mBound_45 w (((subLeSubringIdentity_8 D w δ hδ h2 h t hh ht0Impl).1).trans hM) eT
  have hAddEqBy_216 : w (jjImpl D δ h (1 + -t)) ≤ M := by
    have b := addLeMax_35 D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr ht0Impl) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy : w (-t * jjImpl D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans hMapMax_3
    have := mBound_45 w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have hDLeG : w (jjImpl D δ h (g * (1 - t))) ≤ M := by
    have c := mulLeSubringIdentity_8 D w δ hδ h2 h g (1 - t) hh hg hMvPolynomialIdentity_38
    have e : jjImpl D δ h (g * (1 - t)) = (jjImpl D δ h (g * (1 - t)) - jjImpl D δ h g - jjImpl D δ h (1 - t)) +
        jjImpl D δ h g + jjImpl D δ h (1 - t) := by ring
    rw [e]
    refine addLeM_4 w (c.trans hM) hJImpl ?_
    rwa [sub_eq_add_neg]
  exact mBound_45 w
    (((subLeSubringIdentity_8 D w δ hδ h2 h (g * (1 - t)) hh (mul_ne_zero hg hMvPolynomialIdentity_38)).1).trans hM) hDLeG

theorem equivLeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN : CondSuccCondition D w v) (h3 : w (v 3) = maxCoordinateValuation w v) :
    matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 1) ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
  have hPowBound_74 : v 3 ≠ 0 := hvImpl.ne 3
  have h10Impl : v 1 ≠ 0 := hvImpl.ne 1
  have h00Impl : v 0 ≠ 0 := hvImpl.ne 0
  have memComplSingletonIff : v 2 ≠ 0 := hvImpl.ne 2
  have hb0Impl : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  have hN' := hN
  unfold CondSuccCondition at hN'
  obtain ⟨-, hb1, coeffInProof_53⟩ := hN'
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0 : w (v 0 / v 3) ≤ 1 := oneBound_454 w hPowBound_74 (hle 0)
  have q1Impl : w (v 1 / v 3) ≤ 1 := oneBound_454 w hPowBound_74 (hle 1)
  have q2Impl : w (v 2 / v 3) ≤ 1 := oneBound_454 w hPowBound_74 (hle 2)
  have hep : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j = w (v i * v j * subringIdentity D (v i / v j) ^ 7 / v 3 ^ 2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P : F := v 0 * v 1 * v 2 * v 3 / v 3 ^ 4 with hP
  set h : F := (v 0 + v 1) / v 3 with isLocalInProof
  set g : F := v 1 / v 3 with hgdef
  have listHeightLog : h ≠ 0 := div_ne_zero hb0Impl hPowBound_74
  have hg0 : g ≠ 0 := div_ne_zero h10Impl hPowBound_74
  have hHiLeMul : w h < 1 := by
    rw [isLocalInProof, map_div₀]
    have hOneIdentity_14 : (0 : Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr hPowBound_74
    exact (div_lt_one₀ hOneIdentity_14).mpr coeffInProof_53
  have htlImpl : w (h / g) < 1 := by
    have e : h / g = (v 0 + v 1) / v 1 := by
      rw [isLocalInProof, hgdef]
      field_simp
    rw [e, map_div₀]
    have hv1 : (0 : Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr h10Impl
    exact (div_lt_one₀ hv1).mpr hb1
  have hk : v 2 / v 3 = -(1 + h) := by
    have e : v 2 = -(v 3 + (v 0 + v 1)) := by linear_combination hsum
    rw [e, isLocalInProof, neg_div, add_div, div_self hPowBound_74]
  have hg' : v 0 / v 3 = -(g * (1 - h / g)) := by
    rw [isLocalInProof, hgdef]
    field_simp
    ring
  have dirInProof_14 : 1 + h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero memComplSingletonIff hPowBound_74
  have hX : w (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h * jjImpl D δ g h)) (max (w (D h)) (w (subringIdentity D (v 0 / v 3)))) := by
    have s1 := addLeMax_41 D w δ hδ h2 (v 0 / v 3) h (div_ne_zero h00Impl hPowBound_74) listHeightLog dirInProof_14 hHiLeMul
    rw [← hk] at s1
    have s2 := mulLeMax_13 D w δ hδ h2 g h hg0 listHeightLog htlImpl
    rw [← hg'] at s2
    have s3Impl : w (h * jjImpl D δ (v 0 / v 3) h) ≤ max (w (h * jjImpl D δ g h)) (w (D h)) := by
      have eD : D h = h * subringIdentity D h := by
        unfold subringIdentity
        field_simp
      rw [map_mul, subIdentity_246, Valuation.map_neg, eD, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact s3Impl.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have isHomogeneousTotalDegree_4 : w (D h) ≤
      max (w (v 0 / v 3 * subringIdentity D (v 0 / v 3))) (w (v 1 / v 3 * subringIdentity D (v 1 / v 3))) := by
    have e : D h = v 0 / v 3 * subringIdentity D (v 0 / v 3) + v 1 / v 3 * subringIdentity D (v 1 / v 3) := by
      unfold subringIdentity
      rw [isLocalInProof, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk : matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 1) = w (P * jjImpl D δ (v 0 / v 3) (v 2 / v 3) ^ 7) := by
    have s0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have s3Impl : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    unfold matrixIdentityEqToP
    rw [maxIdentityEq, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, s3Impl, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs : maxNonnegative D w δ v = w (v 0 * v 1 * v 2 * v 3 * nonnegativeMaxNonnegative D δ v ^ 7 * v 3 ^ 3) := by
    unfold maxNonnegative
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1 : w (P * (h * jjImpl D δ g h) ^ 7) ≤ w (v 0 * v 1 * v 2 * v 3 * nonnegativeMaxNonnegative D δ v ^ 7 * v 3 ^ 3) := by
    have e : P * (h * jjImpl D δ g h) ^ 7 =
        v 0 * v 1 * v 2 * v 3 * nonnegativeMaxNonnegative D δ v ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 7 := by
      unfold nonnegativeMaxNonnegative
      rw [hP, isLocalInProof, hgdef]
      field_simp
    rw [e]
    exact mulBoundInProof_288 w _ _ (by rw [map_pow]; exact pow_le_one' q1Impl 7)
  have c3Impl : w (P * subringIdentity D (v 0 / v 3) ^ 7) ≤ maxWronskianRatio D w v := by
    have e : P * subringIdentity D (v 0 / v 3) ^ 7 =
        v 0 * v 3 * subringIdentity D (v 0 / v 3) ^ 7 / v 3 ^ 2 * (v 1 / v 3 * (v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (mulBoundInProof_288 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' q1Impl q2Impl
  have hValuationBoundEqCardImageLe : w (P * (v 0 / v 3 * subringIdentity D (v 0 / v 3)) ^ 7) ≤ maxWronskianRatio D w v := by
    have e : P * (v 0 / v 3 * subringIdentity D (v 0 / v 3)) ^ 7 =
        v 0 * v 3 * subringIdentity D (v 0 / v 3) ^ 7 / v 3 ^ 2 *
          (v 1 / v 3 * (v 2 / v 3) * (v 0 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (mulBoundInProof_288 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q1Impl q2Impl) (pow_le_one' q0 7)
  have hCardEqCardImageLe_4 : w (P * (v 1 / v 3 * subringIdentity D (v 1 / v 3)) ^ 7) ≤ maxWronskianRatio D w v := by
    have e : P * (v 1 / v 3 * subringIdentity D (v 1 / v 3)) ^ 7 =
        v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7 / v 3 ^ 2 *
          (v 0 / v 3 * (v 2 / v 3) * (v 1 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (mulBoundInProof_288 w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 q2Impl) (pow_le_one' q1Impl 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((powBoundInProof_1813 w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans isHomogeneousTotalDegree_4) with c' | c'
    · exact le_max_of_le_left ((powBoundInProof_1813 w P _ _ c').trans hValuationBoundEqCardImageLe)
    · exact le_max_of_le_left ((powBoundInProof_1813 w P _ _ c').trans hCardEqCardImageLe_4)
  · exact le_max_of_le_left ((powBoundInProof_1813 w P _ _ c).trans c3Impl)

theorem mulLeMax_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) (g k x r : F) (hg : g ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (hxr : x * r = 1) :
    w (jjImpl D δ (g * r) (k * r) - (jjImpl D δ g k - jjImpl D δ g x - jjImpl D δ x k)) ≤
      max (max (w (subringIdentity D (g * r))) (w (subringIdentity D k))) (max (w (subringIdentity D r)) (w (subringIdentity D g))) := by
  have hgr : g * r ≠ 0 := mul_ne_zero hg hr
  have e1 := mulLeSubringIdentity_8 D w δ hδ h2 (g * r) k r hgr hk hr
  have e2 := mulLeSubringIdentity_8 D w δ hδ h2 k g r hk hg hr
  have e3Impl := mulLeSubringIdentity_8 D w δ hδ h2 r g r hr hg hr
  have e4 := mulLeSubringIdentity_8 D w δ hδ h2 g x r hg hx hr
  have e5 := mulLeSubringIdentity_8 D w δ hδ h2 k x r hk hx hr
  have a4Impl := (subLeSubringIdentity_8 D w δ hδ h2 g 1 hg one_ne_zero).2
  have ackBound_2 := (subLeSubringIdentity_8 D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at e4 e5
  have key : jjImpl D δ (g * r) (k * r) - (jjImpl D δ g k - jjImpl D δ g x - jjImpl D δ x k) =
      (jjImpl D δ (g * r) (k * r) - jjImpl D δ (g * r) k - jjImpl D δ (g * r) r)
      - (jjImpl D δ k (g * r) - jjImpl D δ k g - jjImpl D δ k r)
      + (jjImpl D δ k 1 - jjImpl D δ k x - jjImpl D δ k r)
      - (jjImpl D δ r (g * r) - jjImpl D δ r g - jjImpl D δ r r)
      - (jjImpl D δ g 1 - jjImpl D δ g x - jjImpl D δ g r) + jjImpl D δ g 1 - jjImpl D δ k 1 := by
    have s1 := subIdentity_246 D δ (g * r) k
    have s2 := subIdentity_246 D δ (g * r) r
    have s3Impl := subIdentity_246 D δ k g
    have s4Impl := subIdentity_246 D δ k x
    have cardGt := valueEqZero_1163 D δ r
    have synthInstanceCheckSynthOrder := subIdentity_246 D δ r g
    linear_combination s1 + s2 - synthInstanceCheckSynthOrder - s3Impl + s4Impl - cardGt
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact e5.trans (le_max_of_le_left (le_max_right _ _))
  · exact e3Impl.trans (le_max_of_le_right (le_max_left _ _))
  · exact e4.trans (le_max_of_le_right (le_max_right _ _))
  · exact a4Impl.trans (le_max_of_le_right (le_max_right _ _))
  · exact ackBound_2.trans (le_max_of_le_left (le_max_right _ _))

theorem powBoundInProof_1079 (X Y N : Γ) (hN : N ≠ 0) (hY : Y ≤ N ^ 2) :
    X * Y / N ^ 4 ≤ X / N ^ 2 := by
  calc X * Y / N ^ 4 ≤ X * N ^ 2 / N ^ 4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N ^ 2 := by
        rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]

theorem subringIdentityBound_28 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v)
    (i j a b : Fin 4) (hp : ∏ l, v l = v i * v j * (v a * v b)) :
    w (∏ l, v l) * w (subringIdentity D (v i / v j)) ^ 7 / maxCoordinateValuation w v ^ 4 ≤ maxWronskianRatio D w v := by
  have hle : ∀ l, w (v l) ≤ maxCoordinateValuation w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN : maxCoordinateValuation w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hvImpl.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab : w (v a * v b) ≤ maxCoordinateValuation w v ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1 : w (∏ l, v l) * w (subringIdentity D (v i / v j)) ^ 7 / maxCoordinateValuation w v ^ 4 ≤ pp D w v i j := by
    unfold pp
    have hq : w (∏ l, v l) * w (subringIdentity D (v i / v j)) ^ 7 =
        w (v i * v j * subringIdentity D (v i / v j) ^ 7) * w (v a * v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact powBoundInProof_1079 _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))

theorem equivLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) :
    matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 3) ≤ max (maxWronskianRatio D w v) (max (matrixIdentityEqToP D w δ v)
      (max (matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 1)) (matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2)))) := by
  have hNeInProof := hvImpl.ne
  have h0 := hNeInProof 0
  have h3 := hNeInProof 3
  have e1 : v 1 / v 0 = v 1 / v 3 * (v 3 / v 0) := by field_simp
  have e2 : v 2 / v 0 = v 2 / v 3 * (v 3 / v 0) := by field_simp
  have hxr : v 0 / v 3 * (v 3 / v 0) = 1 := by field_simp
  have hS := mulLeMax_25 D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (hNeInProof 1) h3) (div_ne_zero (hNeInProof 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := maxCoordinateValuation w v
  let f : Γ → Γ := fun t => A * t ^ 7 / N ^ 4
  have hf : Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk : ∀ (σ : Perm (Fin 4)) (y : F),
      jjImpl D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      matrixIdentityEqToP D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold matrixIdentityEqToP
    rw [hy, maxIdentityEq, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have hValuationSubringGtPowerSeries := hjk (Equiv.swap 0 3) (jjImpl D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have j0Impl := hjk 1 (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have j1Impl := hjk (Equiv.swap 0 1) (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have j2Impl := hjk (Equiv.swap 0 2) (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at j0Impl
  rw [hValuationSubringGtPowerSeries, j0Impl, j1Impl, j2Impl]
  set T := jjImpl D δ (v 1 / v 3) (v 2 / v 3) - jjImpl D δ (v 1 / v 3) (v 0 / v 3) -
    jjImpl D δ (v 0 / v 3) (v 2 / v 3)
  have hJImpl : w (jjImpl D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))) (w (jjImpl D δ (v 1 / v 3) (v 0 / v 3))))
        (w (jjImpl D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (subringIdentity D (v 1 / v 0))) (w (subringIdentity D (v 2 / v 3))))
        (max (w (subringIdentity D (v 3 / v 0))) (w (subringIdentity D (v 1 / v 3))))) := by
    calc w (jjImpl D δ (v 1 / v 0) (v 2 / v 0))
        = w (T + (jjImpl D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (jjImpl D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf hJImpl).trans ?_
  simp only [hf.map_max]
  have hep : ∀ (i j a b : Fin 4), ∏ l, v l = v i * v j * (v a * v b) →
      f (w (subringIdentity D (v i / v j))) ≤ maxWronskianRatio D w v := fun i j a b hp =>
    subringIdentityBound_28 D w v hvImpl i j a b hp
  have hprodImpl := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [hprodImpl]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [hprodImpl]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [hprodImpl]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [hprodImpl]; ring))

theorem ofLexIdentity_22 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]

theorem ltOfLtOfLeZeroLtIffLe_8 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [ofLexIdentity_22, ofLexIdentity_22]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)

theorem mulEqAdd_102 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, ofLexIdentity_22, ofLexIdentity_22, ofLexIdentity_22]
  rfl

theorem powEqMul_106 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, ofLexIdentity_22]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_102 (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem maxNonnegativeLeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN : CondSuccCondition D w v) :
    maxNonnegative_2 D w δ v ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) ^ 14 := by
  set e := maxWronskianRatio D w v
  set j := maxNonnegative D w δ v
  set M := max e j
  have hA : maxCoordinateValuation w v ≠ 0 := by
    have h0 : w (v 0) ≠ 0 := (map_ne_zero w).mpr (hvImpl.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1 : smallerPairValuationRatio w v ≤ 1 := by
    unfold smallerPairValuationRatio
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs : w (v 0 + v 1) / maxCoordinateValuation w v ≤ smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have hOneLeMul_6 : e ≤ M := le_max_left _ _
  have hJLeM : j ≤ M := le_max_right _ _
  have hNLeAdd : pairedWronskianRatio D w v ≤ M := le_trans hN.1.le hOneLeMul_6
  have constantZeroNumberField : smallerPairValuationRatio w v * e ≤ M := le_trans (mul_le_of_le_one_left' hs1) hOneLeMul_6
  have depCondition_6 : M ^ 14 = (M ^ 2) ^ 7 := by rw [← pow_mul]
  have h2 : (w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * e ^ 2 / smallerPairValuationRatio w v ^ 5 ≤ M ^ 2 := by
    by_cases hs0 : smallerPairValuationRatio w v = 0
    · simp [hs0]
    · calc (w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * e ^ 2 / smallerPairValuationRatio w v ^ 5
            ≤ smallerPairValuationRatio w v ^ 7 * e ^ 2 / smallerPairValuationRatio w v ^ 5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (smallerPairValuationRatio w v ^ 7 * e ^ 2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (smallerPairValuationRatio w v * e) ^ 2 := by
              rw [div_eq_mul_inv, show smallerPairValuationRatio w v ^ 7 = smallerPairValuationRatio w v ^ 2 * smallerPairValuationRatio w v ^ 5 by rw [← pow_add],
                mul_pow]
              calc smallerPairValuationRatio w v ^ 2 * smallerPairValuationRatio w v ^ 5 * e ^ 2 * (smallerPairValuationRatio w v ^ 5)⁻¹
                  = smallerPairValuationRatio w v ^ 2 * e ^ 2 * (smallerPairValuationRatio w v ^ 5 * (smallerPairValuationRatio w v ^ 5)⁻¹) := by ac_rfl
                _ = smallerPairValuationRatio w v ^ 2 * e ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M ^ 2 := pow_le_pow_left' constantZeroNumberField 2
  unfold maxNonnegative_2
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [depCondition_6]; exact pow_le_pow_left' ((mul_le_mul' hOneLeMul_6 hNLeAdd).trans_eq (pow_two M).symm) 7
  · rw [depCondition_6]; exact pow_le_pow_left' h2 7
  · calc (smallerPairValuationRatio w v * e) ^ 6 * j ^ 8 ≤ M ^ 6 * M ^ 8 :=
          mul_le_mul' (pow_le_pow_left' constantZeroNumberField 6) (pow_le_pow_left' hJLeM 8)
      _ = M ^ 14 := by rw [← pow_add]
  · exact pow_le_pow_left' hJLeM 14

theorem maxNonnegativeEqMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN : CondSuccCondition D w v)
    (hn : pairedWronskianRatio D w v ≠ 0) (hl : logLeNatAbs (pairedWronskianRatio D w v) = logLeNatAbs (maxWronskianRatio D w v)) :
    logLeNatAbs (maxNonnegative_2 D w δ v) = logLeNatAbs (max (maxWronskianRatio D w v) (maxNonnegative D w δ v) ^ 14) := by
  have he : maxWronskianRatio D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1 : (maxWronskianRatio D w v * pairedWronskianRatio D w v) ^ 7 ≤ maxNonnegative_2 D w δ v := by
    unfold maxNonnegative_2; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : maxNonnegative D w δ v ^ 14 ≤ maxNonnegative_2 D w δ v := by
    unfold maxNonnegative_2; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hZModNeNegNeZero : (maxWronskianRatio D w v * pairedWronskianRatio D w v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz : maxNonnegative_2 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hZModNeNegNeZero) h1)
  apply le_antisymm (ltOfLtOfLeZeroLtIffLe_8 hz (maxNonnegativeLeMax D w δ v hvImpl hN))
  rcases le_total (maxNonnegative D w δ v) (maxWronskianRatio D w v) with hje | hej
  · rw [max_eq_left hje]
    calc logLeNatAbs (maxWronskianRatio D w v ^ 14) = logLeNatAbs ((maxWronskianRatio D w v * pairedWronskianRatio D w v) ^ 7) := by
          rw [powEqMul_106 he, powEqMul_106 (mul_ne_zero he hn),
            mulEqAdd_102 he hn, hl]
          push_cast; ring
      _ ≤ logLeNatAbs (maxNonnegative_2 D w δ v) := ltOfLtOfLeZeroLtIffLe_8 hZModNeNegNeZero h1
  · rw [max_eq_right hej]
    have hj : maxNonnegative D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) hej)
    exact ltOfLtOfLeZeroLtIffLe_8 (pow_ne_zero 14 hj) h4

theorem existsWithZeroMultiplicative : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → logLeNatAbs x = logLeNatAbs y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → logLeNatAbs x = logLeNatAbs y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ),
      logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold logLeNatAbs
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem nonnegativeIdentity_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) :
    ρ (maxWronskianRatio D w v) = ρ (maxWronskianRatio D w' v) ∧ ρ (pairedWronskianRatio D w v) = ρ (pairedWronskianRatio D w' v) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (maxCoordinateValuation w v) = ρ (maxCoordinateValuation w' v) := by
    unfold maxCoordinateValuation; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp : ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold maxWronskianRatio; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold pairedWronskianRatio; rw [hm.map_max, hm.map_max, hp, hp]

theorem nonnegativeNeZero_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) :
    pairedWronskianRatio D w v ≤ maxWronskianRatio D w v ∧ maxWronskianRatio D w v ≠ 0 := by
  have hpe : ∀ a b, pp D w v a b ≤ maxWronskianRatio D w v := fun a b =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := hvImpl.atTopAlgebraMap
  have hx : v a / v b ≠ 0 := div_ne_zero (hvImpl.ne a) (hvImpl.ne b)
  have hom : subringIdentity D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA : maxCoordinateValuation w v ≠ 0 := by
    have h1 : w (v 0) ≤ maxCoordinateValuation w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2 : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp : pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (hvImpl.ne a) (hvImpl.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))

theorem nonnegativeDistinct (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i : Fin 3)
    (h0 : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    pairedWronskianRatio D (S.w d) (toFunInvFun i u) ≠ 0 ∧ logLeNatAbs (pairedWronskianRatio D (S.w d) (toFunInvFun i u)) = logLeNatAbs (maxWronskianRatio D (S.w d) (toFunInvFun i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := existsWithZeroMultiplicative
  have hw : ∀ g, ρ (S.w d g) = ρ (S.finsuppStrictBound g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := arithmeticLevelSeven hu (Equiv.swap 1 i.succ)
  obtain ⟨hle0, hne0⟩ := nonnegativeNeZero_2 D S.finsuppStrictBound (toFunInvFun i u) hvImpl
  have hep : maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) = maxWronskianRatio D S.finsuppStrictBound u := unfoldProdCongrEq D S.finsuppStrictBound u (Equiv.swap 1 i.succ)
  have hCastNonnegIdentity_4 : pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) = maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
    refine le_antisymm hle0 ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := nonnegativeIdentity_31 D ρ hm (S.w d) S.finsuppStrictBound hw (toFunInvFun i u)
  have hErrEqMulLeMulOfNonnegRight : ρ (pairedWronskianRatio D (S.w d) (toFunInvFun i u)) = ρ (maxWronskianRatio D (S.w d) (toFunInvFun i u)) := by
    rw [hn, hCastNonnegIdentity_4, he]
  refine ⟨?_, hlg _ _ hErrEqMulLeMulOfNonnegRight⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, hCastNonnegIdentity_4]
  exact (map_ne_zero ρ).2 hne0

theorem cNeEquiv_2 :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 3,
      ((((a = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac sumBound hbc hbdImpl hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl sumBound
    | exact absurd rfl hbc | exact absurd rfl hbdImpl | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem subringIdentityIdentity_63 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D x⁻¹ = -subringIdentity D x := by
  by_cases hx : x = 0
  · subst hx; simp [subringIdentity]
  · unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem unfoldInvDivEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), subringIdentityIdentity_63, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem nonnegativeEqMax {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    pairedWronskianRatio D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp : ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [maxIdentityEq]; rfl
  unfold pairedWronskianRatio; rw [hp, hp]

theorem notEquivSwap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (h0 : ¬ NonnegativeMaxNonnegativeCondition D w u) (π : Perm (Fin 4)) :
    ¬ NonnegativeMaxNonnegativeCondition D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT : toFunInvFun i (u ∘ π) = u ∘ ⇑(π * Equiv.swap (1 : Fin 4) i.succ) := by
    unfold toFunInvFun; rfl
  rw [hT, nonnegativeEqMax, unfoldProdCongrEq] at hi
  set σ := π * Equiv.swap (1 : Fin 4) i.succ
  have hNeInProof : ∀ x y : Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := cNeEquiv_2 (σ 0) (σ 1) (σ 2) (σ 3) (hNeInProof _ _ (by decide))
    (hNeInProof _ _ (by decide)) (hNeInProof _ _ (by decide)) (hNeInProof _ _ (by decide)) (hNeInProof _ _ (by decide))
    (hNeInProof _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : toFunInvFun j u = u ∘ ⇑(Equiv.swap (1 : Fin 4) j.succ) := rfl
  rw [hT', nonnegativeEqMax]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1 : Fin 4) j.succ
  have hLamEqBy_2 := unfoldInvDivEq_2 D w u (τ 1) (τ 0)
  have hDim_4 := unfoldInvDivEq_2 D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [hDim_4]
  · rw [hLamEqBy_2]
  · rw [hLamEqBy_2, hDim_4]
  · rw [max_comm]
  · rw [hLamEqBy_2, max_comm]
  · rw [hDim_4, max_comm]
  · rw [hLamEqBy_2, hDim_4, max_comm]

theorem equivIdentity_42 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN : CondSuccCondition D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = maxCoordinateValuation w v ∨ w (v 1) = maxCoordinateValuation w v) ∧
      CondSuccCondition D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∧
      pairedWronskianRatio D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = pairedWronskianRatio D w v := by
  have hs : v 0 + v 1 + (v 2 + v 3) = 0 := by
    have := hvImpl.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have h3Impl : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2 : w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w h3Impl
    have hv2Impl : -(v 0 + v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [hv2Impl] at this
  have hA : maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have s3Impl : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  have hp : ∀ (σ : Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [maxIdentityEq]; rfl
  have hn : pairedWronskianRatio D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio
    rw [hp, hp, s0, s1, s2, s3Impl, max_comm]
  have hb : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, unfoldProdCongrEq]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, s3Impl]
    rw [hb, Valuation.map_neg]; exact h1

theorem leAntisymmZeroLeLe_5 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold logLeNatAbs
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp hab
  have h2 : toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le

theorem powEqMul_70 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold logLeNatAbs
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl

theorem valueNeZero_580 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (hx : Arithmetic.LevelSeven.SubMatrixRelEqCases D x) : maxWronskianRatio D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.atTopAlgebraMap
  have hn : maxCoordinateValuation w x ≠ 0 := by
    intro h
    have h0 : w (x 0) ≤ maxCoordinateValuation w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp : pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold subringIdentity
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))

theorem maxBound_60 (e0 e1 : Γ) (pairIdentity f1 : Fin 4 → Γ) (he : e1 ≠ 0)
    (h : ∀ k, logLeNatAbs (max e0 (pairIdentity k)) = logLeNatAbs (max e1 (f1 k))) :
    logLeNatAbs (max e0 (Finset.univ.sup pairIdentity)) ≤ logLeNatAbs (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty pairIdentity
  rw [hk, h k]
  refine leAntisymmZeroLeLe_5 ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')

theorem maxIdentity_252 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (x : Fin 4 → F) (hx : Arithmetic.LevelSeven.SubMatrixRelEqCases D x) :
    logLeNatAbs (max (maxWronskianRatio D (S.w d) x) (Finset.univ.sup fun k => matrixIdentityEqToP D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k)) ^ 14) =
      logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound x) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (x ∘ Equiv.swap 0 k)) ^ 14) := by
  have hC : ∀ k, logLeNatAbs (max (maxWronskianRatio D (S.w d) x) (matrixIdentityEqToP D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound x) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := algebraMapIdentity_263 K F D S d (x ∘ Equiv.swap 0 k)
    rwa [unfoldProdCongrEq, unfoldProdCongrEq] at this
  have hd := valueNeZero_580 D (S.w d) x hx
  have h0 := valueNeZero_580 D S.finsuppStrictBound x hx
  have hM : ∀ (e : Γ) (f : Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [powEqMul_70 (hM _ _ hd), powEqMul_70 (hM _ _ h0)]
  congr 1
  exact le_antisymm (maxBound_60 _ _ _ _ h0 hC)
    (maxBound_60 _ _ _ _ hd fun k => (hC k).symm)

theorem maxIdentity_232 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN : CondSuccCondition D w v) (h3 : w (v 3) = maxCoordinateValuation w v) :
    max (maxWronskianRatio D w v) (maxNonnegative D w δ v) =
      max (maxWronskianRatio D w v) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := maxIdentity_274 D w δ hδ h2 v hvImpl hN h3
  have hE0 := maxBound_143 D w δ hδ h2 v hvImpl hN h3
  have hE1 := equivLeMax D w δ hδ h2 v hvImpl hN h3
  have hF := equivLeMax_2 D w δ hδ h2 v hvImpl
  have hEquivEqBy : matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2) ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show matrixIdentityEqToP D w δ (v ∘ ⇑(Equiv.swap (0 : Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact hE0
    · exact hE1
    · exact hEquivEqBy
    · exact hF.trans (max_le (le_max_left _ _) (max_le hE0 (max_le hE1 hEquivEqBy)))

end algebraMapIdentity_254

theorem algebraMapIdentity_254 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) (h0 : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (hN : CondSuccCondition D (S.w d) (toFunInvFun i u)) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u)) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  obtain ⟨h2InProof_3, memComplSingletonIff, -⟩ := powLeMax_20 K F D S d
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity hq0Impl
  have key : ∀ (x : Fin 4 → F) (π : Perm (Fin 4)), x = u ∘ π → Arithmetic.LevelSeven.SubMatrixRelEqCases D x →
      CondSuccCondition D (S.w d) x → S.w d (x 3) = maxCoordinateValuation (S.w d) x → pairedWronskianRatio D (S.w d) x ≠ 0 →
      logLeNatAbs (pairedWronskianRatio D (S.w d) x) = logLeNatAbs (maxWronskianRatio D (S.w d) x) →
      logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) x) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
    intro x π hAlgebraMapIdentity_100 hx isIntegralInProof_183 h3 hn hl
    rw [algebraMapIdentity_254.maxNonnegativeEqMax D (S.w d) (S.δ d) x hx isIntegralInProof_183 hn hl,
      algebraMapIdentity_254.maxIdentity_232 D (S.w d) (S.δ d) (S.ap d) h2 x hx isIntegralInProof_183 h3,
      algebraMapIdentity_254.maxIdentity_252 K F D S d x hx, ← hS0.2.1 π, ← hAlgebraMapIdentity_100, dEqAdd, dif_neg]
    rw [hAlgebraMapIdentity_100]
    exact algebraMapIdentity_254.notEquivSwap D S.finsuppStrictBound u h0 π
  have hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := algebraMapIdentity_254.arithmeticLevelSeven hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := algebraMapIdentity_254.nonnegativeDistinct K F D S d u hu i h0
  obtain ⟨-, -, h31, hMulEqMulNonneg_5, hEquivIdentity_27⟩ := algebraMapIdentity_254.equivIdentity_42 D (S.w d) (toFunInvFun i u) hvImpl hN
  rcases h31 with h3 | h1
  · exact key (toFunInvFun i u) (Equiv.swap 1 i.succ) rfl hvImpl hN h3 hn hl
  · have hShapeEqMulPow := algebraMapIdentity_254.arithmeticLevelSeven hvImpl (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have hCNeAdd := hS K F D _ hvImpl (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hq d)
    have hMapMax_2 := hS K F D _ hShapeEqMulPow (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hq d)
    have subringInProof_506 : maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) =
        maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
      rw [← hMapMax_2.2.2 hMulEqMulNonneg_5.1, hCNeAdd.2.1, hCNeAdd.2.2 hN.1]
    rw [← subringInProof_506]
    refine key _ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl hShapeEqMulPow hMulEqMulNonneg_5 ?_
      (by rwa [hEquivIdentity_27]) (by rw [hEquivIdentity_27, algebraMapIdentity_254.unfoldProdCongrEq]; exact hl)
    rw [algebraMapIdentity_254.maxIdentityEq]
    have hEqInProof_48 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (toFunInvFun i u ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3)) = _
    rw [hEqInProof_48]
    exact h1

theorem ofLexIdentity_10 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]

theorem mulEqAdd_152 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, ofLexIdentity_10, ofLexIdentity_10, ofLexIdentity_10]
  rfl

theorem leAntisymmZeroLeLe_7 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [ofLexIdentity_10, ofLexIdentity_10]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem aLeB_33 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hPrimrecSuccEqZero_4 : primrecSucc a = 0) (hobImpl : primrecSucc b = 0)
    (h : logLeNatAbs a ≤ logLeNatAbs b) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hPrimrecSuccEqZero_4 hobImpl
  rw [ofLexIdentity_10, ofLexIdentity_10] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hPrimrecSuccEqZero_4, hobImpl]⟩

theorem valueEqZero_1094 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_10]
  rfl

theorem powEqMul_43 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_1094]
  | succ n ih =>
    rw [pow_succ, mulEqAdd_152 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem subIdentity_279 {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = - logLeNatAbs a := by
  have h := mulEqAdd_152 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := valueEqZero_1094
  linarith

theorem maxIdentity_150 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (max a b) = max (logLeNatAbs a) (logLeNatAbs b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (leAntisymmZeroLeLe_7 ha h)]
  · rw [max_eq_left h, max_eq_left (leAntisymmZeroLeLe_7 hb h)]

theorem mulIdentity_881 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a')
    (h' : (b = 0 ↔ b' = 0) ∧ logLeNatAbs b = logLeNatAbs b') :
    (a * b = 0 ↔ a' * b' = 0) ∧ logLeNatAbs (a * b) = logLeNatAbs (a' * b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [mulEqAdd_152 ha hb, mulEqAdd_152 ha' hb', h.2, h'.2]

theorem iffHaSubIdentity {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ logLeNatAbs a⁻¹ = logLeNatAbs a'⁻¹ := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [subIdentity_279 ha, subIdentity_279 ha', h.2]

theorem powIdentity_832 {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a') (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ logLeNatAbs (a ^ n) = logLeNatAbs (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact mulIdentity_881 ih h

theorem maxIdentity_236 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a')
    (h' : (b = 0 ↔ b' = 0) ∧ logLeNatAbs b = logLeNatAbs b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ logLeNatAbs (max a b) = logLeNatAbs (max a' b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm : max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [maxIdentity_150 ha hb, maxIdentity_150 ha' hb', h.2, h'.2]

theorem supIdentity_33 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ f' i = 0) ∧ logLeNatAbs (f i) = logLeNatAbs (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxIdentity_236 (h a) ih

def mapMax_8 {F : Type} [Field F] (δ : F → F) (g : F) : F := δ g / (2 * g)

def subringIdentity_36 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : F :=
  (mapMax_8 δ x - mapMax_8 δ c) * (subringIdentity D y - subringIdentity D c) -
    (mapMax_8 δ y - mapMax_8 δ c) * (subringIdentity D x - subringIdentity D c)

def mapMax_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (γ : Γ) : Γ :=
  w (∏ i, u i) * γ ^ 7 / maxCoordinateValuation w u ^ 4

theorem monotoneInProof_64 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    Monotone (mapMax_3 w u) := by
  intro a b h
  unfold mapMax_3
  gcongr
  exact zero_le

theorem subringIdentityIdentity_214 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    jjImpl D δ g h = mapMax_8 δ g * subringIdentity D h - mapMax_8 δ h * subringIdentity D g := by
  unfold jjImpl symbol subringIdentity mapMax_8
  field_simp

theorem subringIdentityIdentity_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) : subringIdentity D (x / c) = subringIdentity D x - subringIdentity D c := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem mulLeOne_13 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (mapMax_8 δ (g * h) - mapMax_8 δ g - mapMax_8 δ h) ≤ 1 := by
  have e : mapMax_8 δ (g * h) - mapMax_8 δ g - mapMax_8 δ h =
      (δ (g * h) - g * δ h - h * δ g) / (2 * (g * h)) := by
    unfold mapMax_8
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos : w 2 * (w g * w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm

theorem oneBound_367 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) : w (mapMax_8 δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold mapMax_8
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm

theorem subLeOne_8 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) :
    w (mapMax_8 δ (x / c) - (mapMax_8 δ x - mapMax_8 δ c)) ≤ 1 := by
  have h1 := mulLeOne_13 w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := mulLeOne_13 w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := oneBound_367 w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e : mapMax_8 δ (x / c) - (mapMax_8 δ x - mapMax_8 δ c) =
      (mapMax_8 δ (x * c⁻¹) - mapMax_8 δ x - mapMax_8 δ c⁻¹) -
        (mapMax_8 δ 1 - mapMax_8 δ c - mapMax_8 δ c⁻¹) + mapMax_8 δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4

theorem subringIdentityLeMax_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x y c : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    w (jjImpl D δ (x / c) (y / c) - subringIdentity_36 D δ x y c) ≤
      max (w (subringIdentity D (x / c))) (w (subringIdentity D (y / c))) := by
  have e : jjImpl D δ (x / c) (y / c) - subringIdentity_36 D δ x y c =
      (mapMax_8 δ (x / c) - (mapMax_8 δ x - mapMax_8 δ c)) * subringIdentity D (y / c) -
        (mapMax_8 δ (y / c) - (mapMax_8 δ y - mapMax_8 δ c)) * subringIdentity D (x / c) := by
    rw [subringIdentityIdentity_214 D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), subringIdentity_36,
      subringIdentityIdentity_106 D hx hc, subringIdentityIdentity_106 D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1 * w (subringIdentity D (y / c)) := mul_le_mul_left (subLeOne_8 w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1 * w (subringIdentity D (x / c)) := mul_le_mul_left (subLeOne_8 w δ hδ h2 hy hc) _
      _ = _ := one_mul _

theorem arithmeticLevelSeven_26 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldLeAntisymmEq_49 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem unfoldLeAntisymmEq_45 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [unfoldLeAntisymmEq_49]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem leSupMemUnivLe_6 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem aLeMax_2 {a b c e : Γ} (h1 : a ≤ max b e) (h2 : b ≤ max c e) : a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem maxBound_102 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {γ α m e : Γ}
    (h : γ ≤ max α m) (hm : mapMax_3 w u m ≤ e) :
    mapMax_3 w u γ ≤ max (mapMax_3 w u α) e := by
  refine (monotoneInProof_64 w u h).trans ?_
  rw [(monotoneInProof_64 w u).map_max]
  exact max_le_max le_rfl hm

theorem subringIdentityBound_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) {x y : Fin 4} (hxy : x ≠ y) :
    mapMax_3 w u (w (subringIdentity D (u x / u y))) ≤ maxWronskianRatio D w u := by
  have hN : maxCoordinateValuation w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ leSupMemUnivLe_6 w u 0) zero_le))
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have hrestImpl : w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ maxCoordinateValuation w u ^ 2 := by
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => leSupMemUnivLe_6 w u i
  have hprodImpl : ∏ i, u i = u x * (u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4 : maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2 := by rw [← pow_add]
  calc mapMax_3 w u (w (subringIdentity D (u x / u y)))
      ≤ w (u x) * w (u y) * w (subringIdentity D (u x / u y)) ^ 7 * maxCoordinateValuation w u ^ 2 / (maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2) := by
        unfold mapMax_3
        rw [hprodImpl, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x) * (w (u y) * w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (subringIdentity D (u x / u y)) ^ 7
            ≤ w (u x) * (w (u y) * maxCoordinateValuation w u ^ 2) * w (subringIdentity D (u x / u y)) ^ 7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right hrestImpl _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ maxWronskianRatio D w u :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))

theorem unfoldMapMulEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ σ) =
      mapMax_3 w u (w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold matrixIdentityEqToP mapMax_3
  rw [unfoldLeAntisymmEq_49, map_mul, map_pow]
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl

theorem maxBound_84 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) {x y c : Fin 4} (hxc : x ≠ c) (hyc : y ≠ c) :
    mapMax_3 w u (w (jjImpl D δ (u x / u c) (u y / u c))) ≤
        max (mapMax_3 w u (w (subringIdentity_36 D δ (u x) (u y) (u c)))) (maxWronskianRatio D w u) ∧
      mapMax_3 w u (w (subringIdentity_36 D δ (u x) (u y) (u c))) ≤
        max (mapMax_3 w u (w (jjImpl D δ (u x / u c) (u y / u c)))) (maxWronskianRatio D w u) := by
  have h := subringIdentityLeMax_16 D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm : mapMax_3 w u (max (w (subringIdentity D (u x / u c))) (w (subringIdentity D (u y / u c)))) ≤ maxWronskianRatio D w u := by
    rw [(monotoneInProof_64 w u).map_max]
    exact max_le (subringIdentityBound_12 D w u hu hxc) (subringIdentityBound_12 D w u hu hyc)
  constructor
  · refine maxBound_102 w u ?_ hm
    have e : jjImpl D δ (u x / u c) (u y / u c) = subringIdentity_36 D δ (u x) (u y) (u c) +
        (jjImpl D δ (u x / u c) (u y / u c) - subringIdentity_36 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine maxBound_102 w u ?_ hm
    have e : subringIdentity_36 D δ (u x) (u y) (u c) = jjImpl D δ (u x / u c) (u y / u c) -
        (jjImpl D δ (u x / u c) (u y / u c) - subringIdentity_36 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)

theorem subringIdentityLeMax_12 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : CenterInvariant) (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w : Valuation F Γ) (δ q : F → F) (hOneStrictBound_8 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h2 : (2 : F) ≠ 0) (σ : Perm (Fin 4)) {a e c : Fin 4} (ha : σ 0 = a) (h1 : σ 1 = 0)
    (he : σ 2 = e) (hc : σ 3 = c) (hu0 : w (u 0) = maxCoordinateValuation w u) (huc : w (u c) = maxCoordinateValuation w u) :
    mapMax_3 w u (w (subringIdentity_36 D δ (u 0) (u e) (u c))) ≤
      max (mapMax_3 w u (w (subringIdentity_36 D δ (u a) (u e) (u c)))) (maxWronskianRatio D w u) := by
  have hc3 : w ((u ∘ σ) 3) = maxCoordinateValuation w (u ∘ σ) := by
    rw [unfoldLeAntisymmEq_49]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (arithmeticLevelSeven_26 hu σ) w δ q hOneStrictBound_8 hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have hNeInProof := hu.ne
  have hac : a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have qIdentity : e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have rangeCondition_9 : (0 : Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := subringIdentityLeMax_16 D w δ hδ h2 (hNeInProof 0) (hNeInProof e) (hNeInProof c)
  have hB := subringIdentityLeMax_16 D w δ hδ h2 (hNeInProof a) (hNeInProof e) (hNeInProof c)
  have e1 : u 0 * subringIdentity_36 D δ (u 0) (u e) (u c) =
      (u 0 * jjImpl D δ (u 0 / u c) (u e / u c) + u a * jjImpl D δ (u a / u c) (u e / u c)) -
        u a * subringIdentity_36 D δ (u a) (u e) (u c) -
        u a * (jjImpl D δ (u a / u c) (u e / u c) - subringIdentity_36 D δ (u a) (u e) (u c)) -
        u 0 * (jjImpl D δ (u 0 / u c) (u e / u c) - subringIdentity_36 D δ (u 0) (u e) (u c)) := by ring
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (hNeInProof 0)
  have charZeroSubEqZero : w (u a) ≤ maxCoordinateValuation w u := leSupMemUnivLe_6 w u a
  have key : maxCoordinateValuation w u * w (subringIdentity_36 D δ (u 0) (u e) (u c)) ≤
      maxCoordinateValuation w u * max (w (subringIdentity_36 D δ (u a) (u e) (u c)))
        (max (max (w (subringIdentity D (u 0 / u c))) (w (subringIdentity D (u e / u c)))) (w (subringIdentity D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left charZeroSubEqZero _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left charZeroSubEqZero _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have keyImpl := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine maxBound_102 w u keyImpl ?_
  rw [(monotoneInProof_64 w u).map_max, (monotoneInProof_64 w u).map_max]
  exact max_le (max_le (subringIdentityBound_12 D w u hNeInProof rangeCondition_9) (subringIdentityBound_12 D w u hNeInProof qIdentity))
    (subringIdentityBound_12 D w u hNeInProof hac)

theorem subringIdentityIdentity_131 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : subringIdentity_36 D δ y c x = subringIdentity_36 D δ x y c := by
  unfold subringIdentity_36; ring

theorem cDistinct_27 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hu0 : w (u 0) = maxCoordinateValuation w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = maxCoordinateValuation w u := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ c, c ≠ 0 → w (u c) < maxCoordinateValuation w u :=
    fun c hc => lt_of_le_of_ne (leSupMemUnivLe_6 w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
  have h' : w (u 0) < maxCoordinateValuation w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0

theorem eBound_16 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {e : Γ}
    {P X Y Z : F} (h : P = X + Y + Z) (hP : mapMax_3 w u (w P) ≤ e)
    (hX : mapMax_3 w u (w X) ≤ e) (hY : mapMax_3 w u (w Y) ≤ e) :
    mapMax_3 w u (w Z) ≤ e := by
  have ez : Z = P - X - Y := by rw [h]; ring
  have hw : w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [ez]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (monotoneInProof_64 w u hw).trans ?_
  rw [(monotoneInProof_64 w u).map_max, (monotoneInProof_64 w u).map_max]
  exact max_le (max_le hP hX) hY

theorem subringIdentityLeMax_19 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : CenterInvariant) (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w : Valuation F Γ) (δ q : F → F) (hOneStrictBound_8 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = maxCoordinateValuation w u) :
    mapMax_3 w u (w (subringIdentity_36 D δ (u 0) (u 2) (u 3))) ≤
        max (mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) ∧
      mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 0) (u 3))) ≤
        max (mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) ∧
      mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 2) (u 0))) ≤
        max (mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) := by
  have hsum : subringIdentity_36 D δ (u 1) (u 2) (u 3) = subringIdentity_36 D δ (u 0) (u 2) (u 3) +
      subringIdentity_36 D δ (u 1) (u 0) (u 3) + subringIdentity_36 D δ (u 1) (u 2) (u 0) := by
    unfold subringIdentity_36; ring
  have hP : mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 2) (u 3))) ≤
      max (mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := cDistinct_27 w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have k2Impl := subringIdentityLeMax_12 hK D u hu w δ q hOneStrictBound_8 hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have k3 := subringIdentityLeMax_12 hK D u hu w δ q hOneStrictBound_8 hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1 : subringIdentity_36 D δ (u 0) (u 3) (u 1) = subringIdentity_36 D δ (u 1) (u 0) (u 3) := by
      unfold subringIdentity_36; ring
    have e2 : subringIdentity_36 D δ (u 2) (u 3) (u 1) = subringIdentity_36 D δ (u 1) (u 2) (u 3) := by
      unfold subringIdentity_36; ring
    have e3Impl : subringIdentity_36 D δ (u 0) (u 2) (u 1) = - subringIdentity_36 D δ (u 1) (u 2) (u 0) := by
      unfold subringIdentity_36; ring
    have e4 : subringIdentity_36 D δ (u 3) (u 2) (u 1) = - subringIdentity_36 D δ (u 1) (u 2) (u 3) := by
      unfold subringIdentity_36; ring
    rw [e1, e2] at k2Impl
    rw [e3Impl, e4] at k3
    simp only [Valuation.map_neg] at k3
    exact ⟨eBound_16 w u (by linear_combination hsum) hP k2Impl k3, k2Impl, k3⟩
  · have k1Impl := subringIdentityLeMax_12 hK D u hu w δ q hOneStrictBound_8 hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have k3 := subringIdentityLeMax_12 hK D u hu w δ q hOneStrictBound_8 hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1 : subringIdentity_36 D δ (u 0) (u 3) (u 2) = - subringIdentity_36 D δ (u 0) (u 2) (u 3) := by
      unfold subringIdentity_36; ring
    have e2 : subringIdentity_36 D δ (u 1) (u 3) (u 2) = - subringIdentity_36 D δ (u 1) (u 2) (u 3) := by
      unfold subringIdentity_36; ring
    have e3Impl : subringIdentity_36 D δ (u 0) (u 1) (u 2) = subringIdentity_36 D δ (u 1) (u 2) (u 0) := by
      unfold subringIdentity_36; ring
    have e4 : subringIdentity_36 D δ (u 3) (u 1) (u 2) = subringIdentity_36 D δ (u 1) (u 2) (u 3) := by
      unfold subringIdentity_36; ring
    rw [e1, e2] at k1Impl
    rw [e3Impl, e4] at k3
    simp only [Valuation.map_neg] at k1Impl
    exact ⟨k1Impl, eBound_16 w u (by linear_combination hsum) hP k1Impl k3, k3⟩
  · have k1Impl := subringIdentityLeMax_12 hK D u hu w δ q hOneStrictBound_8 hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have k2Impl := subringIdentityLeMax_12 hK D u hu w δ q hOneStrictBound_8 hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1 : subringIdentity_36 D δ (u 0) (u 1) (u 3) = - subringIdentity_36 D δ (u 1) (u 0) (u 3) := by
      unfold subringIdentity_36; ring
    have e2 : subringIdentity_36 D δ (u 2) (u 1) (u 3) = - subringIdentity_36 D δ (u 1) (u 2) (u 3) := by
      unfold subringIdentity_36; ring
    rw [e1, e2] at k2Impl
    simp only [Valuation.map_neg] at k2Impl
    exact ⟨k1Impl, k2Impl, eBound_16 w u (by linear_combination hsum) hP k1Impl k2Impl⟩

theorem maxIdentity_193 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK : CenterInvariant) (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w : Valuation F Γ) (δ q : F → F) (hOneStrictBound_8 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = maxCoordinateValuation w u) (i : Fin 3) :
    max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) =
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (toFunInvFun i u)) := by
  obtain ⟨p1, p2, p3Impl⟩ := subringIdentityLeMax_19 hK D u hu w δ q hOneStrictBound_8 hδ hq h2 hu0
  have hNeInProof := hu.ne
  set B := mapMax_3 w u (w (subringIdentity_36 D δ (u 1) (u 2) (u 3))) with hBdefImpl
  set E := maxWronskianRatio D w u
  have hJImpl : matrixIdentityEqToP D w δ (toFunInvFun i u) ≤ max B E ∧ B ≤ max (matrixIdentityEqToP D w δ (toFunInvFun i u)) E := by
    have ht : toFunInvFun i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, unfoldMapMulEq]
    fin_cases i
    · have e1 : (Equiv.swap (1 : Fin 4) 1) 1 = 1 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 1) 2 = 2 := rfl
      have e3Impl : (Equiv.swap (1 : Fin 4) 1) 3 = 3 := rfl
      show mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (1 : Fin 4) 1) 1) /
          u ((Equiv.swap (1 : Fin 4) 1) 3))
        (u ((Equiv.swap (1 : Fin 4) 1) 2) / u ((Equiv.swap (1 : Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, e3Impl]
      have := maxBound_84 D w δ hδ h2 u hNeInProof (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := rfl
      have e3Impl : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := rfl
      show mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (1 : Fin 4) 2) 1) /
          u ((Equiv.swap (1 : Fin 4) 2) 3))
        (u ((Equiv.swap (1 : Fin 4) 2) 2) / u ((Equiv.swap (1 : Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, e3Impl]
      have := maxBound_84 D w δ hδ h2 u hNeInProof (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e : subringIdentity_36 D δ (u 2) (u 1) (u 3) = - subringIdentity_36 D δ (u 1) (u 2) (u 3) := by
        unfold subringIdentity_36; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := rfl
      have e3Impl : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := rfl
      show mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (1 : Fin 4) 3) 1) /
          u ((Equiv.swap (1 : Fin 4) 3) 3))
        (u ((Equiv.swap (1 : Fin 4) 3) 2) / u ((Equiv.swap (1 : Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, e3Impl]
      have := maxBound_84 D w δ hδ h2 u hNeInProof (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e : subringIdentity_36 D δ (u 3) (u 2) (u 1) = - subringIdentity_36 D δ (u 1) (u 2) (u 3) := by
        unfold subringIdentity_36; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT : ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [unfoldMapMulEq]
    fin_cases k
    · have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
      have e3Impl : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
      show mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
          u ((Equiv.swap (0 : Fin 4) 0) 3))
        (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, e3Impl]
      exact (maxBound_84 D w δ hδ h2 u hNeInProof (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := rfl
      have e3Impl : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := rfl
      show mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (0 : Fin 4) 1) 1) /
          u ((Equiv.swap (0 : Fin 4) 1) 3))
        (u ((Equiv.swap (0 : Fin 4) 1) 2) / u ((Equiv.swap (0 : Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, e3Impl]
      exact aLeMax_2
        (maxBound_84 D w δ hδ h2 u hNeInProof (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := rfl
      have e3Impl : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := rfl
      show mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (0 : Fin 4) 2) 1) /
          u ((Equiv.swap (0 : Fin 4) 2) 3))
        (u ((Equiv.swap (0 : Fin 4) 2) 2) / u ((Equiv.swap (0 : Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, e3Impl]
      exact aLeMax_2
        (maxBound_84 D w δ hδ h2 u hNeInProof (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := rfl
      have e3Impl : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := rfl
      show mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (0 : Fin 4) 3) 1) /
          u ((Equiv.swap (0 : Fin 4) 3) 3))
        (u ((Equiv.swap (0 : Fin 4) 3) 2) / u ((Equiv.swap (0 : Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, e3Impl]
      exact aLeMax_2
        (maxBound_84 D w δ hδ h2 u hNeInProof (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 p3Impl
  have hT0Impl : B ≤ max (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [unfoldMapMulEq]
    have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
    have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
    have e3Impl : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (mapMax_3 w u (w (jjImpl D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
        u ((Equiv.swap (0 : Fin 4) 0) 3))
      (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3))))) E
    rw [e1, e2, e3Impl]
    exact (maxBound_84 D w δ hδ h2 u hNeInProof (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact aLeMax_2 (hT k) hJImpl.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := aLeMax_2 hJImpl.1 hT0Impl
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))

theorem iffDivEqMulInvMulIdentity_2 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a')
    (h' : (b = 0 ↔ b' = 0) ∧ logLeNatAbs b = logLeNatAbs b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ logLeNatAbs (a / b) = logLeNatAbs (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mulIdentity_881 h (iffHaSubIdentity h')

theorem iffMapEqZeroSize {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    (S.w d g = 0 ↔ S.finsuppStrictBound g = 0) ∧ logLeNatAbs (S.w d g) = logLeNatAbs (S.finsuppStrictBound g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem nonnegativeIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    ((maxWronskianRatio D (S.w d) u = 0 ↔ maxWronskianRatio D S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxWronskianRatio D (S.w d) u) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound u)) ∧
      ((pairedWronskianRatio D (S.w d) u = 0 ↔ pairedWronskianRatio D S.finsuppStrictBound u = 0) ∧ logLeNatAbs (pairedWronskianRatio D (S.w d) u) = logLeNatAbs (pairedWronskianRatio D S.finsuppStrictBound u)) := by
  have hA : (maxCoordinateValuation (S.w d) u = 0 ↔ maxCoordinateValuation S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxCoordinateValuation (S.w d) u) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound u) :=
    supIdentity_33 _ _ _ fun i => iffMapEqZeroSize S d (u i)
  have hp : ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.finsuppStrictBound u i j = 0) ∧
      logLeNatAbs (pp D (S.w d) u i j) = logLeNatAbs (pp D S.finsuppStrictBound u i j) := by
    intro i j
    unfold pp
    exact iffDivEqMulInvMulIdentity_2 (iffMapEqZeroSize S d _) (powIdentity_832 hA 2)
  unfold maxWronskianRatio pairedWronskianRatio
  exact ⟨supIdentity_33 _ _ _ fun c => hp c.1 c.2, maxIdentity_236 (hp 0 1) (hp 2 3)⟩

theorem nonnegativeBound_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : pairedWronskianRatio D w u ≤ maxWronskianRatio D w u := by
  unfold pairedWronskianRatio
  exact max_le
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))

theorem valueNeZero_502 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) : maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.atTopAlgebraMap
  have hNeInProof := hu.ne
  have hN : maxCoordinateValuation w u ≠ 0 := fun h => hNeInProof 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ leSupMemUnivLe_6 w u 0) zero_le))
  intro h
  have hle : pp D w u a b ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0 : pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom : subringIdentity D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (hNeInProof a) (hNeInProof b))
    exact mul_ne_zero (mul_ne_zero (hNeInProof a) (hNeInProof b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1

theorem maxNonnegativeIdentity_10 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) (h0 : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (hN : ¬ CondSuccCondition D (S.w d) (toFunInvFun i u))
    (hd : S.w d (toFunInvFun i u 0) = maxCoordinateValuation (S.w d) (toFunInvFun i u)) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u)) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hK : CenterInvariant := hA.2.2.1
  have hNeInProof := hu.ne
  have hSmallIdentity_10 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hv0Impl : toFunInvFun i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hEquivIdentity_6 : ∀ w : Valuation F Γ, maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u :=
    fun w => unfoldLeAntisymmEq_45 D w u _
  have hEquivIdentity_9 : ∀ w : Valuation F Γ, maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := fun w => unfoldLeAntisymmEq_49 w u _
  have hd' : S.w d (u 0) = maxCoordinateValuation (S.w d) u := by rw [← hEquivIdentity_9, ← hd, hv0Impl]
  have hu0 : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := by
    apply le_antisymm (leSupMemUnivLe_6 _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj : S.w d (u j) ≤ S.w d (u 0) := (leSupMemUnivLe_6 _ u j).trans hd'.ge
    have hl := leAntisymmZeroLeLe_7 ((_root_.map_ne_zero _).mpr (hNeInProof j)) hj
    rw [S.size, S.size] at hl
    exact aLeB_33 ((_root_.map_ne_zero _).mpr (hNeInProof j))
      ((_root_.map_ne_zero _).mpr (hNeInProof 0))
      (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _) hl
  have hP := maxIdentity_193 hK D u hu S.finsuppStrictBound S.δ0 q0 hSmallIdentity_10 S.subgroupEquivIdentity hq0Impl h2 hu0 i
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u =
      max (maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u)) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (toFunInvFun i u)) ^ 14 := by
    unfold dEqAdd
    rw [dif_neg h0, hP, hEquivIdentity_6]
  have hsvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := arithmeticLevelSeven_26 hu _
  have hE0 : maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) ≠ 0 := valueNeZero_502 D S.finsuppStrictBound _ hsvImpl
  have hNonnegativeNeDivNeZero : pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) = maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
    refine le_antisymm (nonnegativeBound_13 D _ _) ?_
    rw [hEquivIdentity_6]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨hOneLeMul_5, hNe⟩ := nonnegativeIdentity_7 D S d (toFunInvFun i u)
  have detFinThree_13 : maxWronskianRatio D (S.w d) (toFunInvFun i u) ≠ 0 := fun h => hE0 (hOneLeMul_5.1.mp h)
  have hNdImpl : pairedWronskianRatio D (S.w d) (toFunInvFun i u) ≠ 0 := fun h => hE0 (hNonnegativeNeDivNeZero ▸ hNe.1.mp h)
  have hSizeIdentity_2 : logLeNatAbs (pairedWronskianRatio D (S.w d) (toFunInvFun i u)) = logLeNatAbs (maxWronskianRatio D (S.w d) (toFunInvFun i u)) := by
    rw [hNe.2, hOneLeMul_5.2, hNonnegativeNeDivNeZero]
  have hC := algebraMapIdentity_263 K F D S d (toFunInvFun i u)
  have hjs : maxNonnegative D (S.w d) (S.δ d) (toFunInvFun i u) = matrixIdentityEqToP D (S.w d) (S.δ d) (toFunInvFun i u) := by
    unfold maxNonnegative
    rw [if_neg hN, if_pos hd]
  set v := toFunInvFun i u with hvdef
  set E := maxWronskianRatio D (S.w d) v with hBallIdentity_2
  set J := matrixIdentityEqToP D (S.w d) (S.δ d) v with hJdef
  set M := max E J with hMdefImpl
  set s := smallerPairValuationRatio (S.w d) v with hsdef
  have aevalInProof_81 : maxCoordinateValuation (S.w d) v ≠ 0 := by
    rw [hEquivIdentity_9, ← hd']; exact (_root_.map_ne_zero _).mpr (hNeInProof 0)
  have hs1 : s ≤ 1 := by
    rw [hsdef, smallerPairValuationRatio, div_le_one₀ (zero_lt_iff.mpr aevalInProof_81)]
    exact min_le_left _ _ |>.trans (max_le (leSupMemUnivLe_6 _ v 0) (leSupMemUnivLe_6 _ v 1))
  have hs0 : s ≠ 0 := by
    rw [hsdef, smallerPairValuationRatio]
    refine div_ne_zero ?_ aevalInProof_81
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (hsvImpl.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (hsvImpl.ne 2)))
  have hx : S.w d (v 0 + v 1) / maxCoordinateValuation (S.w d) v ≤ s := by
    rw [hsdef, smallerPairValuationRatio]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := hsvImpl.eq
    rw [Fin.sum_univ_four] at hs
    have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have coreInProof_94 : E ≤ M := le_max_left _ _
  have argumentInProof_8 : J ≤ M := le_max_right _ _
  have hupImpl : maxNonnegative_2 D (S.w d) (S.δ d) v ≤ M ^ 14 := by
    unfold maxNonnegative_2
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (maxWronskianRatio D (S.w d) v * pairedWronskianRatio D (S.w d) v) ^ 7 ≤ (M * M) ^ 7 :=
            pow_le_pow_left' (mul_le_mul' coreInProof_94 ((nonnegativeBound_13 D _ v).trans coreInProof_94)) 7
        _ = M ^ 14 := by rw [← pow_two, ← pow_mul]
    · have h1 : (S.w d (v 0 + v 1) / maxCoordinateValuation (S.w d) v) ^ 7 ≤ s ^ 5 := by
        calc (S.w d (v 0 + v 1) / maxCoordinateValuation (S.w d) v) ^ 7 ≤ s ^ 7 := pow_le_pow_left' hx 7
          _ = s ^ 5 * s ^ 2 := by rw [← pow_add]
          _ ≤ s ^ 5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0 + v 1) / maxCoordinateValuation (S.w d) v) ^ 7 * E ^ 2 / s ^ 5 ≤ M ^ 2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M ^ 2)]
        exact mul_le_mul' h1 (pow_le_pow_left' coreInProof_94 2)
      calc ((S.w d (v 0 + v 1) / maxCoordinateValuation (S.w d) v) ^ 7 * maxWronskianRatio D (S.w d) v ^ 2 / s ^ 5) ^ 7
          ≤ (M ^ 2) ^ 7 := pow_le_pow_left' h2' 7
        _ = M ^ 14 := by rw [← pow_mul]
    · calc (s * maxWronskianRatio D (S.w d) v) ^ 6 * J ^ 8 ≤ M ^ 6 * M ^ 8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans coreInProof_94) 6)
              (pow_le_pow_left' argumentInProof_8 8)
        _ = M ^ 14 := by rw [← pow_add]
    · exact pow_le_pow_left' argumentInProof_8 14
  have hBaseIdentity_5 : (E * pairedWronskianRatio D (S.w d) v) ^ 7 ≤ maxNonnegative_2 D (S.w d) (S.δ d) v := by
    unfold maxNonnegative_2
    exact le_max_of_le_left (le_max_left _ _)
  have hRangeOrderOf : J ^ 14 ≤ maxNonnegative_2 D (S.w d) (S.δ d) v := by
    unfold maxNonnegative_2
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have primesInProof_23 : E * pairedWronskianRatio D (S.w d) v ≠ 0 := mul_ne_zero detFinThree_13 hNdImpl
  have hz0Impl : maxNonnegative_2 D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 primesInProof_23 (le_antisymm (h ▸ hBaseIdentity_5) zero_le)
  have hM0Impl : M ≠ 0 := fun h => detFinThree_13 (le_antisymm (h ▸ coreInProof_94) zero_le)
  have hMaxIdentity_8 : logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) v) = 14 * logLeNatAbs M := by
    have hu1 := leAntisymmZeroLeLe_7 hz0Impl hupImpl
    have hl1Impl := leAntisymmZeroLeLe_7 (pow_ne_zero 7 primesInProof_23) hBaseIdentity_5
    rw [powEqMul_43 hM0Impl] at hu1
    rw [powEqMul_43 primesInProof_23, mulEqAdd_152 detFinThree_13 hNdImpl, hSizeIdentity_2] at hl1Impl
    push_cast at hu1 hl1Impl
    by_cases hJImpl : J = 0
    · have coeApply : M = E := by rw [hMdefImpl, hJImpl]; exact max_eq_left zero_le
      rw [coeApply] at hu1 ⊢
      linarith
    · have hl2Impl := leAntisymmZeroLeLe_7 (pow_ne_zero 14 hJImpl) hRangeOrderOf
      rw [powEqMul_43 hJImpl] at hl2Impl
      push_cast at hl2Impl
      rw [hMdefImpl, maxIdentity_150 detFinThree_13 hJImpl] at hu1 ⊢
      rcases le_total (logLeNatAbs E) (logLeNatAbs J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have hMaxEqLeMaxRight_2 : max (maxWronskianRatio D S.finsuppStrictBound v) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v) ≠ 0 := fun h =>
    hE0 (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [hMaxIdentity_8, hCardLeR, powEqMul_43 hMaxEqLeMaxRight_2, ← hC]
  push_cast
  ring


def multiplicativeOfAdd_5 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def mapMax_2 (γ : Γ) : Γ := if γ = 0 then 0 else multiplicativeOfAdd_5 (logLeNatAbs γ)

theorem ofLexIdentity_9 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_7 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]

theorem rIdentity_23 (r : ℝ) : logLeNatAbs (multiplicativeOfAdd_5 r) = r := by
  simp [multiplicativeOfAdd_5, ofLexIdentity_9]

theorem valueNeZero_618 (r : ℝ) : multiplicativeOfAdd_5 r ≠ 0 := by
  simp [multiplicativeOfAdd_5]

theorem addEqMul_79 (r s : ℝ) :
    multiplicativeOfAdd_5 (r + s) = multiplicativeOfAdd_5 r * multiplicativeOfAdd_5 s := by
  simp only [multiplicativeOfAdd_5, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem withZeroCoeLeCoeLe_4 {r s : ℝ} (h : r ≤ s) : multiplicativeOfAdd_5 r ≤ multiplicativeOfAdd_5 s := by
  simp only [multiplicativeOfAdd_5, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl

theorem mulEqAdd_83 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [ofLexIdentity_9, toAdd_mul]
  rfl

theorem ltOfLtOfLeZeroLtIffLe_2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [ofLexIdentity_9]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem aIdentity_156 {a : Γ} (ha : a ≠ 0) (h0 : primrecSucc a = 0) : a = multiplicativeOfAdd_5 (logLeNatAbs a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [primrecSuccEqOfLex_7] at h0
  simp only [multiplicativeOfAdd_5, ofLexIdentity_9, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega

theorem mapMaxEqZero : mapMax_2 0 = 0 := by simp [mapMax_2]

theorem mapMaxIdentity {a : Γ} (ha : a ≠ 0) : mapMax_2 a = multiplicativeOfAdd_5 (logLeNatAbs a) := by
  simp [mapMax_2, ha]

theorem mapMaxIdentity_6 (a : Γ) : logLeNatAbs (mapMax_2 a) = logLeNatAbs a := by
  by_cases ha : a = 0
  · simp [ha, mapMaxEqZero]
  · rw [mapMaxIdentity ha, rIdentity_23]

theorem aIdentity_121 {a : Γ} (h0 : primrecSucc a = 0) : mapMax_2 a = a := by
  by_cases ha : a = 0
  · simp [ha, mapMaxEqZero]
  · rw [mapMaxIdentity ha, ← aIdentity_156 ha h0]

def toFunMapZero_7 : Γ →*₀ Γ where
  toFun := mapMax_2
  map_zero' := mapMaxEqZero
  map_one' := by
    rw [mapMaxIdentity one_ne_zero]
    have : logLeNatAbs (1 : Γ) = 0 := by
      have h := mulEqAdd_83 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, mapMaxEqZero]
    by_cases hb : b = 0
    · simp [hb, mapMaxEqZero]
    rw [mapMaxIdentity ha, mapMaxIdentity hb, mapMaxIdentity (mul_ne_zero ha hb),
      mulEqAdd_83 ha hb, addEqMul_79]

theorem mapMaxIdentity_7 (a : Γ) : toFunMapZero_7 a = mapMax_2 a := rfl

theorem monotoneInProof_68 : Monotone mapMax_2 := by
  intro a b h
  by_cases ha : a = 0
  · simp [ha, mapMaxEqZero]
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [mapMaxIdentity ha, mapMaxIdentity hb]
  exact withZeroCoeLeCoeLe_4 (ltOfLtOfLeZeroLtIffLe_2 ha h)

theorem maxIdentity_178 (a b : Γ) :
    mapMax_2 (max a b) = max (mapMax_2 a) (mapMax_2 b) :=
  monotoneInProof_68.map_max

theorem minIdentity_21 (a b : Γ) :
    mapMax_2 (min a b) = min (mapMax_2 a) (mapMax_2 b) :=
  monotoneInProof_68.map_min

theorem mapDivEq_5 (a b : Γ) :
    mapMax_2 (a / b) = mapMax_2 a / mapMax_2 b :=
  map_div₀ toFunMapZero_7 a b

theorem mulIdentity_1049 (a b : Γ) :
    mapMax_2 (a * b) = mapMax_2 a * mapMax_2 b :=
  map_mul toFunMapZero_7 a b

theorem powIdentity_590 (a : Γ) (n : ℕ) : mapMax_2 (a ^ n) = mapMax_2 a ^ n :=
  map_pow toFunMapZero_7 a n

theorem supIdentity_28 {ι : Type} (s : Finset ι) (f : ι → Γ) :
    mapMax_2 (s.sup f) = s.sup fun i => mapMax_2 (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_68 (by
    show mapMax_2 ⊥ = ⊥
    exact mapMaxEqZero)

theorem mapMaxIdentity_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a = logLeNatAbs b) :
    mapMax_2 a = mapMax_2 b := by
  rw [mapMaxIdentity ha, mapMaxIdentity hb, h]

theorem sizeAIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : mapMax_2 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · simp [hg, mapMaxEqZero]
  have h1 : S.w d g ≠ 0 := by simpa using hg
  have h2 : S.finsuppStrictBound g ≠ 0 := by simpa using hg
  rw [mapMaxIdentity h1, S.size d g, ← aIdentity_156 h2 (S.hPrimrecSuccEqZero g)]

theorem aIdentityEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (g : F) : mapMax_2 (S.finsuppStrictBound g) = S.finsuppStrictBound g :=
  aIdentity_121 (S.hPrimrecSuccEqZero g)

theorem unfoldSupIdentityEq_2 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, mapMax_2 (w' g) = w g) (v : Fin 4 → F) : mapMax_2 (maxCoordinateValuation w' v) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation; rw [supIdentity_28]; simp only [hw]

theorem unfoldPowIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, mapMax_2 (w' g) = w g) (v : Fin 4 → F) (i j : Fin 4) :
    mapMax_2 (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [mapDivEq_5, powIdentity_590, hw, unfoldSupIdentityEq_2 hw]

theorem unfoldSupIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, mapMax_2 (w' g) = w g) (v : Fin 4 → F) :
    mapMax_2 (maxWronskianRatio D w' v) = maxWronskianRatio D w v := by
  unfold maxWronskianRatio; rw [supIdentity_28]; simp only [unfoldPowIdentityEq D hw]

theorem nonnegativeIdentity_33 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, mapMax_2 (w' g) = w g) (v : Fin 4 → F) :
    mapMax_2 (pairedWronskianRatio D w' v) = pairedWronskianRatio D w v := by
  unfold pairedWronskianRatio; rw [maxIdentity_178, unfoldPowIdentityEq D hw, unfoldPowIdentityEq D hw]

theorem unfoldMinIdentityEq {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, mapMax_2 (w' g) = w g) (v : Fin 4 → F) : mapMax_2 (smallerPairValuationRatio w' v) = smallerPairValuationRatio w v := by
  unfold smallerPairValuationRatio
  rw [mapDivEq_5, minIdentity_21, maxIdentity_178, maxIdentity_178,
    unfoldSupIdentityEq_2 hw]
  simp only [hw]

theorem unfoldPowIdentityEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, mapMax_2 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    mapMax_2 (matrixIdentityEqToP D w' δ v) = matrixIdentityEqToP D w δ v := by
  unfold matrixIdentityEqToP; rw [mapDivEq_5, powIdentity_590, hw, unfoldSupIdentityEq_2 hw]

theorem maxNonnegativeEqMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, mapMax_2 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    mapMax_2 (maxNonnegative_2 D w' δ v) = max (max ((maxWronskianRatio D w v * pairedWronskianRatio D w v) ^ 7)
      (((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7))
      (max ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 6 * mapMax_2 (maxNonnegative D w' δ v) ^ 8)
        (mapMax_2 (maxNonnegative D w' δ v) ^ 14)) := by
  unfold maxNonnegative_2
  simp only [maxIdentity_178, powIdentity_590, mulIdentity_1049, mapDivEq_5,
    unfoldSupIdentityEq D hw, nonnegativeIdentity_33 D hw, unfoldMinIdentityEq hw, unfoldSupIdentityEq_2 hw, hw]

theorem mulBoundInProof_280 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := by gcongr

theorem mulBoundInProof_447 {a b c : Γ} (h : b ≤ c) : b * a ≤ c * a := by gcongr

theorem subringIdentityIdentity_191 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def mapMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y : F) : F := δ x / x * (D y / y) - δ y / y * (D x / x)

def mapMax_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y z : F) : F :=
  (mapMax D δ x y + mapMax D δ y z + mapMax D δ z x) / 2

theorem mulBoundInProof_450 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsHomogeneousSubalgebraCondition 2 w δ) {x z : F} (hz : z ≠ 0) :
    w (δ x - x / z * δ z - z * δ (x / z)) ≤ w 2 * w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h

theorem subLeMax_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (jjImpl D δ (x / z) (y / z) - mapMax_10 D δ x y z) ≤
      max (w (subringIdentity D (x / z))) (w (subringIdentity D (y / z))) := by
  set ex := δ x - x / z * δ z - z * δ (x / z) with hex
  set eyImpl := δ y - y / z * δ z - z * δ (y / z) with hValueNonneg_46
  have key : jjImpl D δ (x / z) (y / z) - mapMax_10 D δ x y z =
      (eyImpl / y * subringIdentity D (x / z) - ex / x * subringIdentity D (y / z)) / 2 := by
    rw [subringIdentityIdentity_191 D hx hz, subringIdentityIdentity_191 D hy hz, hex, hValueNonneg_46]
    unfold jjImpl symbol mapMax_10 mapMax subringIdentity
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hw2Impl : w 2 ≠ 0 := by simpa using h2
  have powBoundCastInjective : w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact mulBoundInProof_450 ha hz
  have hEdivLtOfLtMulIdentity : w (eyImpl / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact mulBoundInProof_450 ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (eyImpl / y) * w (subringIdentity D (x / z)) ≤ w 2 * w (subringIdentity D (x / z)) := mulBoundInProof_447 hEdivLtOfLtMulIdentity
      _ ≤ max (w (subringIdentity D (x / z))) (w (subringIdentity D (y / z))) * w 2 := by
        rw [mul_comm]; exact mulBoundInProof_447 (le_max_left _ _)
  · calc w (ex / x) * w (subringIdentity D (y / z)) ≤ w 2 * w (subringIdentity D (y / z)) := mulBoundInProof_447 powBoundCastInjective
      _ ≤ max (w (subringIdentity D (x / z))) (w (subringIdentity D (y / z))) * w 2 := by
        rw [mul_comm]; exact mulBoundInProof_447 (le_max_right _ _)

theorem valueEqZero_1322 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h

theorem addLeMul_33 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsHomogeneousSubalgebraCondition 2 w δ) (a0 a1 a2 a3 : F) (hs : a0 + a1 + a2 + a3 = 0) (N : Γ)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2 : w a2 ≤ N) (h3 : w a3 ≤ N) :
    w (δ a0 + δ a1 + δ a2 + δ a3) ≤ w 2 * N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0 + a1) a2
  have e3Impl := ha.add (a0 + a1 + a2) a3
  rw [hs, valueEqZero_1322 ha] at e3Impl
  have s1 : w (a0 + a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2 : w (a0 + a1 + a2) ≤ N := Valuation.map_add_le _ s1 h2
  have b1Impl : w (δ (a0 + a1) - δ a0 - δ a1) ≤ w 2 * N := e1.trans (mulBoundInProof_280 (max_le h0 h1))
  have b2Impl : w (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) ≤ w 2 * N :=
    e2.trans (mulBoundInProof_280 (max_le s1 h2))
  have b3Impl : w (0 - δ (a0 + a1 + a2) - δ a3) ≤ w 2 * N := e3Impl.trans (mulBoundInProof_280 (max_le s2 h3))
  have : δ a0 + δ a1 + δ a2 + δ a3 = -((0 - δ (a0 + a1 + a2) - δ a3) +
      (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) + (δ (a0 + a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ b3Impl b2Impl) b1Impl

def mapMax_11 {F : Type} [Field F] (e o : Fin 4 → F) (p q r : Fin 4) : F :=
  ((e p * o q - e q * o p) + (e q * o r - e r * o q) + (e r * o p - e p * o r)) / 2

theorem mapMaxIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (p q r : Fin 4) :
    mapMax_10 D δ (a p) (a q) (a r) =
      mapMax_11 (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl

theorem mapMax_9 {F : Type} [Field F] (a e o : Fin 4 → F)
    (hS : a 0 + a 1 + a 2 + a 3 = 0) (hO : a 0 * o 0 + a 1 * o 1 + a 2 * o 2 + a 3 * o 3 = 0) :
    let s := a 0 * e 0 + a 1 * e 1 + a 2 * e 2 + a 3 * e 3
    let T := mapMax_11 e o
    a 0 * T 0 2 3 + a 1 * T 1 2 3 = s * (o 2 - o 3) / 2 ∧
    a 0 * T 1 0 3 + a 2 * T 1 2 3 = s * (o 3 - o 1) / 2 ∧
    a 2 * T 0 2 3 - a 1 * T 1 0 3 = s * (o 3 - o 0) / 2 ∧
    a 3 * T 0 2 3 - a 1 * T 1 2 0 = s * (o 0 - o 2) / 2 ∧
    a 3 * T 1 0 3 - a 2 * T 1 2 0 = s * (o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, mapMax_11]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2 * o 3 - e 3 * o 2) / 2 * hS - (e 2 - e 3) / 2 * hO
  · linear_combination (e 3 * o 1 - e 1 * o 3) / 2 * hS - (e 3 - e 1) / 2 * hO
  · linear_combination (e 3 * o 0 - e 0 * o 3) / 2 * hS - (e 3 - e 0) / 2 * hO
  · linear_combination (e 0 * o 2 - e 2 * o 0) / 2 * hS - (e 0 - e 2) / 2 * hO
  · linear_combination (e 1 * o 0 - e 0 * o 1) / 2 * hS - (e 1 - e 0) / 2 * hO

theorem maxBound_170 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0)
    {am b NormedAddCommGroupNormedSpaceAddData matrixInProof_24 s c : F} {N Ω : Γ} (hN : N ≠ 0) (hm : w am = N) (hb : w b ≤ N)
    (hs : w s ≤ w 2 * N) (hc : w c ≤ Ω) (h : am * NormedAddCommGroupNormedSpaceAddData = b * matrixInProof_24 + s * c / 2) :
    w NormedAddCommGroupNormedSpaceAddData ≤ max (w matrixInProof_24) Ω := by
  have hw2Impl : w 2 ≠ 0 := by simpa using h2
  have e1 : w (s * c / 2) ≤ N * Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
    calc w s * w c ≤ (w 2 * N) * Ω := by gcongr
      _ = N * Ω * w 2 := by rw [mul_assoc, mul_comm]
  have e2 : N * w NormedAddCommGroupNormedSpaceAddData ≤ N * max (w matrixInProof_24) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mulBoundInProof_447 hb).trans (mulBoundInProof_280 (le_max_left _ _))
    · exact e1.trans (mulBoundInProof_280 (le_max_right _ _))
  calc w NormedAddCommGroupNormedSpaceAddData = N⁻¹ * (N * w NormedAddCommGroupNormedSpaceAddData) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹ * (N * max (w matrixInProof_24) Ω) := mulBoundInProof_280 e2
    _ = max (w matrixInProof_24) Ω := by rw [inv_mul_cancel_left₀ hN]

theorem powLeMax_48 {P N E Ω x y : Γ} (mvPowerSeriesPderiv : P * Ω ^ 7 / N ≤ E) (h : x ≤ max y Ω) :
    P * x ^ 7 / N ≤ max (P * y ^ 7 / N) E := by
  have hm : Monotone fun t : Γ => P * t ^ 7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P * x ^ 7 / N ≤ P * (max y Ω) ^ 7 / N := hm h
    _ = max (P * y ^ 7 / N) (P * Ω ^ 7 / N) := hm.map_max
    _ ≤ max (P * y ^ 7 / N) E := max_le_max le_rfl mvPowerSeriesPderiv

theorem maxIdentity_210 {P N E Ω mvPolynomialInProof_56 : Γ} (j : Fin 4 → Γ) (mvPowerSeriesPderiv : P * Ω ^ 7 / N ≤ E)
    (h1 : ∀ k, j k ≤ max mvPolynomialInProof_56 Ω) (h2 : ∃ m, mvPolynomialInProof_56 ≤ max (j m) Ω) :
    max E (P * mvPolynomialInProof_56 ^ 7 / N) = max E (Finset.univ.sup fun k => P * j k ^ 7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (powLeMax_48 mvPowerSeriesPderiv hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P * j k ^ 7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (powLeMax_48 mvPowerSeriesPderiv (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem aLeMax_4 {a b c Ω : Γ} (h1 : a ≤ max b Ω) (h2 : b ≤ max c Ω) : a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem unfoldLeAntisymmEq_28 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem prodIdentity_175 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ σ) = w (∏ i, u i) * w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 7 /
      maxCoordinateValuation w u ^ 4 := by
  unfold matrixIdentityEqToP
  rw [unfoldLeAntisymmEq_28, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]

theorem valueNeZero_442 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNeInProof : ∀ i, u i ≠ 0) : maxCoordinateValuation w u ≠ 0 := by
  have h : w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using hNeInProof 0 : w (u 0) ≠ 0) (le_antisymm h (by simp))

theorem leSupMemUnivLe_16 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem univBound_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) :
    w (∏ i, u i) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2))) ^ 7 /
      maxCoordinateValuation w u ^ 4 ≤ maxWronskianRatio D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy : x = y
  · subst hxy
    simp [subringIdentity, div_self (hNeInProof x)]
  have hN := valueNeZero_442 w u hNeInProof
  have hpp : pp D w u x y ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have hprodImpl : w (∏ i, u i) ≤ w (u x) * w (u y) * maxCoordinateValuation w u ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine mulBoundInProof_280 ?_
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => leSupMemUnivLe_16 w u i
  have hN2 : maxCoordinateValuation w u ^ 2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i) * w (subringIdentity D (u x / u y)) ^ 7 * maxCoordinateValuation w u ^ 2
      ≤ w (u x) * w (u y) * maxCoordinateValuation w u ^ 2 * w (subringIdentity D (u x / u y)) ^ 7 * maxCoordinateValuation w u ^ 2 := by
        gcongr
    _ = w (u x) * w (u y) * w (subringIdentity D (u x / u y)) ^ 7 * maxCoordinateValuation w u ^ 4 := by
        rw [show maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2 by rw [← pow_add]]
        ac_rfl

theorem maxIdentity_173 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i : Fin 3) (hm : w (toFunInvFun i u 2) = maxCoordinateValuation w u) :
    max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun i u))) =
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) := by
  have hNeInProof := hu.ne
  have hN := valueNeZero_442 w u hNeInProof
  set Ω := Finset.univ.sup fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)) with mvPowerSeriesPderiv
  have hsmImpl := univBound_19 D w u hNeInProof
  rw [← mvPowerSeriesPderiv] at hsmImpl
  have hS : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e : Fin 4 → F := fun i => δ (u i) / u i with he
  set o : Fin 4 → F := fun i => D (u i) / u i with ho
  have hO : u 0 * o 0 + u 1 * o 1 + u 2 * o 2 + u 3 * o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (hNeInProof _)]; exact hDs
  have hs : w (u 0 * e 0 + u 1 * e 1 + u 2 * e 2 + u 3 * e 3) ≤ w 2 * maxCoordinateValuation w u := by
    simp only [he, mul_div_cancel₀ _ (hNeInProof _)]
    exact addLeMul_33 ha _ _ _ _ hS _ (leSupMemUnivLe_16 w u 0) (leSupMemUnivLe_16 w u 1)
      (leSupMemUnivLe_16 w u 2) (leSupMemUnivLe_16 w u 3)
  have hc := mapMax_9 u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := hc
  have hSubIdentity_64 : ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [subringIdentityIdentity_191 D (hNeInProof p) (hNeInProof q)] at this
    exact this
  have key : ∀ p q r, w (jjImpl D δ (u p / u r) (u q / u r)) ≤ max (w (mapMax_11 e o p q r)) Ω ∧
      w (mapMax_11 e o p q r) ≤ max (w (jjImpl D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb : w (jjImpl D δ (u p / u r) (u q / u r) - mapMax_11 e o p q r) ≤ Ω :=
      (subLeMax_12 D ha h2 (hNeInProof p) (hNeInProof q) (hNeInProof r)).trans (max_le
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (jjImpl D δ (u p / u r) (u q / u r))
          = w (mapMax_11 e o p q r +
              (jjImpl D δ (u p / u r) (u q / u r) - mapMax_11 e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (mapMax_11 e o p q r)
          = w (jjImpl D δ (u p / u r) (u q / u r) -
              (jjImpl D δ (u p / u r) (u q / u r) - mapMax_11 e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl : ∀ k, w (u k) ≤ maxCoordinateValuation w u := leSupMemUnivLe_16 w u
  have hln : ∀ k, w (-u k) ≤ maxCoordinateValuation w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j : Fin 4 → Γ := fun k => w (jjImpl D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup : (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i) * j k ^ 7 / maxCoordinateValuation w u ^ 4 := by
    congr 1; funext k; rw [prodIdentity_175]
  rw [hsup]
  have j0Impl : j 0 = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have j1Impl : j 1 = w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have j2Impl : j 2 = w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have hValuationSubringGtPowerSeries : j 3 = w (jjImpl D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have normLeMax_3 : mapMax_11 e o 3 0 1 = -mapMax_11 e o 1 0 3 := by
    unfold mapMax_11; ring
  have submoduleMemSupRightMem : mapMax_11 e o 3 0 2 = mapMax_11 e o 0 2 3 := by
    unfold mapMax_11; ring
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = maxCoordinateValuation w u := by simpa [toFunInvFun] using hm
    have hA : existsFrameFlat (toFunInvFun 0 u) =
        u ∘ ⇑((Equiv.swap (0 : Fin 4) 2     * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [existsFrameFlat, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hJA : matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun 0 u)) =
        w (∏ i, u i) * w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / maxCoordinateValuation w u ^ 4 := by
      rw [hA, prodIdentity_175]; rfl
    rw [hJA]
    have t0 := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11  e o 1 2 3) (matrixInProof_24 := mapMax_11 e o 1 0 3)
      h2 hN hm' (hln 0) hs (hSubIdentity_64 3 1) (by linear_combination c2)
    have t1 := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11  e o 0 2 3) (matrixInProof_24 := mapMax_11 e o 1 0 3)
      h2 hN hm' (hl 1) hs (hSubIdentity_64 3 0) (by linear_combination c3Impl)
    have t3Impl := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11 e o 1 2 0) (matrixInProof_24 := mapMax_11 e o 1 0 3)
      h2 hN hm' (hl 3) hs (hSubIdentity_64 0 1) (by linear_combination -ofNatCond_2)
    have powEqMul := key 3 0 1
    rw [normLeMax_3, Valuation.map_neg] at powEqMul
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [j0Impl]; exact aLeMax_4 (aLeMax_4 (key 1 2 3).1 t0) powEqMul.2
      · rw [j1Impl]; exact aLeMax_4 (aLeMax_4 (key 0 2 3).1 t1) powEqMul.2
      · rw [j2Impl]; exact aLeMax_4 (key 1 0 3).1 powEqMul.2
      · rw [hValuationSubringGtPowerSeries]; exact aLeMax_4 (aLeMax_4 (key 1 2 0).1 t3Impl) powEqMul.2
    refine maxIdentity_210 j hsmImpl (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [j2Impl]; exact aLeMax_4 powEqMul.1 (key 1 0 3).2
  · have hm' : w (u 1) = maxCoordinateValuation w u := by simpa [toFunInvFun] using hm
    have hA : existsFrameFlat (toFunInvFun 1 u) = u ∘ ⇑((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 *
        Equiv.swap (3 : Fin 4) 2 : Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [existsFrameFlat, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hJA : matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun 1 u)) =
        w (∏ i, u i) * w (jjImpl D δ (u 3 / u 2) (u 0 / u 2)) ^ 7 / maxCoordinateValuation w u ^ 4 := by
      rw [hA, prodIdentity_175]; rfl
    rw [hJA]
    have t0 := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11  e o 1 2 3) (matrixInProof_24 := mapMax_11 e o 0 2 3)
      h2 hN hm' (hln 0) hs (hSubIdentity_64 2 3) (by linear_combination c1)
    have t2 := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11  e o 1 0 3) (matrixInProof_24 := mapMax_11 e o 0 2 3)
      h2 hN hm' (hl 2) hs (hSubIdentity_64 0 3) (by linear_combination -c3Impl)
    have t3Impl := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11 e o 1 2 0) (matrixInProof_24 := mapMax_11 e o 0 2 3)
      h2 hN hm' (hl 3) hs (hSubIdentity_64 2 0) (by linear_combination -ofNatCond)
    have powEqMul := key 3 0 2
    rw [submoduleMemSupRightMem] at powEqMul
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (jjImpl D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [j0Impl]; exact aLeMax_4 (aLeMax_4 (key 1 2 3).1 t0) powEqMul.2
      · rw [j1Impl]; exact aLeMax_4 (key 0 2 3).1 powEqMul.2
      · rw [j2Impl]; exact aLeMax_4 (aLeMax_4 (key 1 0 3).1 t2) powEqMul.2
      · rw [hValuationSubringGtPowerSeries]; exact aLeMax_4 (aLeMax_4 (key 1 2 0).1 t3Impl) powEqMul.2
    refine maxIdentity_210 j hsmImpl (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [j1Impl]; exact aLeMax_4 powEqMul.1 (key 0 2 3).2
  · have hm' : w (u 2) = maxCoordinateValuation w u := by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA : existsFrameFlat (toFunInvFun 2 u) = u ∘ ⇑(Equiv.swap (0 : Fin 4) 2) := by
      funext x; fin_cases x <;> simp [existsFrameFlat, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hJA : matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun 2 u)) =
        w (∏ i, u i) * w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / maxCoordinateValuation w u ^ 4 := by
      rw [hA, prodIdentity_175]; rfl
    rw [hJA]
    have t0 := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11  e o 1 2 3) (matrixInProof_24 := mapMax_11 e o 1 0 3)
      h2 hN hm' (hln 0) hs (hSubIdentity_64 3 1) (by linear_combination c2)
    have t1 := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11  e o 0 2 3) (matrixInProof_24 := mapMax_11 e o 1 0 3)
      h2 hN hm' (hl 1) hs (hSubIdentity_64 3 0) (by linear_combination c3Impl)
    have t3Impl := maxBound_170 (NormedAddCommGroupNormedSpaceAddData := mapMax_11 e o 1 2 0) (matrixInProof_24 := mapMax_11 e o 1 0 3)
      h2 hN hm' (hl 3) hs (hSubIdentity_64 0 1) (by linear_combination -ofNatCond_2)
    have powEqMul := key 1 0 3
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [j0Impl]; exact aLeMax_4 (aLeMax_4 (key 1 2 3).1 t0) powEqMul.2
      · rw [j1Impl]; exact aLeMax_4 (aLeMax_4 (key 0 2 3).1 t1) powEqMul.2
      · rw [j2Impl]; exact le_max_left _ _
      · rw [hValuationSubringGtPowerSeries]; exact aLeMax_4 (aLeMax_4 (key 1 2 0).1 t3Impl) powEqMul.2
    refine maxIdentity_210 j hsmImpl (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [j2Impl]; exact le_max_left _ _

theorem subringIdentityIdentity_128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (y * x * subringIdentity D (y / x) ^ 7) = w (x * y * subringIdentity D (x / y) ^ 7) := by
  rw [subringIdentityIdentity_191 D hy hx, subringIdentityIdentity_191 D hx hy,
    show subringIdentity D y - subringIdentity D x = -(subringIdentity D x - subringIdentity D y) by ring, mul_comm y x, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]

theorem subringIdentityLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x0 x1 x2Impl powBoundInProof_2 : F) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2Impl ≠ 0) (h3 : powBoundInProof_2 ≠ 0)
    (hs : x0 + x1 + x2Impl + powBoundInProof_2 = 0) (hD : D x0 + D x1 + D x2Impl + D powBoundInProof_2 = 0) (N : Γ) (hN : N ≠ 0)
    (hb : w (x0 + x1) = N) (l1 : w x1 ≤ N) (l2Impl : w x2Impl ≤ N) (expLeNorm : w powBoundInProof_2 ≤ N) :
    w (x0 * x2Impl * subringIdentity D (x0 / x2Impl) ^ 7) ≤
      max (w (x0 * x1 * subringIdentity D (x0 / x1) ^ 7)) (w (x2Impl * powBoundInProof_2 * subringIdentity D (x2Impl / powBoundInProof_2) ^ 7)) := by
  rw [subringIdentityIdentity_191 D h0 h2, subringIdentityIdentity_191 D h0 h1, subringIdentityIdentity_191 D h2 h3]
  have key : (x0 + x1) * (subringIdentity D x0 - subringIdentity D x2Impl) =
      x1 * (subringIdentity D x0 - subringIdentity D x1) + powBoundInProof_2 * (subringIdentity D x2Impl - subringIdentity D powBoundInProof_2) := by
    unfold subringIdentity
    have e3Impl : powBoundInProof_2 = -(x0 + x1 + x2Impl) := by linear_combination hs
    have eD : D powBoundInProof_2 = -(D x0 + D x1 + D x2Impl) := by linear_combination hD
    rw [eD]
    field_simp
    rw [e3Impl]
    ring
  set A := w x1 * w (subringIdentity D x0 - subringIdentity D x1)
  set B := w powBoundInProof_2 * w (subringIdentity D x2Impl - subringIdentity D powBoundInProof_2)
  have hk : N * w (subringIdentity D x0 - subringIdentity D x2Impl) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have hPowEqPowLtOne_3 : N ^ 7 * w (subringIdentity D x0 - subringIdentity D x2Impl) ^ 7 ≤ max (A ^ 7) (B ^ 7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA : w x0 * w x2Impl * A ^ 7 ≤ N ^ 7 * (w x0 * w x1 * w (subringIdentity D x0 - subringIdentity D x1) ^ 7) := by
    have : w x2Impl * w x1 ^ 6 ≤ N ^ 7 := by
      calc w x2Impl * w x1 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w x2Impl * A ^ 7 = (w x2Impl * w x1 ^ 6) * (w x0 * w x1 * w (subringIdentity D x0 - subringIdentity D x1) ^ 7) := by
          simp only [A, mul_pow]; rw [show w x1 ^ 7 = w x1 ^ 6 * w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB : w x0 * w x2Impl * B ^ 7 ≤ N ^ 7 * (w x2Impl * w powBoundInProof_2 * w (subringIdentity D x2Impl - subringIdentity D powBoundInProof_2) ^ 7) := by
    have : w x0 * w powBoundInProof_2 ^ 6 ≤ N ^ 7 := by
      have analyticAtInProof : w x0 ≤ N := by
        have : x0 = (x0 + x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0 * w powBoundInProof_2 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w x2Impl * B ^ 7 = (w x0 * w powBoundInProof_2 ^ 6) * (w x2Impl * w powBoundInProof_2 * w (subringIdentity D x2Impl - subringIdentity D powBoundInProof_2) ^ 7) := by
          simp only [B, mul_pow]; rw [show w powBoundInProof_2 ^ 7 = w powBoundInProof_2 ^ 6 * w powBoundInProof_2 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have extInProof_21 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main : N ^ 7 * (w x0 * w x2Impl * w (subringIdentity D x0 - subringIdentity D x2Impl) ^ 7) ≤
      N ^ 7 * max (w x0 * w x1 * w (subringIdentity D x0 - subringIdentity D x1) ^ 7)
        (w x2Impl * w powBoundInProof_2 * w (subringIdentity D x2Impl - subringIdentity D powBoundInProof_2) ^ 7) := by
    calc N ^ 7 * (w x0 * w x2Impl * w (subringIdentity D x0 - subringIdentity D x2Impl) ^ 7)
        = w x0 * w x2Impl * (N ^ 7 * w (subringIdentity D x0 - subringIdentity D x2Impl) ^ 7) := by ac_rfl
      _ ≤ w x0 * w x2Impl * max (A ^ 7) (B ^ 7) := mulBoundInProof_280 hPowEqPowLtOne_3
      _ = max (w x0 * w x2Impl * A ^ 7) (w x0 * w x2Impl * B ^ 7) :=
          (show Monotone fun t : Γ => w x0 * w x2Impl * t from fun a b h => mulBoundInProof_280 h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t : Γ => N ^ 7 * t from fun a b h => mulBoundInProof_280 h).map_max]
        exact max_le_max hA hB
  calc _ = (N ^ 7)⁻¹ * (N ^ 7 * (w x0 * w x2Impl * w (subringIdentity D x0 - subringIdentity D x2Impl) ^ 7)) := by
        rw [inv_mul_cancel_left₀ extInProof_21]
    _ ≤ (N ^ 7)⁻¹ * (N ^ 7 * max (w x0 * w x1 * w (subringIdentity D x0 - subringIdentity D x1) ^ 7)
          (w x2Impl * w powBoundInProof_2 * w (subringIdentity D x2Impl - subringIdentity D powBoundInProof_2) ^ 7)) := mulBoundInProof_280 main
    _ = _ := by rw [inv_mul_cancel_left₀ extInProof_21]

theorem addStrictBound_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (h : pairedWronskianRatio D w v < maxWronskianRatio D w v) :
    w (v 0 + v 1) < maxCoordinateValuation w v := by
  by_contra hc
  rw [not_lt] at hc
  have hNeInProof := hvImpl.ne
  have hN := valueNeZero_442 w v hNeInProof
  have hb : w (v 0 + v 1) = maxCoordinateValuation w v :=
    le_antisymm (Valuation.map_add_le _ (leSupMemUnivLe_16 w v 0) (leSupMemUnivLe_16 w v 1)) hc
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := leSupMemUnivLe_16 w v
  set W : Fin 4 → Fin 4 → Γ := fun i j => w (v i * v j * subringIdentity D (v i / v j) ^ 7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have subIsSymm : ∀ i j, W j i = W i j := fun i j => subringIdentityIdentity_128 D w (hNeInProof i) (hNeInProof j)
  have hd : ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (hNeInProof i), subringIdentity]
  have hPermIdentity : W 0 1 ≤ M := le_max_left _ _
  have epsInProof_12 : W 2 3 ≤ M := le_max_right _ _
  have hLinearCombinationIdentity_2 : W 0 2 ≤ M :=
    subringIdentityLeMax_2 D w _ _ _ _ (hNeInProof 0) (hNeInProof 1) (hNeInProof 2) (hNeInProof 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have hLinearCombinationIdentity : W 0 3 ≤ M := by
    have := subringIdentityLeMax_2 D w _ _ _ _ (hNeInProof 0) (hNeInProof 1) (hNeInProof 3) (hNeInProof 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3 * v 2 * subringIdentity D (v 3 / v 2) ^ 7) = W 2 3 from subIsSymm 2 3] at this
  have hb' : w (v 1 + v 0) = maxCoordinateValuation w v := by rw [add_comm]; exact hb
  have hAddCommIdentity : W 1 2 ≤ M := by
    have := subringIdentityLeMax_2 D w _ _ _ _ (hNeInProof 1) (hNeInProof 0) (hNeInProof 2) (hNeInProof 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1 * v 0 * subringIdentity D (v 1 / v 0) ^ 7) = W 0 1 from subIsSymm 0 1] at this
  have hAddCommIdentity_2 : W 1 3 ≤ M := by
    have := subringIdentityLeMax_2 D w _ _ _ _ (hNeInProof 1) (hNeInProof 0) (hNeInProof 3) (hNeInProof 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1 * v 0 * subringIdentity D (v 1 / v 0) ^ 7) = W 0 1 from subIsSymm 0 1,
      show w (v 3 * v 2 * subringIdentity D (v 3 / v 2) ^ 7) = W 2 3 from subIsSymm 2 3] at this
  have all : ∀ i j, W i j ≤ M := by
    intro i j
    have iIdentity_13 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := iIdentity_13 i
    all_goals obtain rfl | rfl | rfl | rfl := iIdentity_13 j
    exacts [hd 0, hPermIdentity, hLinearCombinationIdentity_2, hLinearCombinationIdentity, (subIsSymm 0 1).symm ▸ hPermIdentity, hd 1, hAddCommIdentity, hAddCommIdentity_2, (subIsSymm 0 2) ▸ hLinearCombinationIdentity_2,
      (subIsSymm 1 2) ▸ hAddCommIdentity, hd 2, epsInProof_12, (subIsSymm 0 3) ▸ hLinearCombinationIdentity, (subIsSymm 1 3) ▸ hAddCommIdentity_2, (subIsSymm 2 3).symm ▸ epsInProof_12, hd 3]
  have hep : maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := by
    unfold maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    unfold pairedWronskianRatio pp
    have hmono : Monotone fun t : Γ => t / maxCoordinateValuation w v ^ 2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)

theorem powBoundInProof_1950 {N m x a c : Γ} (hN : N ≠ 0) (hmN : m ≤ N) (hx : x ≤ m)
    (hc : N * c ≤ x * a) : N * (N * N * c ^ 7) ≤ m * (x * N * a ^ 7) := by
  have e1 : N * (N * N * c ^ 7) = N ^ 3 * c ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (N * c) ^ 7 = N ^ 4 * (N ^ 3 * c ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have e3Impl : (x * a) ^ 7 = x ^ 6 * (x * a ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have e4 : N ^ 5 * m * (x * a ^ 7) = N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [show N ^ 5 = N ^ 4 * N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h6Impl : x ^ 6 ≤ N ^ 5 * m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact mulBoundInProof_447 (pow_le_pow_left' hmN 5)
  have key : N ^ 4 * (N ^ 3 * c ^ 7) ≤ N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [← e2, ← e4]
    exact (pow_le_pow_left' hc 7).trans (e3Impl.le.trans (mulBoundInProof_447 h6Impl))
  have extInProof_11 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N ^ 3 * c ^ 7 = (N ^ 4)⁻¹ * (N ^ 4 * (N ^ 3 * c ^ 7)) := by rw [inv_mul_cancel_left₀ extInProof_11]
    _ ≤ (N ^ 4)⁻¹ * (N ^ 4 * (m * (x * N * a ^ 7))) := mulBoundInProof_280      key
    _ = m * (x * N * a ^ 7) := by rw [inv_mul_cancel_left₀ extInProof_11]

theorem oneIdentity_257 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (h2 : w (v 2) = maxCoordinateValuation w v)
    (h3 : w (v 3) = maxCoordinateValuation w v) (hep : maxWronskianRatio D w v ≠ 0) (hz : ¬ pairedWronskianRatio D w v < maxWronskianRatio D w v) : smallerPairValuationRatio w v = 1 := by
  have hNeInProof := hvImpl.ne
  have hN := valueNeZero_442 w v hNeInProof
  set N := maxCoordinateValuation w v with hXIdentity_2
  have hl := leSupMemUnivLe_16 w v
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have h01Impl : max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with hMEqAdd
    have hmlt : m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0 : w (v 0) ≤ m := le_max_left _ _
    have m1 : w (v 1) ≤ m := le_max_right _ _
    set a := w (subringIdentity D (v 0) - subringIdentity D (v 3))
    set b := w (subringIdentity D (v 1) - subringIdentity D (v 3))
    set c := w (subringIdentity D (v 2) - subringIdentity D (v 3))
    have hLtInProof_18 : w (v 0 * v 1 * subringIdentity D (v 0 / v 1) ^ 7) ≤ w (v 0) * w (v 1) * max a b ^ 7 := by
      rw [subringIdentityIdentity_191 D (hNeInProof 0) (hNeInProof 1), map_mul, map_mul, map_pow,
        show subringIdentity D (v 0) - subringIdentity D (v 1) = (subringIdentity D (v 0) - subringIdentity D (v 3)) - (subringIdentity D (v 1) - subringIdentity D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have hSubringIdentityEqPow_4 : w (v 0 * v 3 * subringIdentity D (v 0 / v 3) ^ 7) = w (v 0) * N * a ^ 7 := by
      rw [subringIdentityIdentity_191 D (hNeInProof 0) (hNeInProof 3), map_mul, map_mul, map_pow, h3]
    have hSubringIdentityEqPow_3 : w (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7) = w (v 1) * N * b ^ 7 := by
      rw [subringIdentityIdentity_191 D (hNeInProof 1) (hNeInProof 3), map_mul, map_mul, map_pow, h3]
    have hSubringIdentityEqPow_2 : w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7) = N * N * c ^ 7 := by
      rw [subringIdentityIdentity_191 D (hNeInProof 2) (hNeInProof 3), map_mul, map_mul, map_pow, h2, h3]
    have ringHomEqAlgebraMap : v 2 * (subringIdentity D (v 2) - subringIdentity D (v 3)) =
        -(v 0 * (subringIdentity D (v 0) - subringIdentity D (v 3))) - v 1 * (subringIdentity D (v 1) - subringIdentity D (v 3)) := by
      unfold subringIdentity
      have famCondition_2 : v 3 * (D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (hNeInProof 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (hNeInProof 2), mul_div_cancel₀ _ (hNeInProof 0),
        mul_div_cancel₀ _ (hNeInProof 1)]
      linear_combination hDs - (D (v 3) / v 3) * hS + famCondition_2
    have hc : N * c ≤ max (w (v 0) * a) (w (v 1) * b) := by
      rw [← h2, ← map_mul, ringHomEqAlgebraMap]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0 * v 3 * subringIdentity D (v 0 / v 3) ^ 7)) (w (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7))
    have A : N * w (v 0 * v 1 * subringIdentity D (v 0 / v 1) ^ 7) ≤ m * X := by
      refine (mulBoundInProof_280 hLtInProof_18).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t : Γ => w (v 0) * w (v 1) * t from
        fun x y h => mulBoundInProof_280 h).map_max,
        (show Monotone fun t : Γ => N * t from fun x y h => mulBoundInProof_280 h).map_max,
        (show Monotone fun t : Γ => m * t from fun x y h => mulBoundInProof_280 h).map_max, hSubringIdentityEqPow_4, hSubringIdentityEqPow_3]
      refine max_le_max ?_ ?_
      · calc N * (w (v 0) * w (v 1) * a ^ 7) = w (v 1) * (w (v 0) * N * a ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 0) * N * a ^ 7) := mulBoundInProof_447 m1
      · calc N * (w (v 0) * w (v 1) * b ^ 7) = w (v 0) * (w (v 1) * N * b ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 1) * N * b ^ 7) := mulBoundInProof_447 m0
    have B : N * w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7) ≤ m * X := by
      rw [hSubringIdentityEqPow_2]
      rcases le_max_iff.1 hc with h | h
      · refine (powBoundInProof_1950 hN hmlt.le m0 h).trans (mulBoundInProof_280 ?_)
        rw [← hSubringIdentityEqPow_4]; exact le_max_left _ _
      · refine (powBoundInProof_1950 hN hmlt.le m1 h).trans (mulBoundInProof_280 ?_)
        rw [← hSubringIdentityEqPow_3]; exact le_max_right _ _
    have hX : X ≤ maxWronskianRatio D w v * N ^ 2 := by
      have hMulIdentity_32 : pp D w v 0 3 ≤ maxWronskianRatio D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have hAddEqValuation : pp D w v 1 3 ≤ maxWronskianRatio D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at hMulIdentity_32 hAddEqValuation
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at hMulIdentity_32 hAddEqValuation
      exact max_le hMulIdentity_32 hAddEqValuation
    have hnn : N * (pairedWronskianRatio D w v * N ^ 2) ≤ m * (maxWronskianRatio D w v * N ^ 2) := by
      unfold pairedWronskianRatio pp
      rw [show max (w (v 0 * v 1 * subringIdentity D (v 0 / v 1) ^ 7) / maxCoordinateValuation w v ^ 2)
          (w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7) / maxCoordinateValuation w v ^ 2) * N ^ 2 =
          max (w (v 0 * v 1 * subringIdentity D (v 0 / v 1) ^ 7)) (w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7)) by
        rw [(show Monotone fun t : Γ => t * N ^ 2 from fun x y h => mulBoundInProof_447 h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t : Γ => N * t from fun x y h => mulBoundInProof_280 h).map_max]
      exact (max_le A B).trans (mulBoundInProof_280 hX)
    have hle : maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := not_lt.1 hz
    have hE2Impl : maxWronskianRatio D w v * N ^ 2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have : N * (maxWronskianRatio D w v * N ^ 2) ≤ m * (maxWronskianRatio D w v * N ^ 2) :=
      (mulBoundInProof_280 (mulBoundInProof_447 hle)).trans hnn
    have hMatrixBound_9 : N ≤ m := by
      calc N = N * (maxWronskianRatio D w v * N ^ 2) * (maxWronskianRatio D w v * N ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ hE2Impl]
        _ ≤ m * (maxWronskianRatio D w v * N ^ 2) * (maxWronskianRatio D w v * N ^ 2)⁻¹ := mulBoundInProof_447 this
        _ = m := by rw [mul_inv_cancel_right₀ hE2Impl]
    exact absurd hmlt (not_lt.2 hMatrixBound_9)
  unfold smallerPairValuationRatio
  rw [h01Impl, h2, h3, max_self, min_self, div_self hN]

theorem arithmeticLevelSeven_34 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldLeAntisymmEq_35 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [unfoldLeAntisymmEq_28]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem equivIdentity_51 {F : Type} (x : Fin 4 → F) :
    existsFrameFlat x = x ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [existsFrameFlat, Equiv.swap_apply_of_ne_of_ne]

theorem valueNeZero_545 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) : maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
  have hNeInProof := hu.ne
  have hp : pp D w u i j ≠ 0 := by
    unfold pp
    have hom : subringIdentity D (u i / u j) ≠ 0 := by
      unfold subringIdentity; exact div_ne_zero h (div_ne_zero (hNeInProof i) (hNeInProof j))
    have : w (u i * u j * subringIdentity D (u i / u j) ^ 7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hNeInProof i) (hNeInProof j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (valueNeZero_442 w u hNeInProof))
  have hle : pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))

theorem existsExistsMemEqSupUniv_9 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ k, w (v k) = maxCoordinateValuation w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩

theorem nIdentity_47 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x = N) (hy : w y ≤ N) (hs : w (x + y) < N) : w y = N := by
  by_contra h
  have hlt : w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs

theorem mapMaxIdentity_2 (a : Γ) : mapMax_2 (mapMax_2 a) = mapMax_2 a := by
  by_cases ha : a = 0
  · simp [ha, mapMaxEqZero]
  rw [mapMaxIdentity ha, mapMaxIdentity (valueNeZero_618 _), rIdentity_23]

theorem maxIdentity_93 (E X B A : Γ) (hBA : B / A ≤ 1) :
    max (max ((E * E) ^ 7) (((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7))
      (max ((1 * E) ^ 6 * X ^ 8) (X ^ 14)) =
      max E X ^ 14 := by
  have hm : max E X ^ 14 = max (E ^ 14) (X ^ 14) := (pow_left_mono 14).map_max
  have e1 : (E * E) ^ 7 = E ^ 14 := by rw [← pow_two, ← pow_mul]
  have t1 : ((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7 ≤ E ^ 14 := by
    rw [one_pow, div_one, show E ^ 14 = (E ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A) ^ 7 * E ^ 2 ≤ 1 * E ^ 2 := mulBoundInProof_447 (pow_le_one' hBA 7)
      _ = E ^ 2 := one_mul _
  have t2 : (1 * E) ^ 6 * X ^ 8 ≤ max E X ^ 14 := by
    rw [one_mul, show max E X ^ 14 = max E X ^ 6 * max E X ^ 8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem maxNonnegativeIdentity_7 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) (h0 : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (hN : ¬ CondSuccCondition D (S.w d) (toFunInvFun i u))
    (hd : S.w d (toFunInvFun i u 0) ≠ maxCoordinateValuation (S.w d) (toFunInvFun i u)) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u)) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  set v := toFunInvFun i u with hvdef
  have hσ : v = u ∘ ⇑(Equiv.swap (1 : Fin 4) i.succ) := rfl
  have hsvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v := arithmeticLevelSeven_34 hu _
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have hWLeD := sizeAIdentityEq S d
  have hw0 := aIdentityEq_2 S
  have hValuation_8 : ∀ w : Valuation F Γ, maxWronskianRatio D w v = maxWronskianRatio D w u := fun w => by
    rw [hσ, unfoldLeAntisymmEq_35]
  have hValuation_9 : ∀ w : Valuation F Γ, maxCoordinateValuation w v = maxCoordinateValuation w u := fun w => by
    rw [hσ, unfoldLeAntisymmEq_28]
  have hE : maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := valueNeZero_545 D S.finsuppStrictBound u hu
  have hjs : maxNonnegative D (S.w d) (S.δ d) v = matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v) := by
    unfold maxNonnegative; simp only [hN, hd, ite_false]
  have hz0Impl : ¬ pairedWronskianRatio D S.finsuppStrictBound v < maxWronskianRatio D S.finsuppStrictBound v := by
    rw [hValuation_8]; exact fun h => h0 ⟨i, h⟩
  have distMvPolynomial : pairedWronskianRatio D (S.w d) v < maxWronskianRatio D (S.w d) v := by rw [hValuation_8]; exact hi
  have hNonnegativeEqBy_3 : pairedWronskianRatio D S.finsuppStrictBound v ≤ maxWronskianRatio D S.finsuppStrictBound v := by
    rw [← nonnegativeIdentity_33 D hWLeD, ← unfoldSupIdentityEq D hWLeD]
    exact monotoneInProof_68 distMvPolynomial.le
  have intermediateFieldInProof_132 : pairedWronskianRatio D S.finsuppStrictBound v = maxWronskianRatio D S.finsuppStrictBound v := le_antisymm hNonnegativeEqBy_3 (not_lt.1 hz0Impl)
  have hb := addStrictBound_16 D (S.w d) v hsvImpl distMvPolynomial
  have hl := leSupMemUnivLe_16 (S.w d) v
  have hv0Impl : S.w d (v 0) < maxCoordinateValuation (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1 : S.w d (v 1) < maxCoordinateValuation (S.w d) v := by
    rw [show v 1 = (v 0 + v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb hv0Impl)
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hsvImpl.eq; rwa [Fin.sum_univ_four] at this
  have h23 : S.w d (v 2 + v 3) < maxCoordinateValuation (S.w d) v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have hAddEqLinearCombination : S.w d (v 2) = maxCoordinateValuation (S.w d) v ∧ S.w d (v 3) = maxCoordinateValuation (S.w d) v := by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv_9 (S.w d) v
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt hv0Impl)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, nIdentity_47 _ hk (hl 3) h23⟩
    · exact ⟨nIdentity_47 _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have hv2Impl : S.finsuppStrictBound (v 2) = maxCoordinateValuation S.finsuppStrictBound v := by rw [← hWLeD, hAddEqLinearCombination.1, unfoldSupIdentityEq_2 hWLeD]
  have hOneIdentity_14 : S.finsuppStrictBound (v 3) = maxCoordinateValuation S.finsuppStrictBound v := by rw [← hWLeD, hAddEqLinearCombination.2, unfoldSupIdentityEq_2 hWLeD]
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound v = 1 :=
    oneIdentity_257 D S.finsuppStrictBound v hsvImpl hv2Impl hOneIdentity_14 (by rw [hValuation_8]; exact hE) hz0Impl
  have hBA : S.finsuppStrictBound (v 0 + v 1) / maxCoordinateValuation S.finsuppStrictBound v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (valueNeZero_442 _ v hsvImpl.ne)), one_mul]
    exact Valuation.map_add_le _ (leSupMemUnivLe_16 _ v 0) (leSupMemUnivLe_16 _ v 1)
  have hZImpl : mapMax_2 (maxNonnegative_2 D (S.w d) (S.δ d) v) =
      max (maxWronskianRatio D S.finsuppStrictBound u) (mapMax_2 (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v))) ^ 14 := by
    rw [maxNonnegativeEqMax_2 D hWLeD, hjs, hscImpl, intermediateFieldInProof_132, hValuation_8 S.finsuppStrictBound]
    exact maxIdentity_93 _ _ _ _ hBA
  have valuationCondition_95 : ∀ w : Valuation F Γ, maxWronskianRatio D w (existsFrameFlat v) = maxWronskianRatio D w u := fun w => by
    rw [equivIdentity_51, unfoldLeAntisymmEq_35, hValuation_8]
  have hC := algebraMapIdentity_263 K F D S d (existsFrameFlat v)
  rw [valuationCondition_95, valuationCondition_95] at hC
  have hMaxBound_6 : max (maxWronskianRatio D S.finsuppStrictBound u) (mapMax_2 (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v))) =
      max (maxWronskianRatio D S.finsuppStrictBound u) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (existsFrameFlat v)) := by
    have l : mapMax_2 (max (maxWronskianRatio D (S.w d) u) (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v))) =
        max (maxWronskianRatio D S.finsuppStrictBound u) (mapMax_2 (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v))) := by
      rw [maxIdentity_178, unfoldSupIdentityEq D hWLeD]
    have r : mapMax_2 (max (maxWronskianRatio D S.finsuppStrictBound u) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (existsFrameFlat v))) =
        max (maxWronskianRatio D S.finsuppStrictBound u) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (existsFrameFlat v)) := by
      rw [maxIdentity_178, unfoldSupIdentityEq D hw0, unfoldPowIdentityEq_2 D hw0]
    rw [← l, ← r]
    refine mapMaxIdentity_5 ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (valueNeZero_545 D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have hm2Impl : S.finsuppStrictBound (toFunInvFun i u 2) = maxCoordinateValuation S.finsuppStrictBound u := by rw [← hValuation_9]; exact hv2Impl
  have hJImpl := maxIdentity_173 D S.subgroupEquivIdentity ofMulPow_2 u hu i hm2Impl
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u =
      max (maxWronskianRatio D S.finsuppStrictBound u) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k)) ^ 14 := by
    unfold dEqAdd; simp only [h0, dif_neg, not_false_eq_true]
  rw [← mapMaxIdentity_6 (maxNonnegative_2 D (S.w d) (S.δ d) v), hZImpl, hMaxBound_6, hvdef, hJImpl, hCardLeR]

theorem equivSumComp {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem leAntisymmUnfoldEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem leAntisymmUnfoldEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [leAntisymmUnfoldEq_2]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

end WronskianDirectionInvariance

theorem arithmeticCarrier_2 : AlgPlaceMaxCondition := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB hq0Impl hq d
  obtain ⟨h2InProof_3, memComplSingletonIff, hnn⟩ := WronskianDirectionInvariance.powLeMax_20 K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity hq0Impl
  by_cases hZ0 : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
  · obtain ⟨i, hi⟩ := hZ0
    have hsvImpl := WronskianDirectionInvariance.equivSumComp hu (Equiv.swap 1 i.succ)
    have hz0Impl : pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) < maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
      rw [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, WronskianDirectionInvariance.leAntisymmUnfoldEq_3]; exact hi
    have distMvPolynomial := hnn _ hz0Impl
    have hInsertNotMem : dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ hsvImpl (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hq d)).2.2 distMvPolynomial
    have hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u = maxNonnegative_2 D S.finsuppStrictBound S.δ0 (toFunInvFun i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ hsvImpl S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity hq0Impl).2.2 hz0Impl
    rw [hInsertNotMem, hR0Impl]
    by_cases inlInr : CondSuccCondition D S.finsuppStrictBound (toFunInvFun i u)
    · exact WronskianDirectionInvariance.algebraMapIdentity_272 hA hS K F D _ hsvImpl S q0 q hB hq0Impl hq d hz0Impl distMvPolynomial inlInr
    by_cases hNdImpl : CondSuccCondition D (S.w d) (toFunInvFun i u)
    · exact WronskianDirectionInvariance.algebraMapIdentity_186 hA hS K F D _ hsvImpl S q0 q hB hq0Impl hq d hz0Impl distMvPolynomial hNdImpl inlInr
    by_cases hd : S.w d (toFunInvFun i u 0) = maxCoordinateValuation (S.w d) (toFunInvFun i u)
    · exact WronskianDirectionInvariance.algebraMapIdentity_202 hA hS K F D _ hsvImpl S q0 q hB hq0Impl hq d hz0Impl distMvPolynomial hNdImpl hd
    by_cases h0 : S.finsuppStrictBound (toFunInvFun i u 0) = maxCoordinateValuation S.finsuppStrictBound (toFunInvFun i u)
    · exact WronskianDirectionInvariance.algebraMapIdentity_191 hA hS K F D _ hsvImpl S q0 q hB hq0Impl hq d hz0Impl distMvPolynomial hNdImpl h0 hd
    · exact WronskianDirectionInvariance.algebraMapIdentity_175 hA hS K F D _ hsvImpl S q0 q hB hq0Impl hq d hz0Impl distMvPolynomial hNdImpl h0
  · by_cases hZIdentity : NonnegativeMaxNonnegativeCondition D (S.w d) u
    · obtain ⟨i, hi⟩ := hZIdentity
      have hsvImpl := WronskianDirectionInvariance.equivSumComp hu (Equiv.swap 1 i.succ)
      have distMvPolynomial : pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) (toFunInvFun i u) := by
        rw [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, WronskianDirectionInvariance.leAntisymmUnfoldEq_3]; exact hi
      have hInsertNotMem : dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ hsvImpl (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hq d)).2.2 distMvPolynomial
      rw [hInsertNotMem]
      by_cases hN : CondSuccCondition D (S.w d) (toFunInvFun i u)
      · exact WronskianDirectionInvariance.algebraMapIdentity_254 hA hS K F D u hu S q0 q hB hq0Impl hq d i hi hZ0 hN
      by_cases hd : S.w d (toFunInvFun i u 0) = maxCoordinateValuation (S.w d) (toFunInvFun i u)
      · exact WronskianDirectionInvariance.maxNonnegativeIdentity_10 hA hS K F D u hu S q0 q hB hq0Impl hq d i hi hZ0 hN hd
      · exact WronskianDirectionInvariance.maxNonnegativeIdentity_7 hA hS K F D u hu S q0 q hB hq0Impl hq d i hi hZ0 hN hd
    · exact WronskianDirectionInvariance.algebraMapIdentity_292 hA hS K F D u hu S q0 q hB hq0Impl hq d hZIdentity

end Arithmetic.LevelSeven
